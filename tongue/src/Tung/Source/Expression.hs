-- | bidirectional checking of source expressions: application, fields,
-- matches, local definitions, and recursion.
module Tung.Source.Expression
  ( inferExpression,
    inferAnnotation,
    checkExpression,
    inferDefinition,
    checkDefinition,
    bindHeaderRequirements,
    bindParameterRequirements,
    bindDefinitionRequirements,
    RowsOf (..),
    rowsByName,
    dictionary,
  )
where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Bifunctor (first)
import Data.Foldable (fold, traverse_)
import Data.List (elemIndex, mapAccumL, partition)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Tung.Core.Check qualified as K
import Tung.Core.Host qualified as H
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (literalType)
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (Lambda, Literal)
import Tung.Core.Syntax qualified as Core
import Tung.Core.Universe qualified as U
import Tung.Identity (SymbolId (..), inductionSymbol, recordFields, recordParents)
import Tung.Primitive (equivalenceId)
import Tung.Source.Dictionary
import Tung.Source.Environment
import Tung.Source.Instance (classFamily, implicitArgument, resolveInstance, settleAnnotation, solveDeterminedInstances)
import Tung.Source.Pattern qualified as Patterns
import Tung.Source.Scope
import Tung.Source.Syntax
import Tung.Source.Unify qualified as E
import Tung.Token (SourceSpan)

-- universe holes are fresh across the complete declaration, including its
-- annotation and every occurrence of a universe-polymorphic global.
type Elaboration = E.Elaboration

-- the pattern compiler reuseth these operations for row bodies and scrutinees.
patternChecker :: K.Environment -> Names -> Patterns.ExpressionChecker
patternChecker environment names =
  Patterns.ExpressionChecker environment names (inferExpression environment names) (\scope annotation -> snd <$> inferAnnotation environment names scope annotation) (checkExpression environment names) (\scope -> applyTo environment names scope Nothing) (solveDeterminedInstances environment names)

-- how slot types use the visible classes, as `→ category @object`.
classUses :: Names -> ClassUses
classUses names =
  ClassUses
    { appliesClass = isJust . applied,
      classNeeds = \ty -> [at arguments use | Just (_, ClassInfo {classRequirements}, arguments) <- [applied ty], use <- classRequirements, fits arguments use],
      classGives = \ty -> concat [spelled symbol arguments : [at arguments use | use <- classHoldings, fits arguments use] | Just (symbol, ClassInfo {classHoldings}, arguments) <- [applied ty]]
    }
  where
    applied = \case
      Application (Name name) arguments
        | Just symbol <- lookupName name names >>= bindingSymbol,
          Just info <- Map.lookup symbol (nameClasses names) ->
            Just (symbol, info, [unplaced argument | Argument Explicit argument <- arguments])
      _ -> Nothing
    -- a name is compared without its source position.
    unplaced = \case
      Name name -> Name name
      argument -> argument
    fits arguments (ClassUse _ positions) = all (< length arguments) positions
    at arguments (ClassUse binding positions) = maybe Inferred (\symbol -> spelled symbol (map (arguments !!) positions)) (bindingSymbol binding)
    spelled symbol arguments = Application (Name (requiredName symbol)) (map (Argument Explicit) arguments)

-- a let's requirements bind their unbound inputs in its header, and the
-- lambda the parser lowered from the header's first bracket bindeth them in
-- its body at the same places, so the body nameth them as it nameth written
-- slots. later brackets lower to nothing.
bindDefinitionRequirements :: Names -> (String -> Bool) -> Expression -> Expression -> (Expression, Expression)
bindDefinitionRequirements names known body = \case
  Located span annotation -> first (Located span) (bindDefinitionRequirements names known body annotation)
  Product written result ->
    let bound = bindRequirementInputs known uses emptyHeader written
        uses = classUses names
        rest = bindRequirementChain known uses (extendHeader uses bound emptyHeader) result
     in ( Product bound rest,
          case body of
            Lambda binders inner | length bound /= length written -> Lambda (interleave bound written binders) inner
            _ -> body
        )
  annotation -> (annotation, body)
  where
    -- an input the header gained taketh a binder; a written slot keepeth
    -- its own, until the lowered binders end.
    interleave (new : news) olds@(old : rest) binders
      | new == old = case binders of
          binder : remaining -> binder : interleave news rest remaining
          [] -> []
      | otherwise = Binder (parameterPlicity new) (parameterName new) Nothing : interleave news olds binders
    interleave _ _ _ = []

-- a header's requirements bind their unbound inputs before anything readeth
-- its brackets, so a type's uniform parameters and a bizen's written names
-- count them as elaboration doth.
bindHeaderRequirements :: Names -> Set.Set String -> Expression -> Expression
bindHeaderRequirements names declared = bindRequirementChain (knownName names declared) (classUses names) emptyHeader

-- a class header's requirements bind their unbound inputs as class parameters.
bindParameterRequirements :: Names -> Set.Set String -> [Parameter] -> [Parameter]
bindParameterRequirements names declared = bindRequirementInputs (knownName names declared) (classUses names) emptyHeader

knownName :: Names -> Set.Set String -> String -> Bool
knownName names declared name = Set.member name declared || isJust (lookupName name names)

inferAnnotation :: K.Environment -> Names -> Scope -> Expression -> Elaboration (Term, N.Value)
inferAnnotation environment names scope expression = do
  (term, kind) <- inferExpression environment names scope expression
  requireUniverse scope kind
  (term,) <$> eval scope term

inferExpression :: K.Environment -> Names -> Scope -> Expression -> Elaboration (Term, N.Value)
inferExpression environment names scope@Scope {scopeContext = context, scopeNames = locals} = \case
  Located span inner -> E.located span do
    result@(term, ty) <- inferExpression environment names scope inner
    case inner of
      Sorry -> E.recordHole (E.HoleSite (Just span) context locals ty)
      _ -> pure ()
    recordWritten span inner term
    pure result
  expression
    | intervalName names scope expression -> E.failure "the interval 𝕀 is only the input of a function"
  Name name
    | Nothing <- elemIndex (Just name) locals,
      Just (InheritedName parent path earlier) <- lookupName name names -> case elemIndex (Just parent) locals of
        Just index -> inferCore scope (Local index) >>= \ty -> foldM (projectField environment scope) (Local index, ty) path
        -- before its parent, the name is not yet inherited.
        Nothing -> inferExpression environment (maybe (withoutName name) (insertName name) earlier names) scope (Name name)
  Name name -> do
    term <- case elemIndex (Just name) locals of
      Just index -> pure (Local index)
      Nothing
        | Just Recursion {recursionLoops} <- recursiveBinding name scope ->
            recursionFailure recursionLoops ("a recursive reference to '" ++ name ++ "' must only be called")
        | otherwise -> case lookupName name names of
            Just (FreshName identity universes) -> Global identity <$> E.freshLevels universes
            Just (FixedName identity levels) -> pure (Global identity levels)
            Just (AmbiguousName modules) -> E.failure (ambiguousName name modules)
            _ -> E.failure ("unknown name '" ++ name ++ "'")
    (term,) <$> inferCore scope term
  Recur name -> do
    family <- E.fromEither (resolveVisible name names)
    term <- case Map.lookup (inductionSymbol family) (globals environment) of
      Just Definition {definitionUniverses, definitionBody = Eliminator _} ->
        Global (inductionSymbol family) <$> E.freshLevels definitionUniverses
      _ -> E.failure ("'" ++ name ++ "' is not a type or class, so 'recur' cannot take it")
    (term,) <$> inferCore scope term
  Universe -> do
    level <- E.freshLevel
    pure (Sort level, N.VSort (LSucc level))
  Application Universe arguments -> do
    level <- writtenLevel names scope arguments
    pure (Sort level, N.VSort (LSucc level))
  Product parameters result -> productTerm scope parameters
    where
      productTerm current [] = inferExpression environment names current result
      -- a product over the interval taketh its result's universe.
      productTerm current (Parameter {..} : remaining)
        | intervalName names current parameterType = do
            recordInterval parameterType
            let inner = extend current parameterName N.VInterval
            (codomain, codomainType) <- productTerm inner remaining
            codomainLevel <- requireUniverse inner codomainType
            pure (Pi parameterPlicity Interval codomain, N.VSort codomainLevel)
      productTerm current (Parameter {..} : remaining) = do
        (domain, domainType) <- inferExpression environment names current parameterType
        -- a slot's known requirements are found before later slots add
        -- equations. otherwise every slot's dictionary holes wait together,
        -- each solution retrieth all their equations, and a later
        -- approximation may join holes of different slots wrongly.
        solveDeterminedInstances environment names
        domainLevel <- requireUniverse current domainType
        -- a slot's type stayeth folded, as a pi type's domain doth.
        domainValue <- evalArgument current domain
        (codomain, codomainType) <- productTerm (extend current parameterName domainValue) remaining
        codomainLevel <- requireUniverse (extend current parameterName domainValue) codomainType
        pure (Pi parameterPlicity domain codomain, N.VSort (K.universeNormalise (LMax domainLevel codomainLevel)))
  Lambda binders _
    | any (Patterns.constructorBinder environment names) binders ->
        E.failure "a function matching constructors needs a type annotation"
  Lambda [] body -> inferExpression environment names scope body
  Lambda (Binder {..} : remaining) body -> do
    (domain, domainValue) <- case binderAnnotation of
      Nothing -> E.freshLevel >>= E.newMeta context . N.VSort
      Just domainExpression
        | intervalName names scope domainExpression -> recordInterval domainExpression >> pure (Interval, N.VInterval)
        | otherwise -> inferAnnotation environment names scope domainExpression
    let current = extend scope binderName domainValue
    (bodyTerm, bodyType) <- inferExpression environment names current (Lambda remaining body)
    codomain <- quoteFolded current bodyType
    pure (Core.Lambda binderPlicity domain bodyTerm, N.VPi binderPlicity domainValue (N.Closure (K.contextValues context) codomain))
  Application function arguments
    | Just lambda <- placeholderLambda function arguments -> inferExpression environment names scope lambda
  Application function@(Name name) (Argument Explicit sides : arguments)
    | name == "compose",
      primitiveName name names scope -> do
        (points, base) <- compositionArguments arguments
        (baseTerm, ty) <- inferExpression environment names scope base
        composition environment names scope function name sides points baseTerm ty
  Application function@(Name "glue") [Argument Explicit (Cases rows), Argument Explicit base]
    | primitiveName "glue" names scope -> do
        recordPrimitive "glue" True function
        (baseTerm, baseType) <- inferExpression environment names scope base
        level <- requireUniverse scope baseType
        let row Row {rowPatterns, rowBody} = do
              face <- systemFace environment names scope rowPatterns
              (inner, _) <- onFace scope face (N.VSort level)
              let restricted = scopeContext inner
              (ty, _) <- E.newMeta restricted (N.VSort level)
              equivalence <- E.evaluate restricted (Core.Apply Explicit (Core.Apply Explicit (Global equivalenceId [level, level]) ty) baseTerm)
              GlueCase face ty <$> checkExpression environment names inner rowBody equivalence
        cases <- traverse row rows
        let term = Glue baseTerm cases
        (term,) <$> inferCore scope term
  Application function@(Name "unglue") [Argument Explicit value]
    | primitiveName "unglue" names scope -> do
        recordPrimitive "unglue" False function
        (valueTerm, ty) <- inferExpression environment names scope value
        forced <- E.force ty
        quoteFolded scope forced >>= \case
          Glue baseTerm cases | N.VGlue base _ <- forced -> pure (Unglue baseTerm cases valueTerm, base)
          _ -> E.failure "'unglue' taketh a value of a glue type"
  Application (Name name) arguments
    | Nothing <- elemIndex (Just name) locals,
      Just recursion <- recursiveBinding name scope ->
        Patterns.recursiveCall (patternChecker environment names) scope recursion arguments
  Application function arguments -> inferApplication environment names scope Nothing function arguments
  Ascription expression annotation -> do
    (_, expected) <- inferAnnotation environment names scope annotation
    term <- checkExpression environment names scope expression expected
    pure (term, expected)
  Block declarations result -> localDefinitions environment names scope declarations (\current -> inferExpression environment names current result)
  LiteralExpression value -> do
    let term = Core.Literal (literalType value) value
    (term,) <$> inferCore scope term
  -- `sorry` is the primitive assumption at a type inferred from its use.
  Sorry -> do
    level <- E.freshLevel
    (ty, tyValue) <- E.newMeta context (N.VSort level)
    pure (Apply Implicit (Global H.sorrySymbol [level]) ty, tyValue)
  Projection record name -> do
    value@(_, ty) <- inferExpression environment names scope record
    let missing = E.failure ("the value hath no field '" ++ name ++ "'")
    E.force ty >>= \case
      N.VConstant family _ _
        | Map.member family (nameClasses names) ->
            classMember environment names scope value family name
        | Just path <- listToMaybe [fieldPath | BundleField {fieldName, fieldPath} <- fold (bundleFields (globals environment) family), fieldName == name] ->
            foldM (projectField environment scope) value path
      _ -> missing
  -- `_` only discardeth an input; it is no term or type.
  Wildcard -> E.failure "`_` discardeth an input and is not a term"
  Inferred -> do
    level <- E.freshLevel
    (term, _) <- E.newMeta (scopeContext scope) (N.VSort level)
    pure (term, N.VSort level)
  Cases _ -> E.failure "a case function needs a type annotation"
  Comatch (Just annotation) fields -> do
    (_, target) <- inferAnnotation environment names scope annotation
    comatch environment names scope target fields
  Comatch Nothing _ -> E.failure "a comatch without a type needeth an expected type"
  -- without an expected type, every row shareth one inferred result type.
  Match scrutinees rows -> do
    level <- E.freshLevel
    let matched = [length locals - index - 1 | Name name <- scrutinees, Just index <- [elemIndex (Just name) locals]]
    (_, resultType) <- E.newMetaWithout (scopeContext scope) matched (N.VSort level)
    term <- Patterns.checkMatch (patternChecker environment names) scope scrutinees rows resultType
    pure (term, resultType)

-- `_` as an explicit input maketh its innermost application a function of
-- each such input, left to right: `_ ‥ k` is `{a ^ a ‥ k}`. the generated
-- names begin with `#`, which no written name doth, so nothing is captured.
placeholderLambda :: Expression -> [Argument] -> Maybe Expression
placeholderLambda function arguments
  | count == 0 = Nothing
  | otherwise = Just (Lambda [Binder Explicit (Just (name index)) Nothing | index <- [0 .. count - 1]] (Application function filled))
  where
    (count, filled) = mapAccumL fill 0 arguments
    fill index = \case
      Argument Explicit Wildcard -> (index + 1, Argument Explicit (Name (name index)))
      argument -> (index, argument)
    name index = '#' : show (index :: Int)

-- `value.field` applieth the accessor its type declared, found by the
-- value's type.
projectField :: K.Environment -> Scope -> (Term, N.Value) -> String -> Elaboration (Term, N.Value)
projectField environment scope (term, ty) name = do
  accessor <-
    E.force ty >>= \case
      N.VConstant family _ _
        | let accessor = fieldAccessor family name,
          Just definition <- Map.lookup accessor (globals environment) ->
            pure (accessor, definition)
      _ -> E.failure ("the value hath no field '" ++ name ++ "'")
  levels <- E.freshLevels (definitionUniverses (snd accessor))
  let function = Global (fst accessor) levels
  functionType <- inferCore scope function
  -- the value only instantiateth the field's type, so it stayeth folded:
  -- `(s make z).law` forced would name the quotient
  -- eliminator `make` is stuck in.
  value <- evalArgument scope term
  let project applied current =
        E.force current >>= \case
          N.VPi Implicit domain codomain -> do
            (hole, holeValue) <- E.newMeta (scopeContext scope) domain
            E.instantiate codomain holeValue >>= project (Apply Implicit applied hole)
          N.VPi Explicit domain codomain -> do
            E.unify (scopeContext scope) domain ty
            (Apply Explicit applied term,) <$> E.instantiate codomain value
          _ -> E.failure "a field accessor requireth its value"
  project function functionType

-- every way from a class's dictionary to a member, or to a parent whole, by the
-- parent's class name.
memberPaths :: Names -> SymbolId -> String -> [[SymbolId]]
memberPaths names family name
  | Just ClassInfo {classMembers, classParents} <- Map.lookup family (nameClasses names) =
      if name `elem` classMembers
        then [[family {symbolName = name}]]
        else concat [if symbolName parent == name then [[accessor]] else map (accessor :) (memberPaths names parent name) | (index, parent) <- zip [1 ..] classParents, let accessor = parentAccessor family index]
  | otherwise = []

-- parents that share an ancestor lead to one member by several ways. two that
-- hold a class at different arguments lead to two, and the name telleth not
-- which.
classMember :: K.Environment -> Names -> Scope -> (Term, N.Value) -> SymbolId -> String -> Elaboration (Term, N.Value)
classMember environment names scope value family name = case memberPaths names family name of
  [] -> E.failure ("the value hath no member '" ++ name ++ "'")
  first : others -> do
    member@(term, ty) <- along first
    found <- evalArgument scope term
    forM_ others \path -> do
      (otherTerm, otherType) <- along path
      other <- evalArgument scope otherTerm
      E.attempt (E.unify (scopeContext scope) ty otherType >> E.unify (scopeContext scope) found other)
        >>= maybe (E.failure ("the value hath several members '" ++ name ++ "'; project the parent first")) pure
    pure member
  where
    along = foldM (projectMember environment scope) value

-- `value.member` giveth a class's accessor the dictionary that search would
-- find: the class's parameters come first, fixed by the dictionary's type.
projectMember :: K.Environment -> Scope -> (Term, N.Value) -> SymbolId -> Elaboration (Term, N.Value)
projectMember environment scope (term, ty) accessor = do
  parameters <-
    E.force ty >>= \case
      N.VConstant _ _ arguments -> pure arguments
      _ -> E.failure "a class's member requireth its dictionary"
  Definition {definitionUniverses} <- maybe (E.failure "missing class accessor") pure (Map.lookup accessor (globals environment))
  levels <- E.freshLevels definitionUniverses
  let function = Global accessor levels
  functionType <- inferCore scope function
  value <- evalArgument scope term
  let parameter (applied, current) _ =
        E.force current >>= \case
          N.VPi plicity domain codomain -> do
            (hole, holeValue) <- E.newMeta (scopeContext scope) domain
            (Apply plicity applied hole,) <$> E.instantiate codomain holeValue
          _ -> E.failure "a class accessor requireth its parameters"
  (applied, rest) <- foldM parameter (function, functionType) parameters
  E.force rest >>= \case
    N.VPi plicity domain codomain -> do
      E.unify (scopeContext scope) domain ty
      (Apply plicity applied term,) <$> E.instantiate codomain value
    _ -> E.failure "a class accessor requireth its dictionary"

-- `comatch` applieth the bundle's hidden constructor to the fields in their
-- declared order. a parent not given whole is a comatch of the rows that name
-- its fields. the bundle's parameters come from its type, so each field is
-- checked against its declared type at them.
comatch :: K.Environment -> Names -> Scope -> N.Value -> [(Expression, [Argument], Expression)] -> Elaboration (Term, N.Value)
comatch environment names scope target written = do
  forced <- E.force target
  case forced of
    N.VConstant family _ _ | Map.member family (nameClasses names) -> (,target) <$> (dictionary environment names ComatchRows scope target =<< rowsByName ComatchRows written)
    _ -> bundleComatch environment names scope target written

bundleComatch :: K.Environment -> Names -> Scope -> N.Value -> [(Expression, [Argument], Expression)] -> Elaboration (Term, N.Value)
bundleComatch environment names scope target written = do
  forced <- E.force target
  (family, arguments, constructor, fields) <- case forced of
    N.VConstant family _ arguments
      | Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveConstructorInfo = [(constructor, _)]}} <- Map.lookup family (globals environment),
        Just fields <- recordFields constructor ->
          pure (family, arguments, constructor, fields)
    _
      | isJust (E.metaSpine forced) -> E.failure "a comatch needeth a known bundle or class type; write it before the fields"
      | otherwise -> E.failure "a comatch buildeth a bundle or a class's value, and this type is neither"
  let given = [(name, (field, (inputs, value))) | (field@(Name name), inputs, value) <- written]
      record = "bundle '" ++ K.symbolName family ++ "'"
      parents = recordParents constructor
      -- each reachable field, with the bundle's own field it lieth in.
      owners = [(fieldName, owner) | BundleField {fieldName, fieldPath = owner : _} <- fold (bundleFields (globals environment) family)]
      within owner = [row | row@(Name name, _, _) <- written, lookup name owners == Just owner, name /= owner]
  forM_ (take 1 (repeatedNames (map fst given))) \name -> E.failure ("a comatch repeateth field '" ++ name ++ "'")
  forM_ given \(name, (field, _)) -> do
    unless (name `elem` map fst owners) (maybe id E.located (expressionSpan field) (E.failure (record ++ " hath no field '" ++ name ++ "'")))
    when (name `elem` fields) (forM_ (expressionSpan field) \span -> E.recordName span (fieldAccessor family name))
  values <- forM fields \name -> case (lookup name given, within name) of
    (Just _, (Name inner, _, _) : _) -> E.failure ("the comatch giveth '" ++ name ++ "' whole, so it cannot give its field '" ++ inner ++ "' too")
    (Just (_, value), _) -> pure value
    (Nothing, rows) | name `elem` parents -> pure ([], Comatch Nothing rows)
    _ -> E.failure ("the comatch lacketh field '" ++ name ++ "' of " ++ record)
  levels <- E.freshUniverses constructor
  constructorType <- inferCore scope (Global constructor levels)
  (term, ty) <- foldM (applyParameter scope) (Global constructor levels, constructorType) arguments
  functions <- fieldFunctions (depth scope) ty values
  (built, actual) <- applyTo environment names scope (Just target) term ty (map (Argument Explicit) functions) []
  E.unify (scopeContext scope) actual target
  pure (built, target)
  where
    fieldFunctions level ty = \case
      values | all (null . fst) values -> pure (map snd values)
      [] -> pure []
      (inputs, value) : rest ->
        E.force ty >>= \case
          N.VPi _ domain codomain -> do
            function <- rowFunction level domain inputs value
            next <- E.instantiate codomain (N.VNeutral (N.NLocal level))
            (function :) <$> fieldFunctions (level + 1) next rest
          _ -> E.failure "a bundle's constructor taketh its fields after its parameters"

-- what a class's rows are written in. in a bizen a member's name, in the rows
-- after it, is the value just given; a comatch's rows see no other, as a
-- bundle's.
data RowsOf = BizenRows | ComatchRows
  deriving stock (Eq)

rowsKind :: RowsOf -> String
rowsKind = \case
  BizenRows -> "bizen"
  ComatchRows -> "comatch"

-- a class's rows by their members. each is given once.
rowsByName :: RowsOf -> [(Expression, [Argument], Expression)] -> Elaboration (Map.Map String (Expression, [Argument], Expression))
rowsByName rowsOf = foldM add Map.empty
  where
    add given row@(written, _, _) = case written of
      Name name | Map.member name given -> atName written (rowsKind rowsOf ++ " member repeateth '" ++ name ++ "'")
      Name name -> pure (Map.insert name row given)
      _ -> atName written ("a " ++ rowsKind rowsOf ++ "'s member needeth a name")

-- an error at the name of a member's row.
atName :: Expression -> String -> Elaboration a
atName written = maybe id E.located (expressionSpan written) . E.failure

-- a class's dictionary from its rows, through the class's checked constructor.
-- constructor domains type the members. each supplied one becometh an ordinary
-- let, in constructor order, so later ones see earlier values and types. its own
-- right-hand side still seeth the global accessor. no retry changeth how a
-- source name is resolved.
dictionary :: K.Environment -> Names -> RowsOf -> Scope -> N.Value -> Map.Map String (Expression, [Argument], Expression) -> Elaboration Term
dictionary environment names rowsOf outer expected given = do
  (_, term, used, bindings) <- build outer expected given
  forM_ (take 1 (Map.toList (given `Map.withoutKeys` used))) \(name, (written, _, _)) ->
    atName written ("'" ++ name ++ "' is not a member of this class or a parent it witnesseth")
  pure (foldr (uncurry Let) term bindings)
  where
    classes = nameClasses names
    kind = rowsKind rowsOf
    build scope target definitions = do
      (family, familyLevels, arguments, info) <- classApplication names target >>= maybe (E.failure "a bizen type must end in a class application") pure
      constructor <- dictionaryConstructor environment family
      ty <- inferCore scope (Global constructor familyLevels)
      (function, signature) <- foldM (applyParameter scope) (Global constructor familyLevels, ty) arguments
      let typeOf = parentType environment family familyLevels (map snd arguments)
      (current, term, used, bindings) <- parents typeOf scope function signature [] [] (zip3 [1 ..] (classParents info) (classPieces info)) (classMembers info) definitions
      result <- inferCore current term
      E.unify (scopeContext current) result target
      pure (current, term, used, bindings)
    -- each parent becometh one ordinary let. a whole parent is the next
    -- field; a merged one giveth its pieces to the next fields, and what it
    -- shareth with the parents before it must be theirs.
    parents _ scope term ty _ _ [] pending definitions = members scope term ty pending definitions
    parents typeOf scope term ty held dictionaries ((index, parentFamily, piece) : rest) pending definitions = do
      domain <- case piece of
        Nothing -> fst <$> E.ensurePi Implicit ty
        Just _ -> typeOf held dictionaries index
      (current, argument, used, bindings) <- parent scope domain definitions
      annotation <- quoteFolded current domain
      value <- evalArgument current argument
      let bound = define current Nothing value domain
          field (applied, currentType, values) path = do
            let projection = projected path (Local 0)
            actual <- inferCore bound projection
            (plicity, wanted, codomain) <-
              E.force currentType >>= \case
                N.VPi plicity wanted codomain -> pure (plicity, wanted, codomain)
                _ -> E.failure "invalid class constructor"
            unless (null path) (agreeing bound parentFamily actual wanted)
            fieldValue <- evalArgument bound projection
            next <- E.instantiate codomain fieldValue
            pure (Apply plicity applied projection, next, values ++ [fieldValue])
      (applied, next, values) <- foldM field (shiftTerm (depth current - depth scope + 1) term, ty, held) (fromMaybe [[]] piece)
      (final, body, later, following) <- parents typeOf bound applied next values (dictionaries ++ [value]) rest pending definitions
      pure (final, body, Set.union used later, bindings ++ [(annotation, argument)] ++ following)
    agreeing scope family actual wanted =
      E.attempt (E.unify (scopeContext scope) actual wanted)
        >>= maybe (E.failure ("the parent '" ++ displayName names family ++ "' doth not share the dictionaries of the parents before it")) pure
    parent scope domain definitions = do
      applied <- classApplication names domain
      let family = fmap (\(symbol, _, _, _) -> symbol) applied
          inline = Set.intersection (Map.keysSet definitions) (maybe Set.empty (inheritedMembers Set.empty) family)
      case family >>= \symbol -> Map.lookup (symbolName symbol) definitions of
        -- a row named as the parent giveth it whole.
        Just (written@(Name name), inputs, value) -> do
          forM_ (take 1 (Set.toList inline)) \inner -> atName written ("the " ++ kind ++ " giveth '" ++ name ++ "' whole, so it cannot give its member '" ++ inner ++ "' too")
          source <- rowFunction (depth scope) domain inputs value
          argument <- checkExpression environment names scope source domain
          pure (scope, argument, Set.singleton name, [])
        _ -> do
          -- ordinary parent evidence retaineth precedence over inline fields.
          -- search compareth class identities, including imported namesakes.
          existing <- if Set.null inline || rowsOf == ComatchRows then pure Nothing else E.attempt (resolveInstance environment names (scopeContext scope) domain)
          case existing of
            Just argument -> pure (scope, argument, Set.empty, [])
            Nothing | not (Set.null inline) -> build scope domain definitions
            -- a parent whose class arguments are known is found now, so the
            -- members' types see its fields, as `closed`'s see `→` through
            -- `monoidal` and `category`.
            Nothing -> do
              (argument, _) <- implicitArgument names (scopeContext scope) domain
              solveDeterminedInstances environment names
              pure (scope, argument, Set.empty, [])
    members scope term ty pending definitions =
      E.force ty >>= \case
        N.VPi Explicit domain codomain
          | name : rest <- pending -> do
              (_, inputs, value') <- maybe (E.failure (kind ++ " is missing member '" ++ name ++ "'")) pure (Map.lookup name definitions)
              source <- rowFunction (depth scope) domain inputs value'
              annotation <- quoteFolded scope domain
              argument <- checkExpression environment names scope source domain
              value <- evalArgument scope argument
              next <- E.instantiate codomain value
              let bound = define scope (if rowsOf == BizenRows then Just name else Nothing) value domain
                  applied = Apply Explicit (shiftTerm 1 term) (Local 0)
              (current, body, used, bindings) <- members bound applied next rest definitions
              pure (current, body, Set.insert name used, (annotation, argument) : bindings)
        N.VPi Explicit _ _ -> E.failure "invalid class constructor"
        _ | null pending -> pure (scope, term, Set.empty, [])
        _ -> E.failure "invalid class constructor"
    -- what a class's rows may name: its members, and those of its ancestors
    -- with the ancestors themselves.
    inheritedMembers seen family
      | family `Set.member` seen = Set.empty
      | Just ClassInfo {classMembers, classParents} <- Map.lookup family classes =
          Set.unions (Set.fromList (classMembers ++ map symbolName classParents) : map (inheritedMembers (Set.insert family seen)) classParents)
      | otherwise = Set.empty

-- a row's inputs make its value a function of them. as in an application,
-- `@` inputs and the others are separate queues, so where a row hath both,
-- the type of its field or member giveth their order.
rowFunction :: Int -> N.Value -> [Argument] -> Expression -> Elaboration Expression
rowFunction depthNow target inputs value = do
  let (implicit, explicit) = partition ((== Implicit) . argumentPlicity) inputs
  ordered <- ordering depthNow target implicit explicit
  inputFunction ordered value
  where
    ordering _ _ [] explicit = pure explicit
    ordering _ _ implicit [] = pure implicit
    ordering level ty implicit@(first : more) explicit@(input : others) =
      E.force ty >>= \case
        N.VPi plicity _ codomain -> do
          next <- E.instantiate codomain (N.VNeutral (N.NLocal level))
          if plicity == Explicit
            then (input :) <$> ordering (level + 1) next implicit others
            else (first :) <$> ordering (level + 1) next more explicit
        _ -> pure (implicit ++ explicit)
    -- consecutive names are one lambda, and consecutive patterns one case.
    inputFunction written body = case written of
      [] -> pure body
      _
        | (named@(_ : _), rest) <- spanJust inputBinder written,
          null (repeatedNames (mapMaybe binderName named)) ->
            Lambda named <$> inputFunction rest body
        | (patterns@(_ : _), rest) <- span ((== Explicit) . argumentPlicity) written -> do
            let (now, later) = if any (isNothing . inputBinder) patterns && null (repeatedInputs patterns) then break (isJust . inputBinder) patterns else (patterns, [])
            result <- inputFunction (later ++ rest) body
            pure (Cases [Row (map argumentExpression now) result])
      _ -> E.failure "an `@` input of a row is a name"
    repeatedInputs patterns = repeatedNames [name | Name name <- map argumentExpression patterns, name /= "_"]
    inputBinder (Argument plicity expression) = case expression of
      Name name -> Just (Binder plicity (if name == "_" then Nothing else Just name) Nothing)
      Wildcard -> Just (Binder plicity Nothing Nothing)
      _ -> Nothing
    spanJust pick items = case items of
      item : rest | Just found <- pick item -> let (more, after) = spanJust pick rest in (found : more, after)
      _ -> ([], items)

-- a recursive call is applied through its hypothesis instead.
recursiveApplication :: Scope -> Expression -> Bool
recursiveApplication scope = \case
  Name name -> isNothing (elemIndex (Just name) (scopeNames scope)) && isJust (recursiveBinding name scope)
  _ -> False

inferApplication :: K.Environment -> Names -> Scope -> Maybe N.Value -> Expression -> [Argument] -> Elaboration (Term, N.Value)
inferApplication environment names scope goal function arguments = do
  (term, ty) <- inferExpression environment names scope function
  let (implicit, explicit) = partition ((== Implicit) . argumentPlicity) arguments
  applyTo environment names scope goal term ty explicit implicit

-- caller placement doth not select an implicit parameter: the checked Pi
-- spine consumeth separate queues in declaration order, including values.
-- given the expected type of the application, a function whose result applieth
-- its own type family meeteth that type before the inputs that mention the
-- family are checked; see 'motiveInputs'.
applyTo :: K.Environment -> Names -> Scope -> Maybe N.Value -> Term -> N.Value -> [Argument] -> [Argument] -> Elaboration (Term, N.Value)
applyTo environment names scope@Scope {scopeContext = context} goal function functionType explicitArguments implicitArguments = do
  motive <- case goal of
    Just _ -> motiveInputs names scope functionType (length explicitArguments)
    Nothing -> pure Nothing
  (term, ty, deferred) <- go motive False 0 function functionType explicitArguments implicitArguments []
  -- dictionaries are chosen before the application meeteth its context, so
  -- later equations do not wait on them.
  solveDeterminedInstances environment names
  let (late, early) = partition (\(_, _, _, afterGoal) -> afterGoal) (reverse deferred)
  -- a postponed case function is checked once later arguments have fixed
  -- its input type, then filleth the hole that stood for it. one whose input
  -- they left unknown, as a constructor's morphism in a category the result
  -- nameth, waiteth for the result to meet the goal.
  waits <- mapM (\entry@(expression, domain, _, _) -> (,entry) <$> unknownCaseInput expression domain) early
  forM_ [entry | (False, entry) <- waits] checkDeferred
  let afterGoal = [entry | (True, entry) <- waits] ++ late
  unless (null afterGoal) do
    forM_ goal (E.unify context ty)
    -- a bare comatch cometh last, since the others may name its type.
    let (bare, other) = partition (\(expression, _, _, _) -> isBareComatch expression) afterGoal
    forM_ (other ++ bare) checkDeferred
  pure (term, ty)
  where
    checkDeferred (expression, domain, hole, _) = do
      checked <- checkExpression environment names scope expression domain
      E.fillChecked context hole checked (eval scope checked)
    -- after the written arguments, a pending requirement is still searched.
    go _ _ _ term ty [] [] deferred =
      E.force ty >>= \case
        N.VPi Implicit domain codomain ->
          classFamily names domain >>= \case
            Just _ -> do
              (argumentTerm, argumentValue) <- implicitArgument names (scopeContext scope) domain
              resultType <- E.instantiate codomain argumentValue
              go Nothing False 0 (Apply Implicit term argumentTerm) resultType [] [] deferred
            Nothing -> pure (term, ty, deferred)
        _ -> pure (term, ty, deferred)
    go motive open position term ty explicit implicit deferred =
      E.force ty >>= \case
        -- a path is applied at an interval value, naming its type's endpoints.
        N.VPath family left right
          | argument : rest <- explicit -> do
              argumentTerm <- checkExpression environment names scope (argumentExpression argument) N.VInterval
              resultType <- evalArgument scope argumentTerm >>= E.instantiate family
              leftTerm <- quoteFolded scope left
              rightTerm <- quoteFolded scope right
              go Nothing False (position + 1) (PathApply term argumentTerm leftTerm rightTerm) resultType rest implicit deferred
        N.VPi plicity domain codomain -> do
          -- written `@x` fill implicit inputs in declaration order, except
          -- those that `@: class` declareth, which only search filleth.
          let fills = not (null implicit) && writable plicity
          let afterGoal = plicity == Explicit && open && maybe False ((position `elem`) . snd) motive
          (argumentTerm, argumentValue, nextExplicit, nextImplicit, nextDeferred, omitted) <- case (plicity, explicit, implicit) of
            (Explicit, arg : rest, _) -> supplied domain arg afterGoal rest implicit deferred
            (Implicit, _, arg : rest) | fills -> supplied domain arg False explicit rest deferred
            (Implicit, _, _) -> do
              (argumentTerm, argumentValue) <- implicitArgument names (scopeContext scope) domain
              pure (argumentTerm, argumentValue, explicit, implicit, deferred, True)
            _ -> E.failure "explicit argument required before a later implicit argument"
          resultType <- E.instantiate codomain argumentValue
          -- only an omitted family is found from the goal.
          let opened = open || omitted && maybe False ((position `elem`) . fst) motive
          go motive opened (position + 1) (Apply plicity term argumentTerm) resultType nextExplicit nextImplicit nextDeferred
        neutral@(N.VNeutral (N.NMeta _ _))
          | null implicit -> do
              (domain, codomain) <- E.ensurePi Explicit neutral
              go Nothing False position term (N.VPi Explicit domain codomain) explicit implicit deferred
          | otherwise -> E.failure "implicit parameter order requireth a function annotation"
        _
          | null explicit,
            _ : _ <- implicit ->
              E.failure "a written `@` argument hath no implicit input left to fill"
        _ -> E.failure "application requireth a function"
    supplied _ Argument {argumentPlicity = Implicit, argumentExpression = Wildcard} _ _ _ _ =
      E.failure "`_` discardeth an input; a bare `@` leaveth an implicit one to inference or search"
    -- a bare `@` leaveth its input to inference or search.
    supplied domain Argument {argumentPlicity = Implicit, argumentExpression = Inferred} _ explicit implicit deferred = do
      (term, value) <- implicitArgument names (scopeContext scope) domain
      pure (term, value, explicit, implicit, deferred, True)
    supplied domain argument afterGoal explicit implicit deferred = do
      let expression = argumentExpression argument
      -- a lambda readeth its inputs' types, which may wait on a dictionary
      -- that an earlier argument determined, as the morphisms of the category
      -- on `* _dual` once `@(* _dual)` is written; it waiteth only on one
      -- that is still open.
      when (readsInputs expression && not afterGoal) (solveDeterminedInstances environment names)
      waiting <- if afterGoal then pure True else unknownCaseInput expression domain
      if waiting
        then do
          (term, value) <- E.newMeta context domain
          pure (term, value, explicit, implicit, (expression, domain, value, afterGoal) : deferred, False)
        else do
          term <- checkExpression environment names scope expression domain
          value <- evalArgument scope term
          pure (term, value, explicit, implicit, deferred, False)
    readsInputs = \case
      Lambda _ _ -> True
      Cases _ -> True
      _ -> False
    -- a case function cannot split an input whose type is still a hole, nor
    -- read inputs from a type that is one or waiteth on one, as the morphisms
    -- `a → b` of a category whose dictionary the result nameth.
    unknownCaseInput expression domain = case expression of
      Comatch Nothing _ -> isJust . E.metaSpine <$> E.force domain
      _ | yieldsComatch expression -> E.mentionsHole context domain
      Cases _ ->
        E.force domain >>= \case
          N.VPi _ input _ -> isJust . E.metaSpine <$> E.force input
          other
            | isJust (E.metaSpine other) -> pure True
            | otherwise -> E.blockedComputation context other
      Lambda binders _ -> blockedBinder scope binders domain
      _ -> pure False
    isBareComatch = \case
      Comatch Nothing _ -> True
      _ -> False
    -- a comatch that nameth no bundle may be what a lambda yieldeth or an
    -- argument deeper down, as each member of a list is; the goal then nameth
    -- its bundle.
    yieldsComatch = \case
      Comatch Nothing _ -> True
      Application _ arguments -> any (yieldsComatch . argumentExpression) arguments
      Lambda _ body -> yieldsComatch body
      Cases rows -> any (yieldsComatch . rowBody) rows
      Match _ rows -> any (yieldsComatch . rowBody) rows
      Block _ body -> yieldsComatch body
      _ -> False
    -- a lambda is checked in place when an input's type is only a hole,
    -- which its body may fix. one whose own type, or an unannotated input's
    -- type, waiteth on a hole, as a morphism `a → b` of a category whose
    -- dictionary the result nameth, can neither bind nor apply that input,
    -- so it waiteth like a case function.
    blockedBinder current binders@(Binder {binderPlicity, binderAnnotation} : rest) ty =
      E.force ty >>= \case
        N.VPi Implicit input codomain
          | binderPlicity == Explicit -> bindDomain current Nothing input codomain >>= uncurry (`blockedBinder` binders)
        N.VPi _ input codomain -> do
          blocked <- if isJust binderAnnotation then pure False else E.force input >>= E.blockedComputation (scopeContext current)
          if blocked then pure True else bindDomain current Nothing input codomain >>= uncurry (`blockedBinder` rest)
        other -> E.blockedComputation (scopeContext current) other
    blockedBinder _ [] _ = pure False

-- an implicit input whose type applieth a class, filled by instance search.
isRequirement :: Names -> Plicity -> N.Value -> Elaboration Bool
isRequirement names plicity domain
  | plicity == Implicit = isJust <$> classFamily names domain
  | otherwise = pure False

-- a function whose result applieth one of its own implicit type families,
-- as `rewrite` applieth its predicate, is a motive function, as lean's
-- `elab_as_elim` nameth it. the explicit inputs whose types mention the family
-- are checked after the result meeteth the expected type, so occurrence
-- abstraction findeth the family in the goal rather than in an input. a result
-- that only mentioneth families, as `map₂`'s `C quotient relation″` doth, or
-- the rest of a function type left unapplied, learneth them from the goal the
-- same way, as lean propagateth the expected type first: an input whose type
-- nameth `relation″` would otherwise fix it by unifying with an unfolded
-- relation. a family that a requirement mentioneth is a class carrier, found
-- by instance search. the result holdeth the families' positions in the
-- telescope and the positions of those inputs.
motiveInputs :: Names -> Scope -> N.Value -> Int -> Elaboration (Maybe ([Int], [Int]))
motiveInputs names scope functionType explicitCount = walk 0 explicitCount functionType [] Set.empty []
  where
    base = depth scope
    walk position remaining ty families carriers inputs =
      E.force ty >>= \case
        N.VPi plicity domain codomain -> do
          requirement <- isRequirement names plicity domain
          if remaining == 0 && (plicity == Explicit || not requirement)
            then learnt position ty families carriers inputs
            else do
              mentioned <- if null families then pure Set.empty else mentions position domain
              family <- if plicity == Implicit && not requirement then isFamily position domain else pure False
              next <- E.instantiate codomain (N.VNeutral (N.NLocal (base + position)))
              walk
                (position + 1)
                (if plicity == Explicit then remaining - 1 else remaining)
                next
                ([position | family] ++ families)
                (if requirement then Set.union mentioned carriers else carriers)
                ([(position, mentioned) | plicity == Explicit] ++ inputs)
        N.VNeutral neutral
          | (N.NLocal level, _) <- N.neutralSpine neutral,
            let motive = level - base,
            motive `elem` families,
            Set.notMember motive carriers ->
              pure (Just ([motive], reverse [position | (position, mentioned) <- inputs, Set.member motive mentioned]))
        _ -> learnt position ty families carriers inputs
    learnt position ty families carriers inputs
      | null families = pure Nothing
      | otherwise = do
          mentioned <- mentions position ty
          let found = [family | family <- families, Set.member family mentioned, Set.notMember family carriers]
              waiting = reverse [input | (input, inputMentions) <- inputs, any (`Set.member` inputMentions) found]
          pure if null found || null waiting then Nothing else Just (found, waiting)
    -- the telescope positions a domain mentioneth.
    mentions position domain = do
      term <- E.quoteFolded (base + position) domain
      pure (Set.fromList [level - base | index <- freeIndices term, let level = base + position - 1 - index, level >= base])
    isFamily position domain =
      E.force domain >>= \case
        N.VPi {} -> endsInSort (base + position) domain
        _ -> pure False
    endsInSort level ty =
      E.force ty >>= \case
        N.VPi _ _ codomain -> E.instantiate codomain (N.VNeutral (N.NLocal level)) >>= endsInSort (level + 1)
        N.VSort _ -> pure True
        _ -> pure False

checkExpression :: K.Environment -> Names -> Scope -> Expression -> N.Value -> Elaboration Term
checkExpression environment names scope (Located span inner) expected = E.located span do
  case inner of
    Sorry -> E.recordHole (E.HoleSite (Just span) (scopeContext scope) (scopeNames scope) expected)
    _ -> pure ()
  term <- checkExpression environment names scope inner expected
  recordWritten span inner term
  pure term
-- the expected type is forced to choose a rule, but an inferred expression
-- meeteth it folded: a folded `a → b` unifieth with another by inputs, as
-- lean's same-head check doth, where both forced may be stuck apart.
checkExpression environment names scope expression folded = E.force folded >>= check
  where
    check N.VInterval = checkInterval environment names scope expression
    check expected = case expression of
      -- `sorry` standeth for a settled expected type itself, without an
      -- inference hole.
      Sorry -> do
        ty <- quote scope expected
        if not (null (E.termHoles ty))
          then inferred expected
          else do
            kind <- inferCore scope ty
            level <- requireUniverse scope kind
            pure (Apply Implicit (Global H.sorrySymbol [level]) ty)
      -- leading implicit binders keep their names; only the explicit binders
      -- after them form the pattern row.
      Lambda binders body
        | (implicits@(_ : _), explicits) <- span ((== Implicit) . binderPlicity) binders,
          any (Patterns.constructorBinder environment names) explicits ->
            checkExpression environment names scope (Lambda implicits (Lambda explicits body)) expected
        | any (Patterns.constructorBinder environment names) binders ->
            Patterns.checkCases (patternChecker environment names) scope [Row [maybe Wildcard Name (binderName binder) | binder <- binders] body] expected
      Lambda (Binder {..} : remaining) body -> case expected of
        N.VPi Implicit domain codomain | binderPlicity == Explicit -> introduceImplicit domain codomain
        N.VPi plicity domain codomain -> do
          unless (plicity == binderPlicity) (E.failure "implicit and explicit lambda arguments do not match")
          -- a binder's domain is an annotation; its normal form would unfold
          -- every definition in a slot's type.
          domainTerm <- quoteFolded scope domain
          forM_ binderAnnotation \annotation -> do
            (_, actual) <- inferAnnotation environment names scope annotation
            E.unify (scopeContext scope) actual domain
          (current, resultType) <- bindDomain scope binderName domain codomain
          bodyTerm <- checkExpression environment names current (Lambda remaining body) resultType
          pure (Core.Lambda plicity domainTerm bodyTerm)
        -- a lambda against a path type is a path; its body at each end must
        -- be that end of the type.
        N.VPath family left right | binderPlicity == Explicit -> do
          intervalAnnotation names scope "a path's" binderAnnotation
          let current = extend scope binderName N.VInterval
          resultType <- E.instantiate family (N.VNeutral (N.NLocal (depth scope)))
          bodyTerm <- checkExpression environment names current (Lambda remaining body) resultType
          let endpoint point expectedEnd = do
                actual <- E.evaluate (K.atPoint (scopeContext scope) point) bodyTerm
                E.unify (scopeContext scope) actual expectedEnd
          endpoint I.Zero left
          endpoint I.One right
          pure (PathLambda bodyTerm)
        _ -> inferred expected
      Lambda [] body -> checkExpression environment names scope body expected
      Application function arguments
        | Just lambda <- placeholderLambda function arguments -> checkExpression environment names scope lambda expected
      -- a composition's base hath the expected type.
      Application function@(Name name) (Argument Explicit sides : arguments)
        | name == "compose",
          primitiveName name names scope -> do
            (points, base) <- compositionArguments arguments
            baseTerm <- checkExpression environment names scope base expected
            fst <$> composition environment names scope function name sides points baseTerm expected
        | name `elem` ["glue", "unglue"],
          primitiveName name names scope -> do
            (term, actual) <- inferExpression environment names scope expression
            specialise names scope term actual expected
      -- a glued value's sides are in its glue type's cases, its base value in
      -- the base. the kernel checketh that each side is the base value on its
      -- face.
      Application function@(Name "englue") [Argument Explicit (Cases rows), Argument Explicit value]
        | primitiveName "englue" names scope,
          N.VGlue base cases <- expected -> do
            recordPrimitive "englue" False function
            unless (length rows == length cases) (E.failure "a glued value hath one side for each case of its glue type")
            baseTerm <- quoteFolded scope base
            valueTerm <- checkExpression environment names scope value base
            sides <- forM (zip rows cases) \(Row {rowPatterns, rowBody}, GlueCase _ caseType equivalence) -> do
              face <- systemFace environment names scope rowPatterns
              (inner, sideType) <- onFace scope face caseType
              (,) <$> (GlueCase face <$> quoteFolded scope caseType <*> quoteFolded scope equivalence) <*> checkExpression environment names inner rowBody sideType
            let term = GlueIn baseTerm sides valueTerm
            actual <- inferCore scope term
            specialise names scope term actual expected
        | primitiveName "englue" names scope -> E.failure "'englue' taketh a system and a base value, against a glue type"
      -- a written type with holes learnth from the expected type before the body
      -- is checked. a polymorphic annotation is specialised instead.
      Ascription body annotation -> checkAscription environment names scope body annotation expected (checkExpression environment names)
      Block declarations body -> fst <$> localDefinitions environment names scope declarations (\current -> (,expected) <$> checkExpression environment names current body expected)
      Cases rows -> Patterns.checkCases (patternChecker environment names) scope rows expected
      -- an unknown expected type would depend on the matched values; the
      -- match inferreth a result type without them instead.
      Match {} | isJust (E.metaSpine expected) -> inferred expected
      Match scrutinees rows -> Patterns.checkMatch (patternChecker environment names) scope scrutinees rows expected
      -- an expected implicit input is introduced before any other expression is
      -- checked, so a polymorphic value meeteth a polymorphic type.
      _
        | N.VPi Implicit domain codomain <- expected -> introduceImplicit domain codomain
      -- a bundle still unknown may wait in a stuck equation, as `w` doth in
      -- `?B ?F = w list`; without it the comatch would fail, so it is split.
      Comatch Nothing fields -> do
        when (isJust (E.metaSpine expected)) (E.repeatProgress (solveDeterminedInstances environment names >> E.approximate))
        (term, actual) <- E.force expected >>= \record -> comatch environment names scope record fields
        specialise names scope term actual folded
      _ -> inferred expected
    -- an omitted implicit binder shifteth the context but introduceth no name.
    introduceImplicit domain codomain = do
      domainTerm <- quoteFolded scope domain
      (current, resultType) <- bindDomain scope Nothing domain codomain
      Core.Lambda Implicit domainTerm <$> checkExpression environment names current expression resultType
    inferred expected = do
      (term, actual) <- case expression of
        Application Universe _ -> inferExpression environment names scope expression
        Application function arguments
          | not (recursiveApplication scope function) -> inferApplication environment names scope (Just expected) function arguments
        _ -> inferExpression environment names scope expression
      specialise names scope term actual folded

-- `𝕀` nameth the interval where no local or import shadoweth it.
intervalName :: Names -> Scope -> Expression -> Bool
intervalName names scope = \case
  Name "𝕀" -> primitiveName "𝕀" names scope
  _ -> False

recordInterval :: Expression -> Elaboration ()
recordInterval = recordPrimitive "𝕀" True

-- a written built-in, and whether it nameth a type, for the editor.
recordPrimitive :: String -> Bool -> Expression -> Elaboration ()
recordPrimitive name namesType expression =
  forM_ (expressionSpan expression) \span -> E.recordResolved span (K.SymbolId K.PrimitiveModule name) namesType

-- a written binder type where only an interval variable may be bound.
intervalAnnotation :: Names -> Scope -> String -> Maybe Expression -> Elaboration ()
intervalAnnotation names scope owner annotation = forM_ annotation \written -> do
  unless (intervalName names scope written) (E.failure (owner ++ " input is an interval variable, of type 𝕀"))
  recordInterval written

-- a spelling of the core, as `𝕀` and `compose`, that no local, active
-- recursion, or import shadoweth.
primitiveName :: String -> Names -> Scope -> Bool
primitiveName name names scope = Just name `notElem` scopeNames scope && isNothing (lookupName name names) && isNothing (recursiveBinding name scope)

-- `{i ^ {j = 1 ^ u, j = k ^ v}} compose r s a` composeth `a` in its type
-- `A` from `r` to `s`. each row's patterns are equations between interval
-- values, and the row's face is where they all hold. each side is a value
-- of `A` over `i` that at `r` is `a` on its face, and sides agree where both
-- faces hold. a face may not name `i`. the path that at `j` composeth from
-- `r` to `j`, from `a` to the composition, is `{j ^ … compose r j a}`.
composition :: K.Environment -> Names -> Scope -> Expression -> String -> Expression -> (Expression, Expression) -> Term -> N.Value -> Elaboration (Term, N.Value)
composition environment names scope function name sides (from, to) base ty = case sides of
  Lambda [Binder {binderPlicity = Explicit, binderName, binderAnnotation}] (Cases rows) -> do
    recordPrimitive name False function
    intervalAnnotation names scope "a system's" binderAnnotation
    let current = extend scope binderName N.VInterval
    cases <- traverse (row current) rows
    tyTerm <- quoteFolded scope ty
    fromTerm <- checkInterval environment names scope from
    term <- (\toTerm -> Compose tyTerm fromTerm toTerm cases base) <$> checkInterval environment names scope to
    (term,) <$> inferCore scope term
  _ -> E.failure ("'" ++ name ++ "' taketh a system, as `{i ^ {j = 0 ^ a, j = 1 ^ b}}`, first")
  where
    row current Row {rowPatterns, rowBody} = do
      face <- systemFace environment names current rowPatterns
      (inner, sideType) <- onFace current face ty
      side <- checkExpression environment names inner rowBody sideType
      (,side) <$> traverse (\(left, right) -> (,) <$> outer left <*> outer right) face
    outer term = do
      when (0 `elem` freeIndices term) (E.failure "a face cannot name its system's own variable")
      pure (substituteTerm IntervalZero term)

-- a system row's scope and expected type where its face holdeth: a side
-- need only be typed there. an impossible face leaveth both, as its side is
-- never used.
onFace :: Scope -> [(Term, Term)] -> N.Value -> Elaboration (Scope, N.Value)
onFace scope face expected =
  K.faceWith E.operations context face >>= \case
    Nothing -> pure (scope, expected)
    Just solved -> do
      inner <- K.restrictWith E.operations context solved
      restricted <- quoteFolded scope expected >>= E.evaluate inner
      pure (scope {scopeContext = inner}, restricted)
  where
    context = scopeContext scope

-- a system row's face: equations between interval values, where all hold.
systemFace :: K.Environment -> Names -> Scope -> [Expression] -> Elaboration [(Term, Term)]
systemFace environment names scope = traverse \case
  Application (Name "=") [Argument Explicit left, Argument Explicit right]
    | Just "=" `notElem` scopeNames scope -> (,) <$> point left <*> point right
  _ -> E.failure "a system's case is a face, as `j = 1` or `j = k`"
  where
    point expression = checkExpression environment names scope expression N.VInterval

-- a composition's two points and base after its system.
compositionArguments :: [Argument] -> Elaboration ((Expression, Expression), Expression)
compositionArguments = \case
  [Argument Explicit from, Argument Explicit to, Argument Explicit base] -> pure ((from, to), base)
  _ -> E.failure "'compose' taketh a system, the two points it goeth between, and a base"

-- an interval value: a variable, `0`, or `1`. no function yieldeth an
-- interval value, so these spellings are read by the expected interval,
-- whatever they name elsewhere.
checkInterval :: K.Environment -> Names -> Scope -> Expression -> Elaboration Term
checkInterval environment names scope = \case
  LiteralExpression (NaturalValue 0) -> pure IntervalZero
  LiteralExpression (NaturalValue 1) -> pure IntervalOne
  expression -> do
    (term, actual) <- inferExpression environment names scope expression
    E.unify (scopeContext scope) actual N.VInterval
    pure term

-- `* @u` writeth a universe's level: a level name of the declaration's type,
-- a natural number, `u + n`, or `u ⊔ v`.
writtenLevel :: Names -> Scope -> [Argument] -> Elaboration Level
writtenLevel names Scope {scopeNames} = \case
  [Argument Implicit level] -> U.normaliseLevel <$> written level
  _ -> E.failure "`*` taketh one written level, as `* @u`; a universe so written is applied in parentheses, as `(* @u) f`"
  where
    written = \case
      Located span inner -> E.located span (written inner)
      Name name
        | Just name `elem` scopeNames || isJust (lookupName name names) -> E.failure ("'" ++ name ++ "' nameth a value; a level name is a fresh name")
        | otherwise -> E.namedLevel name >>= maybe (E.failure ("the level '" ++ name ++ "' is not written in this declaration's type")) pure
      LiteralExpression (NaturalValue count) -> raised count LZero
      Application (Name "+") [Argument Explicit level, Argument Explicit (LiteralExpression (NaturalValue count))] -> written level >>= raised count
      Application (Name "⊔") [Argument Explicit left, Argument Explicit right] -> LMax <$> written left <*> written right
      _ -> E.failure "a written level is a level name, a natural number, `u + n`, or `u ⊔ v`"
    -- a level is kept as its steps from a name or zero, so a great number
    -- would only fill the memory.
    raised count level
      | count > 32 = E.failure "a written level goeth up by at most 32"
      | otherwise = pure (raiseLevel (toInteger count) level)

-- a written name, a field, or the family after `recur` that checking
-- resolved to a global. an omitted implicit binder may wrap the term. a
-- written `*` and a written global's universes are where their universe
-- holes came from, for an inconsistency to name.
recordWritten :: SourceSpan -> Expression -> Term -> Elaboration ()
recordWritten span expression term = case expression of
  Name name -> forM_ (global term) \(symbol, levels) -> do
    E.recordName span symbol
    traverse_ (E.recordLevelOrigin span ("a universe of '" ++ name ++ "'")) levels
  Recur name -> forM_ (global term) (E.recordName (trailingSpan span name) . fst)
  Projection _ field -> forM_ (global term) (E.recordName (trailingSpan span field) . fst)
  Universe | Sort level <- term -> E.recordLevelOrigin span "`*`" level
  _ -> pure ()
  where
    global = \case
      Core.Lambda _ _ body -> global body
      other -> case fst (termSpine other) of
        Global symbol levels -> Just (symbol, levels)
        _ -> Nothing

-- ordinary and recursive bodies share ascription checking. omitted implicit
-- binders enter the scope before an annotation is read; written holes learn
-- from the expected type. recursion must not discard a written annotation.
checkAscription :: K.Environment -> Names -> Scope -> Expression -> Expression -> N.Value -> (Scope -> Expression -> N.Value -> Elaboration Term) -> Elaboration Term
checkAscription environment names scope body annotation expected checkBody =
  E.force expected >>= \case
    N.VPi Implicit domain codomain | not (writtenImplicit annotation) -> do
      domainTerm <- quoteFolded scope domain
      (current, resultType) <- bindDomain scope Nothing domain codomain
      Core.Lambda Implicit domainTerm <$> checkAscription environment names current body annotation resultType checkBody
    expected -> do
      (_, annotationValue) <- inferAnnotation environment names scope annotation
      E.force annotationValue >>= \case
        -- a header whose slots leave their types to inference taketh them
        -- from the expected type when the two agree, so the body is checked
        -- against known slot types.
        written@(N.VPi Implicit _ _) ->
          E.attempt (E.unify (scopeContext scope) written expected) >>= \case
            Just () -> checkBody scope body expected
            Nothing -> do
              term <- checkBody scope body written
              specialise names scope term written expected
        written -> do
          E.unify (scopeContext scope) written expected
          -- an expected type that still waiteth on a hole, as a constructor's
          -- input before its result is known, saith less than the
          -- annotation, which a case function needeth to read its inputs.
          waiting <- isJust . E.metaSpine <$> E.force expected
          checkBody scope body (if waiting then written else expected)
  where
    writtenImplicit = \case
      Product (Parameter {parameterPlicity = Implicit} : _) _ -> True
      Located _ inner -> writtenImplicit inner
      _ -> False

specialise :: Names -> Scope -> Term -> N.Value -> N.Value -> Elaboration Term
specialise names scope = go
  where
    go term actual expected =
      E.force actual >>= \case
        N.VPi Implicit domain codomain
          | shouldSpecialise expected -> do
              (argumentTerm, argumentValue) <- implicitArgument names (scopeContext scope) domain
              resultType <- E.instantiate codomain argumentValue
              go (Apply Implicit term argumentTerm) resultType expected
        forced -> do
          target <- E.force expected
          converted <- convert term forced target
          case converted of
            Just written -> do
              ty <- E.infer (scopeContext scope) written
              written <$ E.unify (scopeContext scope) ty expected
            Nothing -> term <$ E.unify (scopeContext scope) actual expected
    -- a path standeth where a function over the interval is expected, as
    -- that function, and a function over the interval where a path is, its
    -- ends being checked. both are applied alike, so the tidier may reduce
    -- `{i ^ i p}` to `p`.
    convert term actual target = case (actual, target) of
      (N.VPath _ left right, N.VPi Explicit domain _) ->
        E.force domain >>= \case
          N.VInterval -> do
            leftTerm <- shiftTerm 1 <$> quoteFolded scope left
            rightTerm <- shiftTerm 1 <$> quoteFolded scope right
            pure (Just (Core.Lambda Explicit Interval (PathApply (shiftTerm 1 term) (Local 0) leftTerm rightTerm)))
          _ -> pure Nothing
      (N.VPi Explicit domain _, N.VPath {}) ->
        E.force domain >>= \case
          N.VInterval -> pure (Just (PathLambda (Apply Explicit (shiftTerm 1 term) (Local 0))))
          _ -> pure Nothing
      _ -> pure Nothing
    -- an unknown expected type receiveth an instance, as in hindley-milner.
    shouldSpecialise (N.VPi Implicit _ _) = False
    shouldSpecialise _ = True

localDefinitions :: K.Environment -> Names -> Scope -> [Declaration] -> (Scope -> Elaboration (Term, N.Value)) -> Elaboration (Term, N.Value)
localDefinitions _ _ scope [] body = body scope
localDefinitions environment names scope (Declaration {..} : remaining) body = do
  (value, ty) <- inferDefinition environment names scope declarationName declarationAnnotation declarationBody
  -- the stored annotation nameth its definitions: the normal form of an
  -- unannotated let's type, such as one over rational products, may be huge.
  annotation <- quoteFolded scope ty
  actual <- eval scope value
  (bodyTerm, resultType) <- localDefinitions environment names (define scope (Just declarationName) actual ty) remaining body
  pure (Let annotation value bodyTerm, resultType)
localDefinitions _ _ _ (declaration : _) _ = E.failure (kind ++ " must be top-level")
  where
    kind = case declaration of
      InductiveDeclaration {} -> "type declarations"
      HostDeclaration {} -> "foreign bindings"
      AssumptionDeclaration {} -> "axiom assumptions"
      ClassDeclaration {} -> "class and bizen"
      InstanceDeclaration {} -> "class and bizen"
      _ -> "bring and show"

-- top-level and local lets share annotation and recursion checking. a visible
-- outer binding, including active recursion evidence, still referreth to it.
inferDefinition :: K.Environment -> Names -> Scope -> String -> Maybe Expression -> Expression -> Elaboration (Term, N.Value)
inferDefinition environment names scope name declared declaredBody =
  let known input = Just input `elem` scopeNames scope || isJust (lookupName input names)
      (written, body) = maybe (Nothing, declaredBody) (first Just . bindDefinitionRequirements names known declaredBody) declared
      (annotated, source) = case (written, body) of
        (Nothing, Ascription inner annotation) -> (Just annotation, inner)
        _ -> (written, body)
   in case annotated of
        Nothing
          | recursiveDefinition environment names scope name source -> E.failure "a recursive definition needs a type annotation"
          | otherwise -> inferExpression environment names scope source
        Just annotation -> do
          (_, expected) <- settleAnnotation environment names (inferAnnotation environment names scope annotation)
          term <- checkDefinition environment names scope name source expected
          pure (term, expected)

-- a let's body against its known type. a free reference to its own name is
-- structural recursion.
checkDefinition :: K.Environment -> Names -> Scope -> String -> Expression -> N.Value -> Elaboration Term
checkDefinition environment names scope name source expected
  | recursiveDefinition environment names scope name source = checkRecursiveExpression environment names scope name source expected
  | otherwise = checkExpression environment names scope source expected

-- a let's own name refereth to itself, shadowing an imported name, as every
-- later reference doth; only a local binding hideth it.
recursiveDefinition :: K.Environment -> Names -> Scope -> String -> Expression -> Bool
recursiveDefinition environment names scope name source =
  let visible = Just name `elem` scopeNames scope || isJust (recursiveBinding name scope)
   in not visible && name `Set.member` referencedNames environment names source

checkRecursiveExpression :: K.Environment -> Names -> Scope -> String -> Expression -> N.Value -> Elaboration Term
checkRecursiveExpression environment names scope name body expected = case body of
  Located span inner -> E.located span (checkRecursiveExpression environment names scope name inner expected)
  Ascription inner annotation -> checkAscription environment names scope inner annotation expected (\current -> checkRecursiveExpression environment names current name)
  _ -> Patterns.elaborateRecursive (patternChecker environment names) scope name expected body

-- recursion detection useth free names, respecting source binders.
referencedNames :: K.Environment -> Names -> Expression -> Set.Set String
referencedNames environment names = freeNames (isJust . Patterns.constructorNamed environment names) Set.empty
