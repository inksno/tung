-- | top-level declarations: lets, host bindings, types, classes, and bizens.
--
-- types lower to inductive families, and classes to one-constructor dictionary
-- families with accessor members; a bizen's members become local bindings and
-- a dictionary constructor application. instance search resolveth requirements
-- before kernel checking. matches become dependent eliminator applications,
-- and structural and course-of-values recursion share the checked elimination
-- rules. inductive metadata storeth target-labelled recursive fields and
-- checked computation rules, generated and checked once by
-- `Tung.Core.Inductive` and executed by normalisation and the runner. nested
-- specialisation is temporary: only restored public families, their
-- constructors and recursors, and private transparent target aliases enter the
-- environment. interfaces keep the metadata and aliases, while exports keep
-- only declared names. the checking references elaboration collected are
-- attached to inserted symbols.
--
-- `recoverDeclarations` returneth goals apart from its checked result: failed
-- groups and their dependants never enter the private recovery environment,
-- and only fully checked imports provide names.
module Tung.Source.Declaration
  ( insertDeclarations,
    recoverDeclarations,
  )
where

import Control.Monad (foldM, foldM_, forM_, unless, when)
import Control.Monad.Trans.Except (ExceptT (..), except, mapExceptT, runExceptT)
import Control.Monad.Trans.Writer.Strict (Writer, runWriter, writer)
import Data.Bifunctor (first)
import Data.Containers.ListUtils (nubOrd)
import Data.Functor.Identity (Identity (..))
import Data.List (elemIndex, inits, intercalate, nub, uncons)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Data.Traversable (for, mapAccumM)
import Tung.Core.Check qualified as K
import Tung.Core.Host qualified as H
import Tung.Core.Inductive qualified as I
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (Lambda, Literal)
import Tung.Core.Syntax qualified as Core
import Tung.Identity (ModuleId (..), SymbolId (..), inductionSymbol, modelSymbol, parentMark, unmarkedField)
import Tung.Source.Elaborate qualified as Elaborate
import Tung.Source.Environment
import Tung.Source.Error qualified as Error
import Tung.Source.Expression
import Tung.Source.Instance (implicitArgument, resolveInstance, sameInstance, settleAnnotation, solveDeterminedInstances, solveInstances)
import Tung.Source.Parent
import Tung.Source.Scope
import Tung.Source.Syntax
import Tung.Source.Unify qualified as E
import Tung.Token (SourceFailure (..), SourceSpan)

-- universe holes are fresh across the complete declaration, including its
-- annotation and every occurrence of a universe-polymorphic global.
type Elaboration = E.Elaboration

-- a dependency component is inserted atomically. shown flags belong to each
-- declaration, even though every family in a mutual component is checked together.
insertDeclarations :: ModuleId -> SourceProgram -> [(Maybe SourceSpan, Declaration)] -> Either SourceFailure SourceProgram
insertDeclarations owner program declarations = fst (recoverDeclarations owner program declarations)

-- goals are diagnostics, not partial definitions. a failed declaration group
-- leaveth its caller's environment untouched while retaining its checked goals.
-- a checked group keepeth the names its declarations resolved.
recoverDeclarations :: ModuleId -> SourceProgram -> [(Maybe SourceSpan, Declaration)] -> (Either SourceFailure SourceProgram, Report)
recoverDeclarations owner program declarations =
  let (result, report) = runWriter (runExceptT (checkDeclarations owner program declarations))
   in ((\checked -> checked {programNames = reportNames report ++ programNames checked}) <$> result, report)

type Checking = ExceptT SourceFailure (Writer Report)

fromSource :: Either SourceFailure a -> Checking a
fromSource = except

fromString :: Either String a -> Checking a
fromString = fromSource . Error.fromString

failure :: String -> Checking a
failure = fromSource . Error.failure

inContext :: String -> Checking a -> Checking a
inContext prefix = mapExceptT (fmap (Error.inContext prefix))

atSpan :: SourceSpan -> Checking a -> Checking a
atSpan span = mapExceptT (fmap (Error.atSpan span))

elaborateHoles :: SourceProgram -> Elaboration (Term, N.Value) -> Checking (K.Inferred, [Hole], Set.Set SymbolId)
elaborateHoles program = ExceptT . writer . Elaborate.elaborateHolesReport program

elaborateDependencies :: SourceProgram -> Elaboration (Term, N.Value) -> Checking (K.Inferred, Set.Set SymbolId)
elaborateDependencies program action = (\(result, _, references) -> (result, references)) <$> elaborateHoles program action

runWithHoles :: SourceProgram -> Globals -> Elaboration a -> Checking (a, [Constraint])
runWithHoles program base = ExceptT . writer . Elaborate.runWithHoles program base

checkDeclarations :: ModuleId -> SourceProgram -> [(Maybe SourceSpan, Declaration)] -> Checking SourceProgram
checkDeclarations _ program [] = pure program
checkDeclarations owner program [(span, declaration)] = maybe id atSpan span (checkDeclaration owner program (bindRequirements program [declaration] declaration))
checkDeclarations owner program declarations@((span, _) : _) = maybe id atSpan span $ withLevels (map snd declarations) program \program -> do
  let shownNames = Set.fromList [name | (_, ShownDeclaration declaration) <- declarations, InductiveDeclaration {..} <- [unshown declaration], (name, _) <- declaredNames InductiveDeclaration {..}]
      plain = [(span, bindRequirements program (map snd declarations) (unshown declaration)) | (span, declaration) <- declarations]
  defined <- insertInductives owner program [] plain
  withFields <- foldM (insertFields owner) defined (map snd plain)
  pure (exportNames shownNames withFields)

-- a header requirement's unbound inputs become header inputs before any
-- step readeth a bracket. a constructor seeth its type's header inputs, and
-- every header seeth the names its group declareth. a let bindeth its own
-- with its body, in `inferDefinition`. a class's header bindeth them as class
-- parameters; its members bind none, since an input there would be a
-- dictionary field.
bindRequirements :: SourceProgram -> [Declaration] -> Declaration -> Declaration
bindRequirements program@SourceProgram {globalNames} group = bind
  where
    declared = Set.fromList (map fst (concatMap declaredNames group))
    header = bindHeaderRequirements globalNames
    bind = \case
      ShownDeclaration declaration -> ShownDeclaration (bind declaration)
      declaration@InductiveDeclaration {inductiveName, inductiveSignature, inductiveConstructors} ->
        let signature = header declared inductiveSignature
            inputs = Set.fromList [name | Product parameters _ <- [signature], Parameter {parameterName = Just name} <- parameters]
            -- an unusable parent is reported when the bundle is checked.
            inherited = Set.fromList (foldMap (either (const []) (\fields -> [name | (name, Just _) <- fields]) . inheritedFields program) inductiveConstructors)
         in declaration
              { inductiveSignature = signature,
                inductiveConstructors = [rebuiltRecord inductiveName signature constructor {constructorAnnotation = header (declared <> inputs <> inherited) constructorAnnotation} | constructor@ConstructorDeclaration {constructorAnnotation} <- inductiveConstructors]
              }
      declaration@ClassDeclaration {classDeclarationParameters} -> declaration {classDeclarationParameters = bindParameterRequirements globalNames declared classDeclarationParameters}
      declaration@InstanceDeclaration {instanceType} -> declaration {instanceType = header declared instanceType}
      declaration@AssumptionDeclaration {assumptionAnnotation} -> declaration {assumptionAnnotation = header declared assumptionAnnotation}
      declaration@HostDeclaration {hostAnnotation} -> declaration {hostAnnotation = header declared hostAnnotation}
      declaration -> declaration

-- a declaration's written level names are its first universe parameters, in
-- order of first occurrence in its type; a type group shareth them. the rest
-- of the declaration may name only those, as lean's universe names are its
-- header's. a let without a type nameth them in its body.
withLevels :: [Declaration] -> SourceProgram -> (SourceProgram -> Checking SourceProgram) -> Checking SourceProgram
withLevels declarations program check = do
  checked <- check program {programLevels = Map.fromList (zip names [0 ..])}
  -- every definition the declaration made, its constructors and eliminators
  -- too, hath the written levels first, which display nameth.
  let made = Map.keysSet (globals (programEnvironment checked)) `Set.difference` Map.keysSet (globals (programEnvironment program))
  pure
    checked
      { programLevels = Map.empty,
        programLevelNames = if null names then programLevelNames checked else Map.union (Map.fromSet (const names) made) (programLevelNames checked)
      }
  where
    names = nubOrd (concatMap (concatMap levelNames . header . unshown) declarations)
    header = \case
      Declaration {declarationAnnotation, declarationBody} -> [fromMaybe declarationBody declarationAnnotation]
      InductiveDeclaration {inductiveSignature} -> [inductiveSignature]
      ClassDeclaration {classDeclarationParameters, classDeclarationParents, classDeclarationMembers} -> map parameterType classDeclarationParameters ++ classDeclarationParents ++ [ty | ClassMember _ ty <- classDeclarationMembers]
      InstanceDeclaration {instanceType} -> [instanceType]
      AssumptionDeclaration {assumptionAnnotation} -> [assumptionAnnotation]
      HostDeclaration {hostAnnotation} -> [hostAnnotation]
      _ -> []

-- a shown declaration exporteth every name it introduceth.
checkDeclaration :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
checkDeclaration owner program declaration = withLevels [declaration] program \program -> checkNamed owner program declaration

checkNamed :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
checkNamed owner program = \case
  ImportDeclaration {} -> pure program
  declaration@ClassDeclaration {} -> insertClass owner program declaration
  declaration@InstanceDeclaration {} -> insertInstance owner program declaration
  ShownDeclaration declaration -> exportIntroduced program <$> checkNamed owner program declaration
  ReExportDeclaration names -> fromSource (reexportNames program names)
  declaration@InductiveDeclaration {} -> insertInductive owner program declaration >>= \defined -> insertFields owner defined declaration
  declaration@AssumptionDeclaration {} -> insertAssumption owner program declaration
  declaration@Declaration {declarationFixpoint = True} -> insertFixpoint owner program declaration
  Declaration {..} -> constant "let" owner program declarationName \identity -> do
    let SourceProgram {..} = program
    (result, holes, references) <- elaborateHoles program (inferDefinition programEnvironment globalNames emptyScope declarationName declarationAnnotation declarationBody)
    environment <- fromString (K.defineInferred programEnvironment identity result)
    pure (introduce declarationName identity environment references (recorded identity result holes program))
  HostDeclaration {..} -> constant "let" owner program hostName \identity -> do
    let SourceProgram {..} = program
    (signature, references) <- elaborateSignature program hostAnnotation
    -- the model is a hidden definition; a call of the binding's own name in
    -- it is structural recursion. it is checked against the binding's checked
    -- type, whose universe parameters stay rigid, so both share them even
    -- when the annotation nameth several universe-polymorphic families.
    let modelIdentity = modelSymbol identity
    modelled <- for hostModel \body -> do
      (result, modelReferences) <- elaborateDependencies program do
        expected <- E.evaluate K.emptyContext (K.inferredTerm signature)
        term <- checkDefinition programEnvironment globalNames emptyScope hostName body expected
        pure (term, expected)
      modelEnvironment <- fromString (lowerSurplus (K.inferredUniverses signature) result >>= K.defineInferred programEnvironment modelIdentity)
      pure (modelEnvironment, modelReferences)
    environment <- fromString (H.defineHost (maybe programEnvironment fst modelled) identity hostKey (modelIdentity <$ hostModel) signature)
    pure (introduce hostName identity environment references program {programReferences = maybe id (Map.insert modelIdentity . snd) modelled programReferences})

-- a top-level constant is checked in its own context. its name is written
-- and not yet declared.
constant :: String -> ModuleId -> SourceProgram -> String -> (SymbolId -> Checking a) -> Checking a
constant keyword owner SourceProgram {localNames} name check = inContext ("in " ++ keyword ++ " '" ++ name ++ "': ") do
  when (name == "_") (failure ("a top-level " ++ keyword ++ " requireth a name"))
  fromSource (repeated localNames [name])
  check (SymbolId owner name)

-- a checked constant joineth the environment and the name table, with the
-- references its source useth.
introduce :: String -> SymbolId -> K.Environment -> Set.Set SymbolId -> SourceProgram -> SourceProgram
introduce name identity environment references program@SourceProgram {programReferences} =
  bindLocal name (FreshName identity universes) program {programEnvironment = environment, programReferences = Map.insert identity references programReferences}
  where
    universes = maybe 0 definitionUniverses (Map.lookup identity (globals environment))

-- a checked source body keepeth its judgement and goals for later audits.
recorded :: SymbolId -> K.Inferred -> [Hole] -> SourceProgram -> SourceProgram
recorded identity result holes program@SourceProgram {checkedDefinitions, programHoles} =
  program {checkedDefinitions = (identity, result) : checkedDefinitions, programHoles = reverse holes ++ programHoles}

-- instance search in a model may leave universe parameters that its type
-- doth not mention; they are set to zero so the model shareth the binding's
-- parameters. the kernel rechecketh the result.
lowerSurplus :: Int -> K.Inferred -> Either String K.Inferred
lowerSurplus kept inferred@K.Inferred {..}
  | inferredUniverses <= kept = Right inferred
  | otherwise = do
      let levels = map LParam [0 .. kept - 1] ++ replicate (inferredUniverses - kept) LZero
      K.Inferred kept <$> traverse (traverseConstraint (instantiateLevel levels)) inferredConstraints <*> instantiateLevels levels inferredTerm <*> instantiateLevels levels inferredType

-- a top-level annotation is a type, checked with the references it useth.
-- a class's parents are fields of its dictionary, not parameters, yet one
-- may be all that fixeth the type of a parameter written `A:`. each is inferred under the signature's
-- parameters and the parents before it, as the constructor's fields are, and
-- dropped; only the equations it solveth remain.
elaborateWithParents :: SourceProgram -> [Expression] -> Expression -> Checking (K.Inferred, Set.Set SymbolId)
elaborateWithParents program@SourceProgram {programEnvironment, globalNames} parents annotation = case annotation of
  Product parameters _ | not (null parents) -> elaborateDependencies program do
    result@(term, kind) <- inferExpression programEnvironment globalNames emptyScope annotation
    _ <- requireUniverse emptyScope kind
    (scope, _) <- bindUniform emptyScope parameters term
    result <$ bindParents programEnvironment globalNames scope parents
  _ -> elaborateSignature program annotation

elaborateSignature :: SourceProgram -> Expression -> Checking (K.Inferred, Set.Set SymbolId)
elaborateSignature program@SourceProgram {programEnvironment, globalNames} annotation = elaborateDependencies program do
  result@(_, kind) <- inferExpression programEnvironment globalNames emptyScope annotation
  requireUniverse emptyScope kind
  pure result

-- a fast body nameth its declaration as a global with the signature's rigid
-- universe parameters, as a host model nameth its binding, so it may call
-- itself anywhere. the kernel storeth it as an opaque fixpoint.
insertFixpoint :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertFixpoint owner program@SourceProgram {..} Declaration {..} = constant "fast" owner program declarationName \identity -> do
  declared <- maybe (failure "a fast declaration requireth a type annotation") pure declarationAnnotation
  let (annotation, body) = bindDefinitionRequirements globalNames (isJust . (`lookupName` globalNames)) declarationBody declared
  (K.Inferred {inferredUniverses, inferredConstraints, inferredTerm}, signatureReferences) <- elaborateSignature program annotation
  let own = Definition inferredUniverses inferredConstraints inferredTerm Assumption
      environment = K.Environment (Map.insert identity own (globals programEnvironment))
      names = insertName declarationName (FixedName identity (map LParam [0 .. inferredUniverses - 1])) globalNames
  (result, holes, references) <- elaborateHoles program {programEnvironment = environment, globalNames = names} do
    expected <- E.evaluate K.emptyContext inferredTerm
    term <- checkExpression environment names emptyScope body expected
    pure (term, expected)
  unless (Set.member identity references) (failure "a fast declaration nameth itself; one that doth not is a let")
  -- instance search may add universe parameters after the signature's; each
  -- self-call passeth them on unchanged, so the recursion stayeth uniform.
  let surplus = map LParam [inferredUniverses .. K.inferredUniverses result - 1]
      extend _ (Global symbol levels) _ | symbol == identity = pure (Global symbol (levels ++ surplus))
      extend _ _ descend = descend
      checked = result {K.inferredTerm = runIdentity (traverseScoped extend (K.inferredTerm result))}
  defined <- fromString (H.defineFixpoint programEnvironment identity checked)
  pure (introduce declarationName identity defined (Set.delete identity (references <> signatureReferences)) (recorded identity checked holes program))
insertFixpoint _ _ _ = failure "expected fast declaration"

-- an assumption checketh only its type; the kernel stores it without a body.
insertAssumption :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertAssumption owner program@SourceProgram {programEnvironment} AssumptionDeclaration {..} = constant "axiom" owner program assumptionName \identity -> do
  (signature, references) <- elaborateSignature program assumptionAnnotation
  environment <- fromString (K.assume programEnvironment identity signature)
  pure (introduce assumptionName identity environment references program)
insertAssumption _ _ _ = failure "expected axiom declaration"

-- what a bundle's constructor inheriteth: each field reached through a parent.
-- the name of a parent keepeth its meaning in the bundle, its type, and hath
-- no binding.
inheritedFields :: SourceProgram -> ConstructorDeclaration -> Either SourceFailure [(String, Maybe NameBinding)]
inheritedFields SourceProgram {programEnvironment, globalNames} constructor =
  concat <$> for [(marked, name) | Just fields <- [constructorRecord constructor], Parameter {parameterName = Just marked@(mark : _), parameterType} <- fields, mark == parentMark, Just name <- [headName parameterType]] \(marked, name) -> do
    family <- Error.fromString (resolveVisible name globalNames)
    fields <- maybe (Error.failure ("a bundle's parent must apply a bundle, and '" ++ name ++ "' is none")) Right (bundleFields (globals programEnvironment) family)
    pure [(fieldName, if fieldHoldsParent then Nothing else Just (InheritedName marked fieldPath (lookupName fieldName globalNames))) | BundleField {..} <- fields]
  where
    headName = \case
      Application function _ -> headName function
      Name name -> Just name
      _ -> Nothing

insertInductive :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertInductive owner program declaration = insertInductives owner program [] [(Nothing, declaration)]

-- `parents` are a class's parent requirements, which its signature doth not
-- take (see 'elaborateWithParents').
insertInductives :: ModuleId -> SourceProgram -> [Expression] -> [(Maybe SourceSpan, Declaration)] -> Checking SourceProgram
insertInductives owner program parents declarations
  | Map.null foretold = declareInductives owner program parents declarations
  | otherwise = do
      declared <- declareInductives owner program {programEnvironment = without foretold} parents declarations
      let given = globals (programEnvironment declared)
      forM_ (Map.toList foretold) \(symbol, definition) ->
        unless (Map.lookup symbol given == Just definition) (failure ("type '" ++ intercalate "', '" names ++ "' must be declared as the compiler knoweth it, for its literals"))
      -- the foretold definitions stay, so that modules share one copy.
      pure declared {programEnvironment = K.Environment (Map.union foretold given)}
  where
    names = [inductiveName | (_, InductiveDeclaration {inductiveName}) <- declarations]
    families = Set.fromList (map (SymbolId owner) names)
    -- `ℕ` is defined before any module, for literals and for `ℤ`; the library
    -- declareth it as any other type, and the two must agree.
    foretold = Map.filterWithKey (\symbol definition -> belongeth symbol (definitionBody definition)) H.primitiveDefinitions
    belongeth symbol = \case
      TypeConstructor _ -> Set.member symbol families
      DataConstructor family _ -> Set.member family families
      Eliminator family -> Set.member family families
      _ -> False
    without = K.Environment . Map.difference (globals (programEnvironment program))

declareInductives :: ModuleId -> SourceProgram -> [Expression] -> [(Maybe SourceSpan, Declaration)] -> Checking SourceProgram
declareInductives owner program@SourceProgram {..} parents declarations = inContext context do
  group <- for declarations \(span, declaration) -> case declaration of
    InductiveDeclaration {..} -> pure (span, inductiveName, inductiveSignature, inductiveConstructors)
    _ -> failure "a mutual group requireth only type declarations"
  let members = concatMap (map fst . declaredNames . snd) declarations
      families = [SymbolId owner name | (_, name, _, _) <- group]
  when ("_" `elem` members) (failure "type and constructor declarations require names")
  fromSource (repeated localNames members)
  -- a bundle's value is taken apart by its fields alone, so nothing could
  -- recur over one that held another of its own type.
  forM_ [(name, ty) | (_, name, _, constructors) <- group, Just fields <- map constructorRecord constructors, ty <- map parameterType fields] \(name, ty) ->
    unless (Set.disjoint (freeNames (const False) Set.empty ty) (Set.fromList [other | (_, other, _, _) <- group])) (failure ("bundle '" ++ name ++ "' cannot hold a value of its own type; use a type"))
  inherited <- fromSource (concat <$> traverse (inheritedFields program) (concat [constructors | (_, _, _, constructors) <- group]))
  unless (null inherited) do
    let given = concat [map unmarkedField (mapMaybe parameterName (parameters ++ fields)) | (_, _, signature, constructors) <- group, Just fields <- map constructorRecord constructors, let parameters = case signature of Product slots _ -> slots; _ -> []]
    forM_ (take 1 (repeatedNames (given ++ map fst inherited))) \field -> failure ("the name '" ++ field ++ "' cometh twice among the parameters, parents, and fields")
  signaturesWithReferences <- for group \(span, name, annotation, constructors) -> maybe id atSpan span do
    let family = SymbolId owner name
        uniform = uniformParameters name constructors annotation
    (signature, references) <- elaborateWithParents program parents annotation
    fromString (K.validate programEnvironment signature)
    -- folded, as the core keepeth it: a parameter `s: ℝ quotient ≈` would
    -- otherwise unfold into real equivalence only to count the indices.
    normal <- fromString (N.normaliseSignature (globals programEnvironment) (K.inferredTerm signature))
    let info = InductiveInfo families (length uniform) (length uniform) (drop (length uniform) (map fst (fst (termTelescope normal)))) [] []
        definition = Definition (K.inferredUniverses signature) (K.inferredConstraints signature) (K.inferredTerm signature) (TypeConstructor info)
    pure ((span, name, constructors, family, uniform, signature, definition), references)
  let (signatures, referenceSets) = unzip signaturesWithReferences
      headerReferences = Set.unions referenceSets
  let provisional = K.Environment (Map.union (Map.fromList [(family, definition) | (_, _, _, family, _, _, definition) <- signatures]) (globals programEnvironment))
  ((raw, references), constraints) <- runWithHoles program (globals provisional) do
    -- a written level stayeth the parameter it is; the core keepeth it.
    let written = Map.size programLevels
    staged <- for signatures \(span, name, constructors, family, uniform, signature, _) -> do
      levels <- (map LParam [0 .. written - 1] ++) <$> E.freshLevels (K.inferredUniverses signature - written)
      rawSignature <- E.fromEither (instantiateLevels levels (K.inferredTerm signature))
      pure (span, name, constructors, family, uniform, levels, rawSignature)
    let names = foldl (\names (_, name, _, family, _, levels, _) -> insertName name (FixedName family levels) names) (foldr (uncurry insertName) globalNames [(name, binding) | (name, Just binding) <- inherited]) staged
    -- all headers are checked before staging. each peer reference shareth its
    -- private universe vector; final insertion jointly generaliseth the group.
    raw <- for staged \(span, _, constructors, family, uniform, levels, rawSignature) -> maybe id E.located span do
      inferCore emptyScope (Global family levels)
      (scope, domains) <- bindUniform emptyScope uniform rawSignature
      -- a constructor taketh the parameters implicitly; one no call writeth
      -- in the header, as `@: object: *`, stayeth unwritten.
      let plicities = [if writable parameterPlicity then Implicit else Searched | Parameter {parameterPlicity} <- uniform]
      (_, checked) <- mapAccumM (elaborateConstructor provisional scope (zip plicities domains) family levels) names (zip [0 ..] constructors)
      pure (family, length uniform, rawSignature, checked)
    -- a constructor annotation may use a class, as a law useth a parent's
    -- members; its dictionaries are found among the constructor's own fields.
    solveInstances provisional names
    remaining <- E.takeInstanceGoals
    unless (null remaining) (E.failure "a bizen requirement hath a type that is still unknown; add an annotation")
    checked <- for raw \(family, parameters, signature, constructors) ->
      (family,parameters,,) <$> E.zonk signature <*> traverse (traverse E.zonk) constructors
    references <- E.takeReferences
    pure (checked, Set.union headerReferences references)
  environment <- fromString (I.inferInductives programEnvironment [I.InductiveDeclaration family (inductionSymbol family) parameters 0 constraints signature constructors | (family, parameters, signature, constructors) <- raw])
  fromSource (Elaborate.universalLevels programLevels (concat [definitionConstraints definition | family <- families, Just definition <- [Map.lookup family (globals environment)]]))
  let definitions = globals environment
      register current name = case Map.lookup (SymbolId owner name) definitions of
        Just definition -> pure (bindLocal name (FreshName (SymbolId owner name) (definitionUniverses definition)) current)
        Nothing -> failure "inductive checker omitted a declared member"
      provenance = Map.union (Map.map (const references) (Map.difference definitions (globals programEnvironment))) programReferences
  foldM register program {programEnvironment = environment, programReferences = provenance} members
  where
    context = case [inductiveName | (_, InductiveDeclaration {inductiveName}) <- declarations] of
      [name] -> "in " ++ (if or [isJust (constructorRecord constructor) | (_, InductiveDeclaration {inductiveConstructors}) <- declarations, constructor <- inductiveConstructors] then "bundle" else "type") ++ " '" ++ name ++ "': "
      names -> "in mutual types '" ++ intercalate "', '" names ++ "': "
    -- a later constructor's path may name an earlier constructor.
    elaborateConstructor environment scope domains family levels names (index, ConstructorDeclaration {..}) = do
      -- a class's parents come before its members, each as a field or merged.
      (inner, bindings) <- bindParents environment names scope parents
      (body, kind) <- inferExpression environment names inner constructorAnnotation
      requireUniverse inner kind
      let annotation = closeBindings bindings body
      let identity = SymbolId owner constructorName
          signature = foldr (uncurry Pi) annotation domains
          -- its universe holes become parameters, and its name supplieth
          -- the same holes, so each use hath the signature as elaborated.
          holes = nub (levels ++ [atom | level <- termLevels signature, atom@LMeta {} <- Set.toList (levelAtoms level)])
          template = mapLevels (mapLevelAtoms \atom -> maybe atom LParam (elemIndex atom holes)) signature
      E.provisional identity (Definition (length holes) [] template (DataConstructor family index))
      pure (insertName constructorName (FixedName identity holes) names, (identity, signature))

-- a bundle's fields use the same checked projections as class members.
insertFields :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertFields owner program InductiveDeclaration {inductiveName, inductiveConstructors = [constructor]}
  | Just fields <- constructorRecord constructor,
    let family = SymbolId owner inductiveName,
    Just Definition {definitionType} <- Map.lookup family (globals (programEnvironment program)) = do
      checked <- maybe (failure "missing bundle constructor") pure (Map.lookup (SymbolId owner (constructorName constructor)) (globals (programEnvironment program)))
      let plicities = map fst (fst (termTelescope definitionType))
          accessors = projections Explicit plicities [] family checked
      foldM defineAccessor program [(fieldAccessor family (unmarkedField field), accessor) | (Parameter {parameterName = Just field}, accessor) <- zip fields accessors]
insertFields _ program _ = pure program

-- generated accessors still cross the kernel boundary. their checked types
-- name their family, retaining its proof dependencies through the usual graph.
defineAccessor :: SourceProgram -> (SymbolId, K.Inferred) -> Checking SourceProgram
defineAccessor program (identity, inferred) = do
  environment <- fromString (K.defineInferred (programEnvironment program) identity inferred)
  pure program {programEnvironment = environment, checkedDefinitions = (identity, inferred) : checkedDefinitions program}

-- named header inputs and requirements are parameters while every
-- constructor's written result passeth them unchanged; the rest are indices,
-- as in a GADT.
uniformParameters :: String -> [ConstructorDeclaration] -> Expression -> [Parameter]
uniformParameters family constructors (Product parameters _) =
  map snd (takeWhile uniform (zip [0 ..] parameters))
  where
    -- an input that no call writeth, as `@: object: *` or the requirement
    -- `@: A ring`, is fixed by the later inputs' types or by search, and is
    -- never written in a result, so it needeth no name to stay a parameter.
    uniform (_, Parameter {parameterPlicity})
      | not (writable parameterPlicity) = True
    uniform (index, Parameter {parameterPlicity, parameterName = Just name}) =
      let position = length [() | Parameter {parameterPlicity = earlier} <- take index parameters, earlier == parameterPlicity, writable earlier]
       in all (passes parameterPlicity position name . result . constructorAnnotation) constructors
    uniform _ = False
    result = \case
      Product _ codomain -> result codomain
      other -> other
    -- each slot is compared with the written argument of its plicity.
    passes plicity position name = \case
      Application (Name head) arguments
        | head == family,
          written <- [argument | Argument actual argument <- arguments, actual == plicity],
          length written > position ->
            case written !! position of
              Name given -> given == name
              _ -> False
      -- an unrecognised result keepeth the header's reading.
      _ -> True
uniformParameters _ _ _ = []

bindUniform :: Scope -> [Parameter] -> Term -> Elaboration (Scope, [Term])
bindUniform scope parameters signature = first fst <$> mapAccumM bind (scope, signature) parameters
  where
    bind (current, rest) Parameter {parameterName} =
      eval current rest >>= E.force >>= \case
        N.VPi _ domain codomain -> do
          (domainTerm, inner, next) <- bindQuoted current parameterName domain codomain
          result <- quoteFolded inner next
          pure ((inner, result), domainTerm)
        _ -> E.failure "uniform inductive parameters requireth a product signature"

-- `class name: [parameters; *] parent { members }` becometh a
-- one-constructor family, one accessor per member, and one instance per parent.
insertClass :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertClass owner program ClassDeclaration {..} = inContext ("in class '" ++ classDeclarationName ++ "': ") do
  -- `B: * out` marketh a parameter that instance search findeth.
  let parents = classDeclarationParents
      (parameters, outputs) = unzip [(parameter {parameterName = Just (fromMaybe ("#requirement_" ++ show index) parameterName), parameterType = inner}, output) | (index, parameter@Parameter {parameterName, parameterType}) <- zip [0 :: Int ..] classDeclarationParameters, let (inner, output) = outputType parameterType]
  -- a requirement, as `@: object category`, is a parameter found where the
  -- class is applied, so every dictionary over the same arguments shareth it;
  -- a parent is a field of each dictionary.
  unless (and [parameterPlicity parameter == Explicit | (parameter, True) <- zip parameters outputs]) (failure "an output parameter is written name:type out, without '@'")
  -- an implicit parameter that applieth no class, as `@object: *` before
  -- `→: [object; object; *]`, is inferred where the class is applied, so a later
  -- explicit parameter's type nameth it, or the type of a later implicit one
  -- that is itself inferred, as `@a: object` before `f: a → b`.
  -- from the last parameter back, `named` holdeth what later types name.
  let inferred named Parameter {parameterPlicity, parameterName, parameterType}
        | parameterPlicity == Explicit = Just (Set.union named (mentioned parameterType))
        | isClass program parameterType = Just named
        | Just name <- parameterName, Set.member name named = Just (Set.union named (mentioned parameterType))
        | otherwise = Nothing
      mentioned = freeNames (const False) Set.empty
  when (isNothing (foldM inferred Set.empty (reverse parameters))) (failure "an implicit class parameter is a requirement, written @name:class, or a type that a later explicit parameter's type nameth")
  unless (and [plicity == Implicit | Parameter plicity Nothing _ <- classDeclarationParameters]) (failure "a class parameter is written name:type, a requirement @:class, and a parent after the signature")
  fromSource (repeated (localNames program) (classDeclarationName : [name | ClassMember name _ <- classDeclarationMembers]))
  -- member types may name earlier fields, including laws.
  let members = [(name, ty) | ClassMember name ty <- classDeclarationMembers]
      constructor = classDeclarationName ++ "_make"
      -- a requirement is found by search, which a written `@x` skippeth.
      family = Application (Name classDeclarationName) [Argument Explicit (Name name) | Parameter {parameterPlicity = Explicit, parameterName = Just name} <- parameters]
      memberFields = [Parameter Explicit (Just name) ty | (name, ty) <- members]
      declaration =
        InductiveDeclaration
          classDeclarationName
          (Product parameters Universe)
          [ConstructorDeclaration constructor (Product memberFields family)]
  defined <- insertInductives owner program parents [(Nothing, declaration)]
  familySymbol <- fromSource (symbolOf classDeclarationName defined)
  constructorSymbol <- fromSource (symbolOf constructor defined)
  parentFamilies <- traverse (`classOf` program) parents
  -- the pieces of merged parents are found once the constructor is checked.
  -- each merged accessor is elaborated under the ones before it.
  let merging current = mergedParents (programEnvironment current) (globalNames defined) familySymbol (map parameterName parameters) parents
      overlapping = or (zipWith (any . (not .) . Set.disjoint) families (inits families))
      families = map (reachable (globalNames program)) parentFamilies
  merged <- if overlapping then fst <$> runWithHoles defined (globals (programEnvironment defined)) (map (\(index, pieces, _, _) -> (index, pieces)) <$> merging defined) else pure []
  let pieces = zipWith (\index _ -> lookup index merged) [1 ..] parents
      registered = defined {globalNames = registerClass familySymbol (ClassInfo (map fst members) parentFamilies pieces [] [] outputs [] (mapMaybe use [parameterType | Parameter {parameterPlicity, parameterType} <- parameters, parameterPlicity /= Explicit]) (concatMap holdings (mapMaybe use parents))) (globalNames defined)}
      explicit = [name | Parameter {parameterPlicity = Explicit, parameterName = Just name} <- parameters]
      use = \case
        Application (Name name) arguments
          | Just binding <- lookupName name (globalNames program),
            Just symbol <- bindingSymbol binding,
            Map.member symbol (nameClasses (globalNames program)),
            Just positions <- traverse (\case Argument Explicit (Name argument) -> elemIndex argument explicit; _ -> Nothing) arguments ->
              Just (ClassUse binding positions)
        _ -> Nothing
      holdings held@(ClassUse binding positions) =
        held
          : [ ClassUse ancestor (map (positions !!) places)
            | Just ClassInfo {classHoldings} <- [bindingSymbol binding >>= (`Map.lookup` nameClasses (globalNames program))],
              ClassUse ancestor places <- classHoldings
            ]
  -- parent projections come first, so a law's type can use a parent's
  -- members through the dictionary.
  -- each accessor is built from the checked constructor, not elaborated
  -- again: its type is the field's type, with earlier fields projected.
  checked <- maybe (failure "missing class constructor") pure (Map.lookup constructorSymbol (globals (programEnvironment registered)))
  -- a header requirement is found wherever the class is applied, so no
  -- call writeth it; the dictionary is written as `@_: class`.
  let plicities = map parameterPlicity parameters
      count = definitionUniverses checked
      levels = map LParam [0 .. count - 1]
      -- a merged parent's pieces are read as raw fields.
      fieldSymbols = concat [maybe [Just (parentAccessor familySymbol index)] (map (const Nothing)) piece | (index, piece) <- zip [1 ..] pieces] ++ map (Just . SymbolId owner . fst) members
      accessors = Map.fromList [(symbol, accessor) | (Just symbol, accessor) <- zip fieldSymbols (projections Implicit plicities fieldSymbols familySymbol checked)]
      define rebuilt current symbol = do
        accessor <- maybe (failure "missing class accessor") pure (Map.lookup symbol accessors)
        introduceAccessor symbol accessor {K.inferredType = foldMerged rebuilt (K.inferredType accessor)} current
      introduceAccessor symbol inferred current =
        bindLocal (symbolName symbol) (FreshName symbol (K.inferredUniverses inferred)) <$> defineAccessor current (symbol, inferred)
      defineParent (current, rebuilt) (index, parentFamily, piece) = do
        let symbol = parentAccessor familySymbol index
        (inserted, known) <- case piece of
          Nothing -> (,rebuilt) <$> define rebuilt current symbol
          Just _ -> do
            (inferred, _) <- elaborateDependencies current do
              (body, ty) <- merging current >>= \found -> maybe (E.failure "missing merged parent") pure (listToMaybe [(body, ty) | (number, _, body, ty) <- found, number == index])
              let close = overDictionary Implicit plicities familySymbol checked
              (close Core.Lambda body,) <$> eval emptyScope (close Pi ty)
            shared <- fromString (lowerSurplus count inferred)
            let body = iterate (\case Core.Lambda _ _ inner -> inner; other -> other) (K.inferredTerm shared) !! (length plicities + 1)
            (,rebuilt ++ [(body, accessorApplied symbol levels plicities 0)]) <$> introduceAccessor symbol shared current
        pure (registerInstance True False parentFamily symbol inserted, known)
  (withParents, rebuilt) <- foldM defineParent (registered, []) (zip3 [1 ..] parentFamilies pieces)
  foldM (define rebuilt) withParents [SymbolId owner name | (name, _) <- members]
  where
    classOf parent current = maybe (failure "a parent must apply a class") pure (classSymbol parent current)
    isClass current = isJust . (`classSymbol` current)
    classSymbol ty current = case ty of
      Application (Name name) _ -> named name
      Name name -> named name
      _ -> Nothing
      where
        named name
          | Just (FreshName symbol _) <- lookupName name (globalNames current),
            Map.member symbol (nameClasses (globalNames current)) =
              Just symbol
          | otherwise = Nothing
insertClass _ _ _ = failure "expected class declaration"

-- `B: * out` marketh a parameter that instance search findeth.
outputType :: Expression -> (Expression, Bool)
outputType = \case
  Application (Name "out") [Argument Explicit inner] -> (inner, True)
  ty -> (ty, False)

-- one accessor per field: replace earlier fields by projections from the
-- same value. data values are explicit inputs; class dictionaries are implicit.
-- the accessor taketh the family's parameters with the given plicities, while
-- the family keepeth its own. de bruijn indices avoid generated source binders.
-- a class's earlier fields are projected by their accessors, given in field
-- order, as lean's structure projections are, so a later member's type
-- keepeth that member's head: a category's `▽` taketh `a → b`, which unifieth
-- with a written `→` by inputs, where the raw field would be stuck on the
-- dictionary's hole. a data family, whose `_` fields have no accessor, giveth
-- none and keepeth raw fields.
projections :: Plicity -> [Plicity] -> [Maybe SymbolId] -> SymbolId -> Definition -> [K.Inferred]
projections valuePlicity parameterPlicities accessorSymbols family checked@Definition {definitionUniverses, definitionConstraints, definitionType} =
  [ K.Inferred definitionUniverses definitionConstraints (wrap Core.Lambda (Field index (Local 0))) (wrap Pi (project index field))
  | (index, (_, field)) <- zip [0 ..] fields
  ]
  where
    fields = drop (length parameterPlicities) (fst (termTelescope definitionType))
    levels = map LParam [0 .. definitionUniverses - 1]
    wrap = overDictionary valuePlicity parameterPlicities family checked
    -- field `index` seeth the parameters and earlier fields; under the
    -- accessor it seeth the parameters and the projected value.
    project index =
      runIdentity . traverseScoped \bound term descend -> case term of
        Local local
          | local < bound -> pure term
          | outer <- local - bound,
            outer < index,
            earlier <- index - 1 - outer ->
              pure case drop earlier accessorSymbols of
                Just symbol : _ -> accessorApplied symbol levels parameterPlicities bound
                _ -> Field earlier (Local bound)
          | otherwise -> pure (Local (local - index + 1))
        _ -> descend

-- bindeth a family's parameters and then a value of it, as its accessors do.
overDictionary :: Plicity -> [Plicity] -> SymbolId -> Definition -> (Plicity -> Term -> Term -> Term) -> Term -> Term
overDictionary valuePlicity parameterPlicities family Definition {definitionUniverses, definitionType} binder body =
  foldr (\(plicity, (_, domain)) -> binder (if valuePlicity == Implicit || plicity == Explicit then accessorPlicity plicity else plicity) domain) (binder valuePlicity valueType body) (zip parameterPlicities parameters)
  where
    parameterCount = length parameterPlicities
    parameters = take parameterCount (fst (termTelescope definitionType))
    levels = map LParam [0 .. definitionUniverses - 1]
    valueType = foldl (\function (plicity, index) -> Apply plicity function (Local index)) (Global family levels) (zip parameterPlicities (reverse [0 .. parameterCount - 1]))

-- members lower to ordinary lets and the class's checked constructor.
-- registration addeth the complete, kernel-checked dictionary to instance search.
insertInstance :: ModuleId -> SourceProgram -> Declaration -> Checking SourceProgram
insertInstance owner program@SourceProgram {..} InstanceDeclaration {..} = inContext ("in bizen of '" ++ writtenClass instanceType ++ "': ") do
  let identity = fresh (0 :: Int)
  let definitions = Map.fromList [(name, row) | row@(Name name, _, _) <- instanceMembers]
  (result, memberHoles, references) <- elaborateHoles program do
    foldM_ member Set.empty instanceMembers
    annotation <- settleAnnotation programEnvironment globalNames do
      (annotation, kind) <- inferExpression programEnvironment globalNames emptyScope instanceType
      annotation <$ requireUniverse emptyScope kind
    expected <- eval emptyScope annotation
    term <- lowerDictionary program emptyScope expected (writtenNames instanceType) definitions
    pure (term, expected)
  family <- resultClass (K.inferredType result)
  environment <- fromString (K.defineInferred programEnvironment identity result)
  -- two bizens with one pattern would make selection incoherent.
  let existing = maybe [] classInstances (Map.lookup family classes)
  when (any (sameInstance environment identity) existing) (failure "a bizen with the same type already exists")
  let registered = registerInstance False instanceFallback family identity program {programEnvironment = environment, checkedDefinitions = (identity, result) : checkedDefinitions}
  pure registered {programHoles = reverse memberHoles ++ programHoles, programReferences = Map.insert identity references programReferences}
  where
    member seen (written, _, _) = case written of
      Name name | Set.member name seen -> atName written ("bizen member repeateth '" ++ name ++ "'")
      Name name -> pure (Set.insert name seen)
      _ -> atName written "a bizen's member needeth a name"
    writtenNames (Product parameters result) = map parameterName parameters ++ writtenNames result
    writtenNames _ = []
    -- private spellings cannot collide with present or later source names;
    -- every generated identity must also be absent from the whole environment.
    fresh index =
      let symbol = SymbolId owner ("#instance_" ++ show index)
       in if Map.member symbol (globals programEnvironment) then fresh (index + 1) else symbol
    classes = nameClasses globalNames
    resultClass = \case
      Pi Implicit _ codomain -> resultClass codomain
      Pi Explicit _ _ -> failure "a bizen type taketh only implicit parameters"
      term
        | (Global family _, _) <- termSpine term,
          Map.member family classes ->
            pure family
      _ -> failure "a bizen type must end in a class application"
    writtenClass = \case
      Product _ result -> writtenClass result
      Application (Name name) _ -> name
      Name name -> name
      _ -> "?"
insertInstance _ _ _ = failure "expected bizen declaration"

-- an error at the name of a member's row.
atName :: Expression -> String -> Elaboration a
atName written = maybe id E.located (expressionSpan written) . E.failure

-- constructor domains type the members. each
-- supplied field becometh one ordinary let, in constructor order, so later
-- fields see earlier values and types. its own right-hand side still seeth the
-- global accessor. no retry changeth how a source name is resolved.
lowerDictionary :: SourceProgram -> Scope -> N.Value -> [Maybe String] -> Map.Map String (Expression, [Argument], Expression) -> Elaboration Term
lowerDictionary SourceProgram {..} = bindHeader
  where
    classes = nameClasses globalNames
    bindHeader scope expected written definitions =
      E.force expected >>= \case
        N.VPi Implicit domain codomain -> do
          let (name, rest) = fromMaybe (Nothing, []) (uncons written)
          (annotation, current, next) <- bindQuoted scope name domain codomain
          Core.Lambda Implicit annotation <$> bindHeader current next rest definitions
        N.VPi Explicit _ _ -> E.failure "a bizen type taketh only implicit parameters"
        target -> do
          (_, term, used, bindings) <- build scope target definitions
          forM_ (take 1 (Map.toList (definitions `Map.withoutKeys` used))) \(name, (written', _, _)) ->
            atName written' ("'" ++ name ++ "' is not a member of this class or a parent it witnesseth")
          pure (foldr (uncurry Let) term bindings)
    build scope target definitions = do
      (family, familyLevels, arguments, info) <- classApplication globalNames target >>= maybe (E.failure "a bizen type must end in a class application") pure
      constructor <- dictionaryConstructor programEnvironment family
      ty <- inferCore scope (Global constructor familyLevels)
      (head, signature) <- foldM (applyParameter scope) (Global constructor familyLevels, ty) arguments
      let typeOf = parentType programEnvironment family familyLevels (map snd arguments)
      (current, term, used, bindings) <- parents typeOf scope head signature [] [] (zip3 [1 ..] (classParents info) (classPieces info)) (classMembers info) definitions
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
            let argument = projected path (Local 0)
            actual <- inferCore bound argument
            (plicity, expected, codomain) <-
              E.force currentType >>= \case
                N.VPi plicity expected codomain -> pure (plicity, expected, codomain)
                _ -> E.failure "invalid class constructor"
            unless (null path) (agreeing bound parentFamily actual expected)
            fieldValue <- evalArgument bound argument
            next <- E.instantiate codomain fieldValue
            pure (Apply plicity applied argument, next, values ++ [fieldValue])
      (applied, next, values) <- foldM field (shiftTerm (depth current - depth scope + 1) term, ty, held) (fromMaybe [[]] piece)
      (final, body, later, following) <- parents typeOf bound applied next values (dictionaries ++ [value]) rest pending definitions
      pure (final, body, Set.union used later, bindings ++ [(annotation, argument)] ++ following)
    agreeing scope family actual expected =
      E.attempt (E.unify (scopeContext scope) actual expected)
        >>= maybe (E.failure ("the parent '" ++ displayName globalNames family ++ "' doth not share the dictionaries of the parents before it")) pure
    parent scope domain definitions = do
      applied <- classApplication globalNames domain
      let inline = maybe False (\(family, _, _, _) -> not (Set.disjoint (Map.keysSet definitions) (inheritedMembers Set.empty family))) applied
      -- ordinary parent evidence retaineth precedence over inline fields.
      -- search compareth class identities, including imported namesakes.
      existing <- if inline then E.attempt (resolveInstance programEnvironment globalNames (scopeContext scope) domain) else pure Nothing
      case existing of
        Just argument -> pure (scope, argument, Set.empty, [])
        Nothing | inline -> build scope domain definitions
        -- a parent whose class arguments are known is found now, so the
        -- members' types see its fields, as `closed`'s see `→` through
        -- `monoidal` and `category`.
        Nothing -> do
          (argument, _) <- implicitArgument globalNames (scopeContext scope) domain
          solveDeterminedInstances programEnvironment globalNames
          pure (scope, argument, Set.empty, [])
    members scope term ty pending definitions =
      E.force ty >>= \case
        N.VPi Explicit domain codomain
          | name : rest <- pending -> do
              (_, inputs, value') <- maybe (E.failure ("bizen is missing member '" ++ name ++ "'")) pure (Map.lookup name definitions)
              source <- rowFunction (depth scope) domain inputs value'
              annotation <- quoteFolded scope domain
              argument <- checkExpression programEnvironment globalNames scope source domain
              value <- evalArgument scope argument
              next <- E.instantiate codomain value
              let bound = define scope (Just name) value domain
                  applied = Apply Explicit (shiftTerm 1 term) (Local 0)
              (current, body, used, bindings) <- members bound applied next rest definitions
              pure (current, body, Set.insert name used, (annotation, argument) : bindings)
        N.VPi Explicit _ _ -> E.failure "invalid class constructor"
        _ | null pending -> pure (scope, term, Set.empty, [])
        _ -> E.failure "invalid class constructor"
    inheritedMembers seen family
      | family `Set.member` seen = Set.empty
      | Just ClassInfo {classMembers, classParents} <- Map.lookup family classes =
          Set.unions (Set.fromList classMembers : map (inheritedMembers (Set.insert family seen)) classParents)
      | otherwise = Set.empty
