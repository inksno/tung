-- | normalisation by evaluation for the checked dependent core. evaluation
-- assumeth well-typed terms and acyclic globals; it is not a termination checker.
module Tung.Core.Normalise
  ( Value (..),
    Closure (..),
    Neutral (..),
    neutralSpine,
    applyNeutral,
    constructorForm,
    evaluate,
    instantiate,
    quote,
    normalise,
    MetaResolver,
    Normaliser (..),
    evaluateWith,
    openEnvironment,
    closed,
    evaluateGlued,
    instantiateWith,
    applyValueWith,
    quoteWith,
    quoteFoldedWith,
    quoteSignatureWith,
    solvedGluedWith,
    foldedEqualWith,
    quoteDisplayWith,
    forceWith,
    etaFamily,
    etaFields,
  )
where

import Control.Monad (foldM, zipWithM)
import Data.List (find)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Tung.Core.Literal (constructedLiteral, literalConstructor, literalType, literalValue, valueLiteral)
import Tung.Core.Syntax
import Tung.Core.Universe (normaliseLevel)
import Tung.Identity (SymbolId (..), shared)
import Tung.Primitive (HostBinding (..), HostSignature (..), HostType (..), HostValue (..), consConstructorId, emptyConstructorId, findForeignBinding, hostConstructor, integerNegativeId, integerPositiveId, listName, naturalSuccessorId, pureOperation)

data Value
  = VSort Level
  | VPi Plicity Value Closure
  | VLambda Plicity Value Closure
  | VNeutral Neutral
  | VLiteral SymbolId HostLiteral
  | VRecordType [(String, Value)]
  | VRecord [(String, Value)]
  | -- a transparent global applied to its spine, with its unfolding computed
    -- only when forced. evaluation keepeth definitions folded in nested
    -- positions; every public evaluation result is forced at its head.
    VGlued SymbolId [Level] [(Plicity, Value)] (Either String Value)
  deriving stock (Show)

data Closure = Closure [Value] Term
  deriving stock (Show)

-- neutral locals use levels, so extending a context requireth no shifting.
-- neutral applications inherit their plicity check from the core checker.
data Neutral
  = NLocal Int
  | NGlobal SymbolId [Level]
  | NApply Plicity Neutral Value
  | NMeta Int [Value]
  | NProject Neutral String
  | NField Int Neutral
  deriving stock (Show)

-- closures contain syntax and values, never a snapshot of the solution store.
-- elaboration supplieth the current resolver at every evaluation or quotation.
type MetaResolver = Int -> Either String (Maybe Term)

rejectMeta :: MetaResolver
rejectMeta _ = Left "unresolved term inference hole in core"

-- the hole solutions and definitions that evaluation and quotation read.
data Normaliser = Normaliser {resolveMeta :: MetaResolver, normalGlobals :: Globals}

-- checked core hath no holes.
closed :: Globals -> Normaliser
closed = Normaliser rejectMeta

evaluate :: Globals -> [Value] -> Term -> Either String Value
evaluate = evaluateWith . closed

-- the result is forced at its head, so callers see the same values as before
-- definitions were glued; nested positions may stay folded.
evaluateWith :: Normaliser -> [Value] -> Term -> Either String Value
evaluateWith normaliser environment term =
  evaluateGlued normaliser environment term >>= forceWith normaliser

evaluateGlued :: Normaliser -> [Value] -> Term -> Either String Value
evaluateGlued normaliser environment = \case
  Local index
    | index < 0 -> Left "negative local index"
    | otherwise -> case drop index environment of
        value : _ -> Right value
        [] -> Left "unbound local index"
  Global name levels -> case Map.lookup name (normalGlobals normaliser) of
    Nothing -> Left ("unknown global " ++ show name)
    Just definition
      | length levels /= definitionUniverses definition ->
          Left "wrong number of universe arguments"
      | otherwise -> case definitionBody definition of
          Transparent term -> transparent name levels term
          EliminationTarget _ term -> transparent name levels term
          _
            | Just literal <- constructedLiteral name [] -> Right (VLiteral (literalType literal) literal)
            | otherwise -> Right (VNeutral (NGlobal name (map normaliseLevel levels)))
  Sort level -> Right (VSort (normaliseLevel level))
  Pi plicity domain codomain -> do
    domainValue <- evaluateWith normaliser environment domain
    pure (VPi plicity domainValue (Closure environment codomain))
  Lambda plicity domain body -> do
    domainValue <- evaluateWith normaliser environment domain
    pure (VLambda plicity domainValue (Closure environment body))
  -- an eliminator reduceth once on its written spine, as 'forceStep' saith,
  -- rather than once for each partial application.
  term@Apply {} -> do
    let (function, arguments) = termSpine term
    functionValue <- evaluateGlued normaliser environment function
    argumentValues <- traverse (traverse (evaluateGlued normaliser environment)) arguments
    case functionValue of
      VNeutral neutral@(NGlobal name _)
        | Just definition@Definition {definitionBody = Eliminator {}} <- Map.lookup name (normalGlobals normaliser) ->
            reduceSpine normaliser (Just definition) (applyNeutral neutral argumentValues)
      _ -> applyGluedSpine normaliser functionValue argumentValues
  Let _ value body -> do
    valueValue <- evaluateGlued normaliser environment value
    evaluateGlued normaliser (valueValue : environment) body
  -- a solved hole evaluateth to its solution folded, as a written term would;
  -- forced, a dictionary would become its bizen's whole record.
  Meta identity arguments -> do
    argumentValues <- traverse (evaluateGlued normaliser environment) arguments
    resolveMeta normaliser identity >>= \case
      Nothing -> Right (VNeutral (NMeta identity argumentValues))
      Just solution -> do
        function <- evaluateGlued normaliser [] solution
        applyGluedSpine normaliser function [(Explicit, argument) | argument <- argumentValues]
  Literal name value -> Right (VLiteral name value)
  RecordType fields -> VRecordType <$> traverse (traverse (evaluateGlued normaliser environment)) fields
  Record fields -> VRecord <$> traverse (traverse (evaluateGlued normaliser environment)) fields
  Project record name -> evaluateGlued normaliser environment record >>= project normaliser name
  Field index value -> evaluateGlued normaliser environment value >>= field normaliser index
  where
    -- global bodies are closed; the caller's local environment is irrelevant.
    transparent name levels term =
      let normalLevels = map normaliseLevel levels
       in Right (VGlued name normalLevels [] (evaluateWith normaliser [] (instantiateCheckedLevels normalLevels term)))

-- a value applied to a spine of arguments.
applySpine :: Normaliser -> Value -> [(Plicity, Value)] -> Either String Value
applySpine normaliser = foldM (\function (plicity, argument) -> applyValueWith normaliser plicity function argument)

-- applying a folded definition extendeth its spine; its unfolding followeth lazily.
applyGluedSpine :: Normaliser -> Value -> [(Plicity, Value)] -> Either String Value
applyGluedSpine _ function [] = Right function
applyGluedSpine normaliser (VGlued name levels spine unfolded) arguments =
  Right (VGlued name levels (spine ++ arguments) (unfolded >>= \value -> applySpine normaliser value arguments))
-- a lambda's body is evaluated glued too: a solved hole `λ a. #instance_n`
-- applied to its input yieldeth the folded dictionary, not its record.
applyGluedSpine normaliser (VLambda expected _ (Closure environment body)) ((plicity, argument) : rest)
  | plicity == expected = evaluateGlued normaliser (argument : environment) body >>= \next -> applyGluedSpine normaliser next rest
applyGluedSpine normaliser function ((plicity, argument) : rest) =
  applyValueWith normaliser plicity function argument >>= \next -> applyGluedSpine normaliser next rest

instantiate :: Globals -> Closure -> Value -> Either String Value
instantiate = instantiateWith . closed

instantiateWith :: Normaliser -> Closure -> Value -> Either String Value
instantiateWith normaliser (Closure environment body) argument =
  evaluateWith normaliser (argument : environment) body

applyValueWith :: Normaliser -> Plicity -> Value -> Value -> Either String Value
applyValueWith normaliser plicity function argument =
  forceWith normaliser function >>= \case
    VLambda expected _ closure
      | plicity == expected -> instantiateWith normaliser closure argument
      | otherwise -> Left "application plicity differeth from function plicity"
    VNeutral neutral -> reduceNeutral normaliser (NApply plicity neutral argument)
    _ -> Left "application of a non-function"

-- a neutral saved in an older closure may have since acquired a solution.
-- forcing its head also resumeth applications blocked on that metavariable.
forceWith :: Normaliser -> Value -> Either String Value
forceWith normaliser value =
  forceStep normaliser value >>= \case
    -- a reduction may yield a folded value, such as a host model.
    glued@VGlued {} -> forceWith normaliser glued
    forced -> Right forced

forceStep :: Normaliser -> Value -> Either String Value
forceStep normaliser = \case
  VGlued _ _ _ unfolded -> unfolded >>= forceWith normaliser
  VNeutral (NMeta identity arguments) ->
    resolveMeta normaliser identity >>= \case
      Nothing -> Right (VNeutral (NMeta identity arguments))
      Just solution -> do
        function <- evaluateWith normaliser [] solution
        applySpine normaliser function [(Explicit, argument) | argument <- arguments]
  -- a local or inert global never reduceth. an eliminator reduceth on its
  -- whole spine as it would on each prefix in turn, since a prefix shorter
  -- than its arity is stuck and a longer one waiteth on the same scrutinee.
  VNeutral neutral@(NApply plicity function argument) -> case neutralHead neutral of
    NLocal _ -> Right (VNeutral neutral)
    NGlobal name _
      | name `notElem` [naturalSuccessorId, integerPositiveId, integerNegativeId] ->
          case Map.lookup name (normalGlobals normaliser) of
            Just definition@Definition {definitionBody = Eliminator {}} -> reduceSpine normaliser (Just definition) neutral
            Just Definition {definitionBody = Host {}} -> prefixes
            _ -> Right (VNeutral neutral)
    _ -> prefixes
    where
      prefixes =
        forceWith normaliser (VNeutral function) >>= \case
          VNeutral inner -> reduceNeutral normaliser (NApply plicity inner argument)
          headValue -> applyValueWith normaliser plicity headValue argument
  VNeutral (NProject record name) -> project normaliser name (VNeutral record)
  VNeutral (NField index value) -> field normaliser index (VNeutral value)
  value -> Right value

-- a projection reduceth on a record value and stayeth neutral on a variable.
project :: Normaliser -> String -> Value -> Either String Value
project normaliser name record =
  forceWith normaliser record >>= \case
    VRecord fields -> maybe (Left ("record hath no field '" ++ name ++ "'")) Right (lookup name fields)
    VNeutral neutral -> Right (VNeutral (NProject neutral name))
    _ -> Left "projection from a non-record"

-- a field of a constructor application is its argument after the family's
-- parameters; on a neutral value the field stayeth neutral.
field :: Normaliser -> Int -> Value -> Either String Value
field normaliser index value =
  forceWith normaliser value >>= \case
    VNeutral neutral
      | (NGlobal constructor _, arguments) <- neutralSpine neutral,
        Just (parameters, _) <- constructorInfo (normalGlobals normaliser) constructor ->
          case drop (parameters + index) arguments of
            (_, argument) : _ -> Right argument
            [] -> Left "field of an unsaturated constructor"
      | otherwise -> Right (VNeutral (NField index neutral))
    _ -> Left "field of a non-constructor value"

-- the fields of a saturated constructor application of an η family.
etaFields :: Globals -> Neutral -> Maybe [Value]
etaFields globals neutral = case neutralSpine neutral of
  (NGlobal constructor _, arguments) -> etaConstructorFields globals constructor arguments
  _ -> Nothing

-- induction reduceth on constructors and, for an η family, on any neutral
-- that no hole blocketh, through its fields. recursive calls use direct children,
-- never an arbitrary source function or a user-supplied recursion annotation.
reduceNeutral :: Normaliser -> Neutral -> Either String Value
reduceNeutral normaliser neutral = case neutralHead neutral of
  -- most heads are locals, constructors, or type constructors, which never
  -- reduce; the spine is built only for a head that may, and the head's
  -- definition is looked up once.
  NGlobal name _
    | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] -> reduceSpine normaliser Nothing neutral
    | Just definition <- Map.lookup name (normalGlobals normaliser),
      reducible (definitionBody definition) ->
        reduceSpine normaliser (Just definition) neutral
  _ -> Right (VNeutral neutral)
  where
    reducible = \case
      Host {} -> True
      Eliminator {} -> True
      _ -> False

neutralHead :: Neutral -> Neutral
neutralHead = \case
  NApply _ function _ -> neutralHead function
  headValue -> headValue

reduceSpine :: Normaliser -> Maybe Definition -> Neutral -> Either String Value
reduceSpine normaliser headDefinition neutral = case neutralSpine neutral of
  -- a number constructor applied to a literal is a literal.
  (NGlobal name _, [(Explicit, argument)])
    | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] ->
        forceWith normaliser argument >>= \case
          VLiteral _ field | Just literal <- constructedLiteral name [field] -> Right (VLiteral (literalType literal) literal)
          _ -> stuck
  (NGlobal _ levels, arguments) -> case headDefinition of
    -- a literal case chooseth once both compared values are literals.
    Just Definition {definitionBody = Host "literal_case" _}
      | [_, _, (Explicit, value), (Explicit, written), (Explicit, yes), (Explicit, no)] <- arguments ->
          (,) <$> forceWith normaliser value <*> forceWith normaliser written >>= \case
            (VLiteral _ actual, VLiteral _ expected) -> Right (if actual == expected then yes else no)
            _ -> stuck
    Just Definition {definitionType, definitionBody = Host key model}
      | Just operation <- pureOperation key,
        Just HostBinding {hostSignature = HostSignature {hostVariables, hostArguments}} <- findForeignBinding key,
        length arguments == length hostVariables + length hostArguments -> do
          inputs <- sequence <$> zipWithM decode hostArguments (map snd (drop (length hostVariables) arguments))
          case inputs >>= operation of
            Just result -> do
              annotation <- instantiateLevels levels definitionType >>= evaluateWith normaliser []
              ty <- foldM instantiateProduct annotation arguments
              encode ty result
            -- an input that is not a literal unfoldeth the model, kept glued so
            -- goals still show its name.
            Nothing -> case model of
              Just symbol -> do
                function <- evaluateGlued normaliser [] (Global symbol levels)
                applyGluedSpine normaliser function arguments
              Nothing -> stuck
    Just Definition {definitionBody = Eliminator family} -> eliminate levels family arguments
    _ -> stuck
  _ -> stuck
  where
    stuck = Right (VNeutral neutral)
    -- an input computeth only when it is a literal or a list of them.
    decode ty value =
      forceWith normaliser value >>= \case
        VLiteral _ literal -> Right (Just (literalValue literal))
        VNeutral constructed
          | HostApp list [element] <- ty,
            list == listName,
            (NGlobal constructor _, fields) <- neutralSpine constructed ->
              case [field | (Explicit, field) <- fields] of
                []
                  | constructor == emptyConstructorId -> Right (Just (HostList []))
                [first, rest]
                  | constructor == consConstructorId -> do
                      head' <- decode element first
                      tail' <- decode ty rest
                      Right case (head', tail') of
                        (Just value', Just (HostList values)) -> Just (HostList (value' : values))
                        _ -> Nothing
                _ -> Right Nothing
        _ -> Right Nothing
    instantiateProduct ty (plicity, argument) =
      forceWith normaliser ty >>= \case
        VPi expected _ codomain | expected == plicity -> instantiateWith normaliser codomain argument
        _ -> Left "invalid checked host product"
    -- result families retain their checked universes and parameters. field
    -- types come from the instantiated constructor, including nested results.
    encode ty value
      | Just literal <- valueLiteral value =
          forceWith normaliser ty >>= \case
            VNeutral (NGlobal name []) | name == literalType literal -> Right (VLiteral name literal)
            _ -> Left "invalid checked host literal result type"
      | Just (constructor, writtenFields) <- hostConstructor value =
          forceWith normaliser ty >>= \case
            VNeutral neutral
              | (NGlobal family levels, arguments) <- neutralSpine neutral,
                Just Definition {definitionType, definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
                owner == family -> do
                  annotation <- instantiateLevels levels definitionType >>= evaluateWith normaliser []
                  let parameters = [(Implicit, parameter) | (_, parameter) <- arguments]
                  fieldType <- foldM instantiateProduct annotation parameters
                  fields <- encodeFields fieldType writtenFields
                  pure (VNeutral (applyNeutral (NGlobal constructor levels) (parameters ++ fields)))
            _ -> Left "invalid checked host result family"
      | otherwise = Left "invalid checked host result value"
    encodeFields ty [] =
      forceWith normaliser ty >>= \case
        VPi {} -> Left "missing checked host result fields"
        _ -> Right []
    encodeFields ty (value : rest) =
      forceWith normaliser ty >>= \case
        VPi plicity domain codomain -> do
          field <- encode domain value
          remaining <- instantiateWith normaliser codomain field
          ((plicity, field) :) <$> encodeFields remaining rest
        _ -> Left "extra checked host result fields"
    eliminate levels family arguments = do
      (info@InductiveInfo {..}, prefixCount, total) <- eliminatorCounts (normalGlobals normaliser) family
      if length arguments < total
        then stuck
        else do
          let (applied, extra) = splitAt total arguments
              prefix = map snd (take prefixCount applied)
              -- a rule computeth over the prefix and the fields, then taketh
              -- any arguments beyond the eliminated value.
              fire rule values = do
                body <- instantiateLevels levels rule
                result <- evaluateWith normaliser (reverse (prefix ++ values)) body
                applySpine normaliser result extra
          scrutinee <- constructorForm <$> forceWith normaliser (snd (last applied))
          case scrutinee of
            VNeutral value -> case neutralSpine value of
              (NGlobal constructor _, constructorArguments)
                | Just (fields, rule) <- constructorRule (normalGlobals normaliser) family info constructor,
                  length constructorArguments == inductiveConstructorParameterCount + length fields ->
                    fire rule (map snd (drop inductiveConstructorParameterCount constructorArguments))
              (headValue, _)
                | Just (_, _, count) <- etaFamily (normalGlobals normaliser) family,
                  unblocked headValue,
                  [rule] <- inductiveRules ->
                    traverse (\index -> field normaliser index scrutinee) [0 .. count - 1] >>= fire rule
              _ -> stuck
            _ -> stuck
    -- a neutral headed by a hole waiteth for the hole, and a constructor
    -- of another family is no value of this one.
    unblocked = \case
      NMeta {} -> False
      NGlobal name _ | Just Definition {definitionBody = DataConstructor {}} <- Map.lookup name (normalGlobals normaliser) -> False
      NField _ inner -> unblocked (fst (neutralSpine inner))
      NProject inner _ -> unblocked (fst (neutralSpine inner))
      _ -> True

-- a numeric literal readeth as its outer constructor; its fields stay literal
-- so induction, index matching, and unification share the same compact view.
constructorForm :: Value -> Value
constructorForm = \case
  VLiteral _ literal
    | Just (constructor, fields) <- literalConstructor literal ->
        VNeutral (applyNeutral (NGlobal constructor []) [(Explicit, VLiteral (literalType field) field) | field <- fields])
  value -> value

-- a neutral applied to a spine of arguments; 'neutralSpine' undoeth it.
applyNeutral :: Neutral -> [(Plicity, Value)] -> Neutral
applyNeutral = foldl (\function (plicity, argument) -> NApply plicity function argument)

neutralSpine :: Neutral -> (Neutral, [(Plicity, Value)])
neutralSpine = go []
  where
    go arguments (NApply plicity function argument) = go ((plicity, argument) : arguments) function
    go arguments headValue = (headValue, arguments)

-- quotation introduceth a fresh neutral for each binder. the depth turneth its
-- stable level back into a de bruijn index; no eta expansion is performed.
quote :: Globals -> Int -> Value -> Either String Term
quote = quoteWith . closed

quoteWith :: Normaliser -> Int -> Value -> Either String Term
quoteWith normaliser = quoteShaped normaliser False (Just (\_ _ _ -> True)) (const (pure Nothing)) []

-- quotation that keepeth each folded definition as its name and spine. it
-- denoteth the same value as 'quoteWith' and is smaller; elaboration useth it to
-- build motives, so a branch goal still nameth its definitions.
quoteFoldedWith :: Normaliser -> Int -> Value -> Either String Term
quoteFoldedWith normaliser = quoteShaped normaliser True Nothing (const (pure Nothing)) []

-- quotation for goals and messages, as agda simplifieth: a folded definition
-- unfoldeth only when that reacheth a constructor, literal, or record, and a
-- stuck elimination that computeth the same normal form as an enclosing
-- definition applied to the eliminated child is shown as that application, so
-- a goal showeth `rest · l` rather than the eliminator that computeth it.
-- conversion never useth this form.
quoteDisplayWith :: Normaliser -> Int -> Value -> Either String Term
quoteDisplayWith normaliser depth value =
  -- display never faileth where quotation succeedeth.
  either (const (quoteWith normaliser depth value)) Right (quoteShaped normaliser True (Just progress) refold [] depth value)
  where
    -- a constructor, literal, record, or variable is progress. a stuck
    -- computation is not, and neither is a type or function, so an alias
    -- such as `α → β` stayeth folded.
    progress _ _ forced = case forced of
      VLiteral {} -> True
      VRecord {} -> True
      VNeutral neutral -> case neutralSpine neutral of
        (NLocal _, _) -> True
        (NGlobal head _, _)
          | Just Definition {definitionBody = DataConstructor {}} <- Map.lookup head (normalGlobals normaliser) -> True
        _ -> False
      _ -> False
    refold (context, currentDepth, neutral) = case neutralSpine neutral of
      (NGlobal eliminator _, arguments)
        | Just Definition {definitionBody = Eliminator family} <- Map.lookup eliminator (normalGlobals normaliser),
          Right (_, _, arity) <- eliminatorCounts (normalGlobals normaliser) family,
          length arguments >= arity -> do
            let (eliminated, extra) = splitAt arity arguments
                (_, child) = last eliminated
            stuck <- eraseGlobalLevels <$> quoteWith normaliser currentDepth (VNeutral neutral)
            -- the child and the extra arguments take the places, and plicities,
            -- of the definition's own inputs.
            let candidates =
                  [ (name, levels, take position spine ++ [(fst (spine !! position), child)] ++ extra)
                  | (name, levels, spine) <- context,
                    position <- [0 .. length spine - 1],
                    length spine == position + 1 + length extra,
                    map fst (drop (position + 1) spine) == map fst extra
                  ]
            Right (find (\(name, levels, spine) -> candidateNormal currentDepth name levels spine == Right stuck) candidates)
      _ -> Right Nothing
    candidateNormal currentDepth name levels spine = do
      folded <- evaluateGlued normaliser [] (Global name levels)
      applied <- applyGluedSpine normaliser folded spine
      eraseGlobalLevels <$> quoteWith normaliser currentDepth applied

-- one structural walk for normal, folded, and display quotation. normal
-- quotation also unfoldeth implicit inputs; display never useth it for conversion.
-- `Nothing` keepeth a folded definition without forcing its body; a predicate
-- decideth whether its forced value is shown.
-- `refold` may show a stuck neutral as an enclosing definition's application.
quoteShaped ::
  Normaliser ->
  Bool ->
  Maybe ([(SymbolId, [Level], [(Plicity, Value)])] -> Int -> Value -> Bool) ->
  (([(SymbolId, [Level], [(Plicity, Value)])], Int, Neutral) -> Either String (Maybe (SymbolId, [Level], [(Plicity, Value)]))) ->
  [(SymbolId, [Level], [(Plicity, Value)])] ->
  Int ->
  Value ->
  Either String Term
quoteShaped normaliser foldImplicit unfold refold = go
  where
    go context depth value
      | depth < 0 = Left "negative quotation depth"
      | VGlued name levels spine _ <- value,
        Nothing <- unfold =
          applied context depth name levels spine
      | VGlued name levels spine unfolded <- value,
        Just shouldUnfold <- unfold = do
          forced <- unfolded >>= forceWith normaliser
          let inner = if foldImplicit then (name, levels, spine) : context else []
          if shouldUnfold context depth forced
            then go inner depth forced
            else case forced of
              -- a definition that reduced to a stuck call of itself is shown
              -- as that call, so `nil app l` showeth `l`.
              VNeutral neutral ->
                refold (inner, depth, neutral) >>= \case
                  Just (name', levels', spine') -> applied context depth name' levels' spine'
                  Nothing -> applied context depth name levels spine
              _ -> applied context depth name levels spine
      | otherwise =
          solved value >>= \case
            Just solution -> go context depth solution
            Nothing -> forced context depth value
    -- a solved hole is quoted as its solution folded, as 'evaluateGlued'
    -- yieldeth it; forced, a dictionary would become its bizen's whole record.
    solved = solvedGluedWith normaliser
    forced context depth value =
      forceWith normaliser value >>= \case
        VSort level -> Right (Sort (normaliseLevel level))
        VPi plicity domain codomain -> binder context depth (Pi plicity) domain codomain
        VLambda plicity domain body -> binder context depth (Lambda plicity) domain body
        VNeutral neutral ->
          refold (context, depth, neutral) >>= \case
            Just (name, levels, spine) -> applied context depth name levels spine
            Nothing -> neutralTerm context depth neutral
        VLiteral name literal -> Right (Literal name literal)
        VRecordType fields -> RecordType <$> traverse (traverse (go context depth)) fields
        VRecord fields -> Record <$> traverse (traverse (go context depth)) fields
        VGlued {} -> Left "a forced value is still folded"
    applied context depth name levels spine =
      foldM (\function (plicity, argument) -> Apply plicity function <$> argumentTerm context depth plicity argument) (Global name (map normaliseLevel levels)) spine
    -- implicit arguments, such as dictionaries, are not shown, so they stay
    -- folded instead of being walked.
    argumentTerm context depth plicity argument = case plicity of
      Implicit | foldImplicit -> quoteFoldedWith normaliser depth argument
      _ -> go context depth argument
    binder context depth constructor domain closure = do
      domainTerm <- go context depth domain
      bodyValue <- instantiateGlued closure (VNeutral (NLocal depth))
      constructor domainTerm <$> go context (depth + 1) bodyValue
    instantiateGlued (Closure environment body) argument = evaluateGlued normaliser (argument : environment) body
    neutralTerm context depth = \case
      NLocal level
        | level < 0 || level >= depth -> Left "neutral local outside quotation scope"
        | otherwise -> Right (Local (depth - level - 1))
      NGlobal name levels -> Right (Global name (map normaliseLevel levels))
      NApply plicity function argument -> Apply plicity <$> neutralTerm context depth function <*> argumentTerm context depth plicity argument
      NMeta identity arguments -> Meta identity <$> traverse (go context depth) arguments
      NProject record name -> (`Project` name) <$> neutralTerm context depth record
      NField index value -> Field index <$> neutralTerm context depth value

-- quotation for a declared type. a definition whose value is a type former
-- unfoldeth, so a telescope, a class, and a family shew their heads; every
-- other definition stayeth by name, as it was written. a stored type is
-- therefore as large as its source, not as its normal form.
-- a solved hole applied to its spine, as its solution evaluated and applied
-- glued, so the definitions the solution nameth stay folded.
solvedGluedWith :: Normaliser -> Value -> Either String (Maybe Value)
solvedGluedWith normaliser = \case
  VNeutral neutral
    | (NMeta identity arguments, rest) <- neutralSpine neutral ->
        resolveMeta normaliser identity >>= traverse \solution -> do
          function <- evaluateGlued normaliser [] solution
          applyGluedSpine normaliser function ([(Explicit, argument) | argument <- arguments] ++ rest)
  _ -> Right Nothing

quoteSignatureWith :: Normaliser -> Int -> Value -> Either String Term
quoteSignatureWith normaliser = quoteShaped normaliser False (Just former) (const (pure Nothing)) []
  where
    former _ _ = \case
      VSort {} -> True
      VPi {} -> True
      VRecordType {} -> True
      VNeutral neutral
        | (NGlobal name _, _) <- neutralSpine neutral -> case definitionBody <$> Map.lookup name (normalGlobals normaliser) of
            Just Eliminator {} -> False
            Just DataConstructor {} -> False
            Just (Host key _) -> isNothing (pureOperation key)
            _ -> True
      _ -> False

-- whether two values have the same folded quotation, walking both at once so
-- a difference stoppeth the walk; a shared value is equal without a walk.
-- a folded definition against a forced value is compared by quotation.
foldedEqualWith :: Normaliser -> Int -> Value -> Value -> Either String Bool
foldedEqualWith normaliser = go
  where
    go depth left right
      | depth < 0 = Left "negative quotation depth"
      | shared left right = Right True
    go depth (VGlued name levels spine _) (VGlued otherName otherLevels otherSpine _) =
      pure (name == otherName && map normaliseLevel levels == map normaliseLevel otherLevels && length spine == length otherSpine)
        `andThen` spines depth spine otherSpine
    go depth left@VGlued {} right = quoted depth left right
    go depth left right@VGlued {} = quoted depth left right
    go depth left right = do
      actual <- forceWith normaliser left
      expected <- forceWith normaliser right
      case (actual, expected) of
        (VSort level, VSort other) -> Right (normaliseLevel level == normaliseLevel other)
        (VPi plicity domain codomain, VPi otherPlicity otherDomain otherCodomain) -> binder depth plicity domain codomain otherPlicity otherDomain otherCodomain
        (VLambda plicity domain body, VLambda otherPlicity otherDomain otherBody) -> binder depth plicity domain body otherPlicity otherDomain otherBody
        (VNeutral neutral, VNeutral other) -> neutrals depth neutral other
        (VLiteral name literal, VLiteral otherName otherLiteral) -> Right (name == otherName && literal == otherLiteral)
        (VRecordType fields, VRecordType others) -> records depth fields others
        (VRecord fields, VRecord others) -> records depth fields others
        (VGlued {}, _) -> Left "a forced value is still folded"
        (_, VGlued {}) -> Left "a forced value is still folded"
        _ -> Right False
    quoted depth left right = (==) <$> quoteFoldedWith normaliser depth left <*> quoteFoldedWith normaliser depth right
    andThen first rest = first >>= \same -> if same then rest else Right False
    spines depth spine otherSpine = allM (\((plicity, value), (otherPlicity, other)) -> pure (plicity == otherPlicity) `andThen` go depth value other) (zip spine otherSpine)
    records depth fields others = pure (map fst fields == map fst others) `andThen` allM (uncurry (go depth)) (zip (map snd fields) (map snd others))
    binder depth plicity domain (Closure environment body) otherPlicity otherDomain (Closure otherEnvironment otherBody) =
      pure (plicity == otherPlicity) `andThen` go depth domain otherDomain `andThen` do
        let variable = VNeutral (NLocal depth)
        inner <- evaluateGlued normaliser (variable : environment) body
        otherInner <- evaluateGlued normaliser (variable : otherEnvironment) otherBody
        go (depth + 1) inner otherInner
    neutrals depth = curry \case
      (NLocal level, NLocal other)
        | level < 0 || level >= depth || other < 0 || other >= depth -> Left "neutral local outside quotation scope"
        | otherwise -> Right (level == other)
      (NGlobal name levels, NGlobal otherName otherLevels) -> Right (name == otherName && map normaliseLevel levels == map normaliseLevel otherLevels)
      (NApply plicity function argument, NApply otherPlicity otherFunction otherArgument) ->
        pure (plicity == otherPlicity) `andThen` neutrals depth function otherFunction `andThen` go depth argument otherArgument
      (NMeta identity arguments, NMeta otherIdentity otherArguments) ->
        pure (identity == otherIdentity && length arguments == length otherArguments) `andThen` allM (uncurry (go depth)) (zip arguments otherArguments)
      (NProject record name, NProject otherRecord otherName) -> pure (name == otherName) `andThen` neutrals depth record otherRecord
      (NField index value, NField otherIndex other) -> pure (index == otherIndex) `andThen` neutrals depth value other
      _ -> Right False
    allM predicate = foldr (\item rest -> predicate item `andThen` rest) (Right True)

normalise :: Globals -> Int -> Term -> Either String Term
normalise globals depth term
  | depth < 0 = Left "negative normalisation depth"
  | otherwise = evaluate globals (openEnvironment depth) term >>= quote globals depth

-- each open local as itself; the innermost index denoteth the newest level.
openEnvironment :: Int -> [Value]
openEnvironment depth = map (VNeutral . NLocal) (reverse [0 .. depth - 1])
