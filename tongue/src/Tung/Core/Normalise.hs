{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | normalisation by evaluation for the checked dependent core. evaluation
-- assumeth well-typed terms and acyclic globals; it is not a termination checker.
module Tung.Core.Normalise
  ( Value (..),
    Closure (..),
    Line (..),
    Neutral (..),
    neutralSpine,
    pattern VConstant,
    applyNeutral,
    constructorForm,
    evaluate,
    instantiate,
    quote,
    normalise,
    MetaResolver,
    Normaliser (..),
    openNormaliser,
    evaluateWith,
    openEnvironment,
    closed,
    evaluateGlued,
    instantiateWith,
    applyValueWith,
    quoteWith,
    quoteFoldedWith,
    quoteShaped,
    openGlued,
    applyGluedSpine,
    quoteSignatureWith,
    normaliseSignature,
    solvedGluedWith,
    unfoldOnceWith,
    forceWith,
    etaFamily,
    etaFields,
    field,
    reduceNeutral,
    pathApplyWith,
    intervalValue,
    pointOf,
  )
where

import Control.Monad (foldM, zipWithM)
import Data.List (elemIndex)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing)
import Tung.Core.Interval qualified as I
import Tung.Core.Kan
import Tung.Core.Literal (constructedLiteral, literalType, literalValue, valueLiteral)
import Tung.Core.Syntax
import Tung.Core.Universe (normaliseLevel)
import Tung.Core.Value
import Tung.Identity (SymbolId (..))
import Tung.Primitive (HostBinding (..), HostSignature (..), HostType (..), HostValue (..), consConstructorId, emptyConstructorId, hostConstructor, integerNegativeId, integerPositiveId, listName, naturalSuccessorId, pureOperation)

evaluate :: Globals -> [Value] -> Term -> Either String Value
evaluate = evaluateWith . closed

-- the result is forced at its head, so callers see the same values as before
-- definitions were glued; nested positions may stay folded.
evaluateWith :: Normaliser -> [Value] -> Term -> Either String Value
evaluateWith normaliser environment = \case
  term@Apply {} ->
    application normaliser environment term >>= \case
      (True, value) -> Right value
      (False, value) -> forceWith normaliser value
  term -> evaluateGlued normaliser environment term >>= forceWith normaliser

-- an application, its function and inputs evaluated glued. an eliminator
-- reduceth once on its written spine, as 'forceStep' saith, rather than once
-- for each partial application. the flag marketh an eliminator's result,
-- which is already forced: its rules force what they give, and a neutral
-- that it leaveth was just found stuck, so forcing would try it in vain.
application :: Normaliser -> [Value] -> Term -> Either String (Bool, Value)
application normaliser environment term = do
  let (function, arguments) = termSpine term
  functionValue <- evaluateGlued normaliser environment function
  argumentValues <- traverse (traverse (evaluateGlued normaliser environment)) arguments
  case functionValue of
    VNeutral neutral@(NGlobal name _)
      | Just definition@Definition {definitionBody = Eliminator {}} <- Map.lookup name (normalGlobals normaliser) ->
          (True,) <$> reduceSpine normaliser (Just definition) (applyNeutral neutral argumentValues)
    _ -> (False,) <$> applyGluedSpine normaliser functionValue argumentValues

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
  -- a domain stayeth folded, as lean's binder type is stored as written: a
  -- morphism `(a ⸴ b) ➝ (c ⸴ d)` keepeth its category for unification, which
  -- its forced form, a pair of morphisms, hath lost.
  Pi plicity domain codomain -> do
    domainValue <- evaluateGlued normaliser environment domain
    pure (VPi plicity domainValue (Closure environment codomain))
  Lambda plicity domain body -> do
    domainValue <- evaluateWith normaliser environment domain
    pure (VLambda plicity domainValue (Closure environment body))
  term@Apply {} -> snd <$> application normaliser environment term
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
  Field index value -> evaluateGlued normaliser environment value >>= gluedField normaliser index
  Interval -> Right VInterval
  IntervalZero -> Right (VIntervalValue I.Zero)
  IntervalOne -> Right (VIntervalValue I.One)
  Path family left right -> VPath (Closure environment family) <$> evaluateGlued normaliser environment left <*> evaluateGlued normaliser environment right
  PathLambda body -> Right (VPathLambda (Closure environment body))
  Coerce family from to value -> do
    fromPoint <- interval from
    toPoint <- interval to
    valueValue <- evaluateGlued normaliser environment value
    coerceWith normaliser (Closure environment family) fromPoint toPoint valueValue
  Carry family from to value -> formalCoerce (Closure environment family) <$> interval from <*> interval to <*> evaluateGlued normaliser environment value
  -- a case whose equations cannot hold is dropped.
  Compose ty from to cases base -> do
    tyValue <- evaluateGlued normaliser environment ty
    fromPoint <- interval from
    toPoint <- interval to
    caseValues <- traverse (\(face, side) -> fmap (,Closure environment side) <$> faceOf face) cases
    baseValue <- evaluateGlued normaliser environment base
    composeWith normaliser tyValue fromPoint toPoint (catMaybes caseValues) baseValue
  Glue base cases -> glueType <$> value base <*> glueCases cases
  GlueIn base cases inner -> do
    baseValue <- value base
    caseValues <- catMaybes <$> traverse (\(glued, side) -> glueCase glued >>= traverse \kept -> (kept,) <$> value side) cases
    glueValue baseValue caseValues <$> value inner
  Unglue base cases inner -> do
    baseValue <- value base
    caseValues <- glueCases cases
    value inner >>= unglueWith normaliser baseValue caseValues
  PathApply path at left right -> do
    point <- interval at
    leftValue <- evaluateGlued normaliser environment left
    rightValue <- evaluateGlued normaliser environment right
    pathValue <- evaluateGlued normaliser environment path
    pathApplyWith normaliser pathValue point leftValue rightValue
  where
    -- glue's parts stay folded, as an equivalence that `coerce_≃` giveth
    -- should until its fields are read.
    value = evaluateGlued normaliser environment
    interval term = evaluateGlued normaliser environment term >>= pointOf
    faceOf face = I.solve <$> traverse (\(left, right) -> (,) <$> interval left <*> interval right) face
    glueCase glued = faceOf (caseFace glued) >>= traverse \solved -> traverseGlueCase (const (Right solved)) value glued
    glueCases cases = catMaybes <$> traverse glueCase cases
    -- global bodies are closed; the caller's local environment is irrelevant.
    transparent name levels term =
      let normalLevels = map normaliseLevel levels
       in Right (VGlued name normalLevels [] (evaluateWith normaliser [] (instantiateCheckedLevels normalLevels term)))

-- a path at an endpoint is that endpoint of its type, whatever the path; a
-- path lambda is instantiated, and any other path is stuck.
pathApplyWith :: Normaliser -> Value -> I.Point -> Value -> Value -> Either String Value
pathApplyWith normaliser path point left right = case point of
  I.Zero -> Right left
  I.One -> Right right
  I.Variable _ ->
    forceWith normaliser path >>= \case
      VPathLambda closure -> instantiateWith normaliser closure (intervalValue point)
      VNeutral neutral -> Right (VNeutral (NPathApply neutral point left right))
      _ -> Left "path application of a non-path"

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
instantiateWith normaliser (Native (Line body)) argument = body normaliser argument >>= forceWith normaliser

-- a folded definition unfolded once, the definitions that its body nameth
-- kept folded; any other value is no folded definition.
unfoldOnceWith :: Normaliser -> Value -> Either String (Maybe Value)
unfoldOnceWith normaliser = \case
  VGlued name levels spine _
    | Just Definition {definitionBody} <- Map.lookup name (normalGlobals normaliser),
      Just term <- case definitionBody of
        Transparent term -> Just term
        EliminationTarget _ term -> Just term
        _ -> Nothing ->
        evaluateGlued normaliser [] (instantiateCheckedLevels levels term) >>= \body -> Just <$> applyGluedSpine normaliser body spine
  -- a field of a folded value unfoldeth with it: the field is read from what
  -- the value unfoldeth to, so `p.0` of a bizen's dictionary `p` reacheth
  -- the parent dictionary that bizen holdeth.
  VGluedField index record _ -> unfoldOnceWith normaliser record >>= traverse (gluedField normaliser index)
  _ -> Right Nothing

-- a field of a value, kept folded while the value is.
gluedField :: Normaliser -> Int -> Value -> Either String Value
gluedField normaliser index = \case
  record@VGlued {} -> Right (VGluedField index record (field normaliser index record))
  record@VGluedField {} -> Right (VGluedField index record (field normaliser index record))
  record -> field normaliser index record

-- a closure applied to its input, keeping definitions folded.
openGlued :: Normaliser -> Closure -> Value -> Either String Value
openGlued normaliser (Closure environment body) argument = evaluateGlued normaliser (argument : environment) body
openGlued normaliser (Native (Line body)) argument = body normaliser argument

applyValueWith :: Normaliser -> Plicity -> Value -> Value -> Either String Value
applyValueWith normaliser plicity function argument =
  forceWith normaliser function >>= \case
    VLambda expected _ closure
      | plicity == expected -> instantiateWith normaliser closure argument
      -- the runner's functions cross as native closures that know no
      -- plicity.
      | Native _ <- closure -> instantiateWith normaliser closure argument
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
    glued@VGluedField {} -> forceWith normaliser glued
    forced -> Right forced

forceStep :: Normaliser -> Value -> Either String Value
forceStep normaliser = \case
  VGlued _ _ _ unfolded -> unfolded >>= forceWith normaliser
  VGluedField _ _ unfolded -> unfolded >>= forceWith normaliser
  VNeutral (NMeta identity arguments) ->
    resolveMeta normaliser identity >>= \case
      Nothing -> Right (VNeutral (NMeta identity arguments))
      Just solution -> do
        function <- evaluateWith normaliser [] solution
        applySpine normaliser function [(Explicit, argument) | argument <- arguments]
  -- every neutral is made by a rule that found no step, and without holes
  -- nothing that it waiteth on can change.
  value@VNeutral {} | not (normalHoles normaliser) -> Right value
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
  VNeutral (NField index value) -> field normaliser index (VNeutral value)
  VNeutral (NPathApply path point left right) -> pathApplyWith normaliser (VNeutral path) point left right
  VNeutral (NCoerce family from to value) -> coerceWith normaliser family from to value
  VNeutral (NCompose ty from to cases base) -> composeWith normaliser ty from to cases base
  VNeutral (NUnglue base cases value) -> unglueWith normaliser base cases (VNeutral value)
  value -> Right value

-- a field of a constructor application is its argument after the family's
-- parameters; on a neutral value the field stayeth neutral.
field :: Normaliser -> Int -> Value -> Either String Value
field normaliser index value =
  forceWith normaliser value >>= \case
    VConstant constructor _ arguments
      | Just (parameters, _) <- constructorInfo (normalGlobals normaliser) constructor ->
          case drop (parameters + index) arguments of
            (_, argument) : _ -> Right argument
            [] -> Left "field of an unsaturated constructor"
    VNeutral neutral -> Right (VNeutral (NField index neutral))
    _ -> Left "field of a non-constructor value"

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
  (NGlobal eliminator levels, arguments) -> case headDefinition of
    -- a literal case chooseth once both compared values are literals.
    Just Definition {definitionBody = Host "literal_case" _}
      | [_, _, (Explicit, value), (Explicit, written), (Explicit, yes), (Explicit, no)] <- arguments ->
          (,) <$> forceWith normaliser value <*> forceWith normaliser written >>= \case
            (VLiteral _ actual, VLiteral _ expected) -> Right (if actual == expected then yes else no)
            _ -> stuck
    Just Definition {definitionType, definitionBody = Host key model}
      | Just (HostBinding {hostSignature = HostSignature {hostVariables, hostArguments}}, operation) <- pureOperation key,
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
    Just Definition {definitionBody = Eliminator family} -> eliminate eliminator levels family arguments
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
            VConstant family levels arguments
              | Just Definition {definitionType, definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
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
    eliminate eliminator levels family arguments = do
      (info@InductiveInfo {..}, prefixCount, total) <- eliminatorCounts (normalGlobals normaliser) family
      if length arguments < total
        then stuck
        else do
          let (applied, extra) = splitAt total arguments
              prefix = map snd (take prefixCount applied)
              indices = take (length inductiveIndexPlicities) (drop prefixCount applied)
              (major, _) = last applied
              motive = prefix !! (inductiveParameterCount + fromMaybe 0 (elemIndex family inductiveFamilies))
              -- the eliminator applied to another value, at its indices.
              eliminated step at value = reduceNeutral step (applyNeutral (NGlobal eliminator levels) (take prefixCount applied ++ at ++ [(major, value)]))
              motiveAt step at value = foldM (\function (plicity, argument) -> applyValueWith step plicity function argument) motive (at ++ [(Explicit, value)])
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
              -- a path constructor at its points is its method's path
              -- there, between the ends of its type eliminated: an end
              -- that is itself a path is eliminated at each of its points.
              (NPathApply {}, [])
                | (core, layers@(_ : _)) <- pathLayers value,
                  (NGlobal constructor constructorLevels, constructorArguments) <- neutralSpine core,
                  Just (fields, rule) <- constructorRule (normalGlobals normaliser) family info constructor,
                  length constructorArguments == inductiveConstructorParameterCount + length fields -> do
                    let (parameters, values) = splitAt inductiveConstructorParameterCount constructorArguments
                        lifted step ty end =
                          forceWith step ty >>= \case
                            VPath line left right -> pure . VPathLambda $ native \current point -> do
                              target <- pointOf point
                              applied <- pathApplyWith current end target left right
                              next <- instantiateWith current line point
                              lifted current next applied
                            _ -> eliminated step indices end
                        liftedEnds line left right =
                          (,)
                            <$> (instantiateWith normaliser line (intervalValue I.Zero) >>= \at -> lifted normaliser at left)
                            <*> (instantiateWith normaliser line (intervalValue I.One) >>= \at -> lifted normaliser at right)
                    body <- instantiateLevels levels rule
                    method <- evaluateWith normaliser (reverse (prefix ++ map snd values)) body
                    ty <- constructorResult normaliser constructor constructorLevels parameters (map snd values)
                    applyPointsWith normaliser liftedEnds method ty [point | (point, _, _) <- layers] >>= \(result, _) -> applySpine normaliser result extra
              -- a formal composition is eliminated by composing in the
              -- motive, along the motive at the composition to each point,
              -- from the base eliminated, its sides eliminated on their faces.
              (NCompose ty from to cases base, [])
                | Just (composed, _, _, _) <- familyApplied normaliser ty,
                  composed == family -> do
                    let line = native \step point -> pointOf point >>= \target -> composeWith step ty from target cases base >>= motiveAt step indices
                        sides = [(face, native \step point -> substituteClosure step (I.substitution face) side >>= \restricted -> instantiateWith step restricted point >>= eliminated step indices) | (face, side) <- cases]
                    start <- eliminated normaliser indices base
                    composeAlong normaliser line from to sides start >>= \result -> applySpine normaliser result extra
              -- a formal coercion is eliminated by coercing along the
              -- motive at the coercion to each point, from its value
              -- eliminated at the line's indices at the start.
              (NCarry line from to base, []) -> do
                let indicesAt step = carriedIndices step line
                    motiveLine = native \step point -> pointOf point >>= \target -> indicesAt step point >>= \at -> motiveAt step at (formalCoerce line from target base)
                start <- indicesAt normaliser (intervalValue from) >>= \at -> eliminated normaliser at base
                coerceWith normaliser motiveLine from to start >>= \result -> applySpine normaliser result extra
              (headValue, _)
                | Just (_, _, count) <- etaInfo info,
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
      _ -> True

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
      | VGluedField index record unfolded <- value = case unfold of
          Nothing -> Field index <$> go context depth record
          Just shouldUnfold -> do
            forced <- unfolded >>= forceWith normaliser
            if shouldUnfold context depth forced then go context depth forced else Field index <$> go context depth record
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
        VInterval -> Right Interval
        VIntervalValue point -> intervalTerm depth point
        VPath family left right -> Path <$> scoped context depth family <*> go context depth left <*> go context depth right
        VPathLambda body -> PathLambda <$> scoped context depth body
        VGlue base cases -> Glue <$> go context depth base <*> glueCases context depth cases
        VGlueIn base cases inner ->
          GlueIn
            <$> go context depth base
            <*> traverse (\(glued, side) -> (,) <$> glueCase context depth glued <*> go context depth side) cases
            <*> go context depth inner
        VGlued {} -> Left "a forced value is still folded"
        VGluedField {} -> Left "a forced value is still folded"
    applied context depth name levels =
      foldM (\function (plicity, argument) -> Apply plicity function <$> argumentTerm context depth plicity argument) (Global name (map normaliseLevel levels))
    -- implicit arguments, such as dictionaries, are not shown, so they stay
    -- folded instead of being walked.
    argumentTerm context depth plicity argument = case plicity of
      Implicit | foldImplicit -> quoteFoldedWith normaliser depth argument
      _ -> go context depth argument
    binder context depth constructor domain closure = constructor <$> go context depth domain <*> scoped context depth closure
    glueCase context depth = traverseGlueCase (faceTerm depth) (go context depth)
    glueCases context depth = traverse (glueCase context depth)
    -- a closure's body under a fresh variable.
    scoped context depth closure = openGlued normaliser closure (VNeutral (NLocal depth)) >>= go context (depth + 1)
    neutralTerm context depth = \case
      NLocal level
        | level < 0 || level >= depth -> Left "neutral local outside quotation scope"
        | otherwise -> Right (Local (depth - level - 1))
      NGlobal name levels -> Right (Global name (map normaliseLevel levels))
      NApply plicity function argument -> Apply plicity <$> neutralTerm context depth function <*> argumentTerm context depth plicity argument
      NMeta identity arguments -> Meta identity <$> traverse (go context depth) arguments
      NField index value -> Field index <$> neutralTerm context depth value
      NPathApply path point left right -> PathApply <$> neutralTerm context depth path <*> intervalTerm depth point <*> go context depth left <*> go context depth right
      NCoerce family from to value -> Coerce <$> scoped context depth family <*> intervalTerm depth from <*> intervalTerm depth to <*> go context depth value
      NCarry family from to value -> Carry <$> scoped context depth family <*> intervalTerm depth from <*> intervalTerm depth to <*> go context depth value
      NCompose ty from to cases base ->
        Compose
          <$> go context depth ty
          <*> intervalTerm depth from
          <*> intervalTerm depth to
          <*> traverse (\(face, side) -> (,) <$> faceTerm depth face <*> scoped context depth side) cases
          <*> go context depth base
      NUnglue base cases value -> Unglue <$> go context depth base <*> glueCases context depth cases <*> neutralTerm context depth value

-- a point as a term.
intervalTerm :: Int -> I.Point -> Either String Term
intervalTerm depth = \case
  I.Zero -> Right IntervalZero
  I.One -> Right IntervalOne
  I.Variable level
    | level < 0 || level >= depth -> Left "interval variable outside quotation scope"
    | otherwise -> Right (Local (depth - level - 1))

-- a face as its solved equations, so equal faces quote to equal terms.
faceTerm :: Int -> I.Face -> Either String [(Term, Term)]
faceTerm depth = traverse (\(left, right) -> (,) <$> intervalTerm depth left <*> intervalTerm depth right) . I.equations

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
      VPath {} -> True
      VGlue {} -> True
      VConstant name _ _ -> case definitionBody <$> Map.lookup name (normalGlobals normaliser) of
        Just Eliminator {} -> False
        Just DataConstructor {} -> False
        Just (Host key _) -> isNothing (pureOperation key)
        _ -> True
      _ -> False

-- a closed signature with its binder and result structure exposed and its
-- domains folded, as a declared type is stored.
normaliseSignature :: Globals -> Term -> Either String Term
normaliseSignature globals term = evaluateGlued (closed globals) [] term >>= quoteSignatureWith (closed globals) 0

normalise :: Globals -> Int -> Term -> Either String Term
normalise globals depth term
  | depth < 0 = Left "negative normalisation depth"
  | otherwise = evaluate globals (openEnvironment depth) term >>= quote globals depth

-- each open local as itself; the innermost index denoteth the newest level.
openEnvironment :: Int -> [Value]
openEnvironment depth = map (VNeutral . NLocal) (reverse [0 .. depth - 1])
