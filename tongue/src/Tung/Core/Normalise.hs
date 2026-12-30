{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | normalisation by evaluation for the checked dependent core. evaluation
-- assumeth well-typed terms and acyclic globals, so its functions are plain and
-- lazy and have no failure of their own; it is not a termination checker.
module Tung.Core.Normalise
  ( Value (..),
    Closure (..),
    closure,
    native,
    intervalOf,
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
    evaluateAt,
    gluedAt,
    openEnvironment,
    closed,
    broken,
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

import Data.Functor ((<&>))
import Data.List (elemIndex)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import Tung.Core.Interval qualified as I
import Tung.Core.Kan
import Tung.Core.Literal (constructedLiteral, literalType, literalValue, valueLiteral)
import Tung.Core.Syntax
import Tung.Core.Universe (normaliseLevel)
import Tung.Core.Value
import Tung.Identity (SymbolId (..))
import Tung.Primitive (HostBinding (..), HostSignature (..), HostType (..), HostValue (..), consConstructorId, emptyConstructorId, hostConstructor, integerNegativeId, integerPositiveId, listName, naturalSuccessorId, pureOperation)

evaluate :: Globals -> [Value] -> Term -> Value
evaluate = evaluateWith . closed

-- the result is forced at its head, so callers see the same values as before
-- definitions were glued; nested positions may stay folded.
evaluateWith :: Normaliser -> [Value] -> Term -> Value
evaluateWith normaliser = evaluateAt normaliser []

-- a term at its universe parameters' levels.
evaluateAt :: Normaliser -> [Level] -> [Value] -> Term -> Value
evaluateAt normaliser levels environment = \case
  term@Apply {} -> case application normaliser levels environment term of
    (True, value) -> value
    (False, value) -> forceWith normaliser value
  term -> forceWith normaliser (gluedAt normaliser levels environment term)

evaluateGlued :: Normaliser -> [Value] -> Term -> Value
evaluateGlued normaliser = gluedAt normaliser []

-- an application, its function and inputs evaluated glued. an eliminator
-- reduceth once on its written spine, as 'forceStep' saith, rather than once
-- for each partial application. the flag marketh an eliminator's result,
-- which is already forced: its rules force what they give, and a neutral
-- that it leaveth was just found stuck, so forcing would try it in vain.
application :: Normaliser -> [Level] -> [Value] -> Term -> (Bool, Value)
application normaliser levels environment term = case gluedAt normaliser levels environment function of
  VNeutral neutral@(NGlobal name _)
    | Just definition@Definition {definitionBody = Eliminator {}} <- Map.lookup name (normalGlobals normaliser) ->
        (True, reduceSpine normaliser (Just definition) (applyNeutral neutral argumentValues))
  functionValue -> (False, applyGluedSpine normaliser functionValue argumentValues)
  where
    (function, arguments) = termSpine term
    argumentValues = map (fmap (gluedAt normaliser levels environment)) arguments

-- a term with its definitions kept folded. a closure keepeth the levels
-- beside the environment, so opening a definition never rewriteth its body.
gluedAt :: Normaliser -> [Level] -> [Value] -> Term -> Value
gluedAt normaliser levels environment = \case
  Local index -> case drop index environment of
    value : _ -> value
    [] -> broken "unbound local index"
  Global name written -> case definitionBody <$> Map.lookup name (normalGlobals normaliser) of
    Nothing -> broken ("unknown global " ++ show name)
    Just (Transparent term) -> transparent name (map level written) term
    Just (EliminationTarget _ term) -> transparent name (map level written) term
    _
      | Just literal <- constructedLiteral name [] -> VLiteral (literalType literal) literal
      | otherwise -> VNeutral (NGlobal name (map level written))
  Sort written -> VSort (level written)
  -- a domain stayeth folded, as lean's binder type is stored as written: a
  -- morphism `(a ⸴ b) → (c ⸴ d)` keepeth its category for unification, which
  -- its forced form, a pair of morphisms, hath lost.
  Pi plicity domain codomain -> VPi plicity (value domain) (scoped codomain)
  Lambda plicity domain body -> VLambda plicity (evaluateAt normaliser levels environment domain) (scoped body)
  term@Apply {} -> snd (application normaliser levels environment term)
  Let _ bound body -> gluedAt normaliser levels (value bound : environment) body
  -- a solved hole evaluateth to its solution folded, as a written term would;
  -- forced, a dictionary would become its bizen's whole record.
  Meta identity arguments ->
    let argumentValues = map value arguments
     in case resolveMeta normaliser identity of
          Nothing -> VNeutral (NMeta identity argumentValues)
          Just solution -> applyGluedSpine normaliser (evaluateGlued normaliser [] solution) [(Explicit, argument) | argument <- argumentValues]
  Literal name literal -> VLiteral name literal
  Field index record -> gluedField normaliser index (value record)
  Interval -> VInterval
  IntervalZero -> VIntervalValue I.Zero
  IntervalOne -> VIntervalValue I.One
  Path family left right -> VPath (scoped family) (value left) (value right)
  PathLambda body -> VPathLambda (scoped body)
  Coerce family from to inner -> coerceWith normaliser (scoped family) (interval from) (interval to) (value inner)
  Carry family from to inner -> formalCoerce (scoped family) (interval from) (interval to) (value inner)
  -- a case whose equations cannot hold is dropped.
  Compose ty from to cases base ->
    composeWith normaliser (value ty) (interval from) (interval to) [(solved, scoped side) | (face, side) <- cases, Just solved <- [faceOf face]] (value base)
  Glue base cases -> glueType (value base) (glueCases cases)
  GlueIn base cases inner -> glueValue (value base) [(kept, value side) | (glued, side) <- cases, Just kept <- [glueCase glued]] (value inner)
  Unglue base cases inner -> unglueWith normaliser (value base) (glueCases cases) (value inner)
  PathApply path at left right -> pathApplyWith normaliser (value path) (interval at) (value left) (value right)
  where
    level = normaliseLevel . instantiateCheckedLevel levels
    -- glue's parts stay folded, as an equivalence that `coerce_≃` giveth
    -- should until its fields are read.
    value = gluedAt normaliser levels environment
    scoped = Closure levels environment
    interval = pointOf . value
    faceOf face = I.solve [(interval left, interval right) | (left, right) <- face]
    glueCase (GlueCase face ty equivalence) = (\solved -> GlueCase solved (value ty) (value equivalence)) <$> faceOf face
    glueCases = mapMaybe glueCase
    -- global bodies are closed; the caller's local environment is irrelevant.
    transparent name own term = VGlued name own [] (evaluateAt normaliser own [] term)

-- a path at an endpoint is that endpoint of its type, whatever the path; a
-- path lambda is instantiated, and any other path is stuck.
pathApplyWith :: Normaliser -> Value -> I.Point -> Value -> Value -> Value
pathApplyWith normaliser path point left right = case point of
  I.Zero -> left
  I.One -> right
  I.Variable _ -> case forceWith normaliser path of
    VPathLambda body -> instantiateWith normaliser body (intervalValue point)
    VNeutral neutral -> VNeutral (NPathApply neutral point left right)
    _ -> broken "path application of a non-path"

-- a value applied to a spine of arguments.
applySpine :: Normaliser -> Value -> [(Plicity, Value)] -> Value
applySpine normaliser = foldl' (\function (plicity, argument) -> applyValueWith normaliser plicity function argument)

-- applying a folded definition extendeth its spine; its unfolding followeth lazily.
applyGluedSpine :: Normaliser -> Value -> [(Plicity, Value)] -> Value
applyGluedSpine _ function [] = function
applyGluedSpine normaliser (VGlued name levels spine unfolded) arguments =
  VGlued name levels (spine ++ arguments) (applySpine normaliser unfolded arguments)
-- a lambda's body is evaluated glued too: a solved hole `λ a. #instance_n`
-- applied to its input yieldeth the folded dictionary, not its record.
applyGluedSpine normaliser (VLambda expected _ (Closure levels environment body)) ((plicity, argument) : rest)
  | plicity == expected = applyGluedSpine normaliser (gluedAt normaliser levels (argument : environment) body) rest
applyGluedSpine normaliser function ((plicity, argument) : rest) =
  applyGluedSpine normaliser (applyValueWith normaliser plicity function argument) rest

instantiate :: Globals -> Closure -> Value -> Value
instantiate = instantiateWith . closed

instantiateWith :: Normaliser -> Closure -> Value -> Value
instantiateWith normaliser (Closure levels environment body) argument = evaluateAt normaliser levels (argument : environment) body
instantiateWith normaliser (Native (Line body)) argument = forceWith normaliser (body normaliser argument)

-- a folded definition unfolded once, the definitions that its body nameth
-- kept folded; any other value is no folded definition.
unfoldOnceWith :: Normaliser -> Value -> Maybe Value
unfoldOnceWith normaliser = \case
  VGlued name levels spine _ -> case definitionBody <$> Map.lookup name (normalGlobals normaliser) of
    Just (Transparent term) -> unfolded levels spine term
    Just (EliminationTarget _ term) -> unfolded levels spine term
    _ -> Nothing
  -- a field of a folded value unfoldeth with it: the field is read from what
  -- the value unfoldeth to, so `p.0` of a bizen's dictionary `p` reacheth
  -- the parent dictionary that bizen holdeth.
  VGluedField index record _ -> gluedField normaliser index <$> unfoldOnceWith normaliser record
  _ -> Nothing
  where
    unfolded levels spine term = Just (applyGluedSpine normaliser (gluedAt normaliser levels [] term) spine)

-- a field of a value, kept folded while the value is.
gluedField :: Normaliser -> Int -> Value -> Value
gluedField normaliser index = \case
  record@VGlued {} -> VGluedField index record (field normaliser index record)
  record@VGluedField {} -> VGluedField index record (field normaliser index record)
  record -> field normaliser index record

-- a closure applied to its input, keeping definitions folded.
openGlued :: Normaliser -> Closure -> Value -> Value
openGlued normaliser (Closure levels environment body) argument = gluedAt normaliser levels (argument : environment) body
openGlued normaliser (Native (Line body)) argument = body normaliser argument

applyValueWith :: Normaliser -> Plicity -> Value -> Value -> Value
applyValueWith normaliser plicity function argument = case forceWith normaliser function of
  VLambda expected _ body
    | plicity == expected -> instantiateWith normaliser body argument
    -- the runner's functions cross as native closures that know no
    -- plicity.
    | Native _ <- body -> instantiateWith normaliser body argument
    | otherwise -> broken "application plicity differeth from function plicity"
  VNeutral neutral -> reduceNeutral normaliser (NApply plicity neutral argument)
  _ -> broken "application of a non-function"

-- a neutral saved in an older closure may have since acquired a solution.
-- forcing its head also resumeth applications blocked on that metavariable.
forceWith :: Normaliser -> Value -> Value
forceWith normaliser value = case forceStep normaliser value of
  -- a reduction may yield a folded value, such as a host model.
  glued@VGlued {} -> forceWith normaliser glued
  glued@VGluedField {} -> forceWith normaliser glued
  forced -> forced

forceStep :: Normaliser -> Value -> Value
forceStep normaliser = \case
  VGlued _ _ _ unfolded -> forceWith normaliser unfolded
  VGluedField _ _ unfolded -> forceWith normaliser unfolded
  VNeutral (NMeta identity arguments) -> case resolveMeta normaliser identity of
    Nothing -> VNeutral (NMeta identity arguments)
    Just solution -> applySpine normaliser (evaluateWith normaliser [] solution) [(Explicit, argument) | argument <- arguments]
  -- every neutral is made by a rule that found no step, and without holes
  -- nothing that it waiteth on can change.
  value@VNeutral {} | not (normalHoles normaliser) -> value
  -- a local or inert global never reduceth. an eliminator reduceth on its
  -- whole spine as it would on each prefix in turn, since a prefix shorter
  -- than its arity is stuck and a longer one waiteth on the same scrutinee.
  VNeutral neutral@(NApply plicity function argument) -> case neutralHead neutral of
    NLocal _ -> VNeutral neutral
    NGlobal name _
      | name `notElem` [naturalSuccessorId, integerPositiveId, integerNegativeId] ->
          case Map.lookup name (normalGlobals normaliser) of
            Just definition@Definition {definitionBody = Eliminator {}} -> reduceSpine normaliser (Just definition) neutral
            Just Definition {definitionBody = Host {}} -> prefixes
            _ -> VNeutral neutral
    _ -> prefixes
    where
      prefixes = case forceWith normaliser (VNeutral function) of
        VNeutral inner -> reduceNeutral normaliser (NApply plicity inner argument)
        headValue -> applyValueWith normaliser plicity headValue argument
  VNeutral (NField index value) -> field normaliser index (VNeutral value)
  VNeutral (NPathApply path point left right) -> pathApplyWith normaliser (VNeutral path) point left right
  VNeutral (NCoerce family from to value) -> coerceWith normaliser family from to value
  VNeutral (NCompose ty from to cases base) -> composeWith normaliser ty from to cases base
  VNeutral (NUnglue base cases value) -> unglueWith normaliser base cases (VNeutral value)
  value -> value

-- a field of a constructor application is its argument after the family's
-- parameters; on a neutral value the field stayeth neutral.
field :: Normaliser -> Int -> Value -> Value
field normaliser index value = case forceWith normaliser value of
  VConstant constructor _ arguments
    | Just (parameters, _) <- constructorInfo (normalGlobals normaliser) constructor ->
        case drop (parameters + index) arguments of
          (_, argument) : _ -> argument
          [] -> broken "field of an unsaturated constructor"
  VNeutral neutral -> VNeutral (NField index neutral)
  _ -> broken "field of a non-constructor value"

-- induction reduceth on constructors and, for an η family, on any neutral
-- that no hole blocketh, through its fields. recursive calls use direct children,
-- never an arbitrary source function or a user-supplied recursion annotation.
reduceNeutral :: Normaliser -> Neutral -> Value
reduceNeutral normaliser neutral = case neutralHead neutral of
  -- most heads are locals, constructors, or type constructors, which never
  -- reduce; the spine is built only for a head that may, and the head's
  -- definition is looked up once.
  NGlobal name _
    | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] -> reduceSpine normaliser Nothing neutral
    | Just definition <- Map.lookup name (normalGlobals normaliser),
      reducible (definitionBody definition) ->
        reduceSpine normaliser (Just definition) neutral
  _ -> VNeutral neutral
  where
    reducible = \case
      Host {} -> True
      Eliminator {} -> True
      _ -> False

neutralHead :: Neutral -> Neutral
neutralHead = \case
  NApply _ function _ -> neutralHead function
  headValue -> headValue

reduceSpine :: Normaliser -> Maybe Definition -> Neutral -> Value
reduceSpine normaliser headDefinition neutral = case neutralSpine neutral of
  -- a number constructor applied to a literal is a literal.
  (NGlobal name _, [(Explicit, argument)])
    | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] -> case forceWith normaliser argument of
        VLiteral _ inner | Just literal <- constructedLiteral name [inner] -> VLiteral (literalType literal) literal
        _ -> stuck
  (NGlobal eliminator levels, arguments) -> case headDefinition of
    -- a literal case chooseth once both compared values are literals.
    Just Definition {definitionBody = Host "literal_case" _}
      | [_, _, (Explicit, value), (Explicit, written), (Explicit, yes), (Explicit, no)] <- arguments ->
          case (forceWith normaliser value, forceWith normaliser written) of
            (VLiteral _ actual, VLiteral _ expected) -> if actual == expected then yes else no
            _ -> stuck
    Just Definition {definitionType, definitionBody = Host key model}
      | Just (HostBinding {hostSignature = HostSignature {hostVariables, hostArguments}}, operation) <- pureOperation key,
        length arguments == length hostVariables + length hostArguments ->
          case sequence (zipWith decode hostArguments (map snd (drop (length hostVariables) arguments))) >>= operation of
            Just result -> encode (foldl' instantiateProduct (evaluateAt normaliser levels [] definitionType) arguments) result
            -- an input that is not a literal unfoldeth the model, kept glued so
            -- goals still show its name.
            Nothing -> case model of
              Just symbol -> applyGluedSpine normaliser (evaluateGlued normaliser [] (Global symbol levels)) arguments
              Nothing -> stuck
    Just Definition {definitionBody = Eliminator family} -> eliminate eliminator levels family arguments
    _ -> stuck
  _ -> stuck
  where
    stuck = VNeutral neutral
    -- an input computeth only when it is a literal or a list of them.
    decode ty value = case forceWith normaliser value of
      VLiteral _ literal -> Just (literalValue literal)
      VNeutral constructed
        | HostApp list [element] <- ty,
          list == listName,
          (NGlobal constructor _, fields) <- neutralSpine constructed ->
            case [written | (Explicit, written) <- fields] of
              []
                | constructor == emptyConstructorId -> Just (HostList [])
              [first, rest]
                | constructor == consConstructorId,
                  Just value' <- decode element first,
                  Just (HostList values) <- decode ty rest ->
                    Just (HostList (value' : values))
              _ -> Nothing
      _ -> Nothing
    instantiateProduct ty (plicity, argument) = case forceWith normaliser ty of
      VPi expected _ codomain | expected == plicity -> instantiateWith normaliser codomain argument
      _ -> broken "invalid checked host product"
    -- result families retain their checked universes and parameters. field
    -- types come from the instantiated constructor, including nested results.
    encode ty value
      | Just literal <- valueLiteral value = case forceWith normaliser ty of
          VNeutral (NGlobal name []) | name == literalType literal -> VLiteral name literal
          _ -> broken "invalid checked host literal result type"
      | Just (constructor, writtenFields) <- hostConstructor value = case forceWith normaliser ty of
          VConstant family levels arguments
            | Just Definition {definitionType, definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
              owner == family ->
                let parameters = [(Implicit, parameter) | (_, parameter) <- arguments]
                    fieldType = foldl' instantiateProduct (evaluateAt normaliser levels [] definitionType) parameters
                 in VNeutral (applyNeutral (NGlobal constructor levels) (parameters ++ encodeFields fieldType writtenFields))
          _ -> broken "invalid checked host result family"
      | otherwise = broken "invalid checked host result value"
    encodeFields ty values = case (forceWith normaliser ty, values) of
      (VPi plicity domain codomain, value : rest) ->
        let encoded = encode domain value in (plicity, encoded) : encodeFields (instantiateWith normaliser codomain encoded) rest
      (VPi {}, []) -> broken "missing checked host result fields"
      (_, []) -> []
      _ -> broken "extra checked host result fields"
    eliminate eliminator levels family arguments
      | length arguments < total = stuck
      | otherwise = case scrutinee of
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
                length constructorArguments == inductiveConstructorParameterCount + length fields ->
                  let (parameters, values) = splitAt inductiveConstructorParameterCount constructorArguments
                      lifted step ty end = case forceWith step ty of
                        VPath line left right -> VPathLambda $ native \current point ->
                          lifted current (instantiateWith current line point) (pathApplyWith current end (pointOf point) left right)
                        _ -> eliminated step indices end
                      liftedEnds line left right =
                        ( lifted normaliser (instantiateWith normaliser line (intervalValue I.Zero)) left,
                          lifted normaliser (instantiateWith normaliser line (intervalValue I.One)) right
                        )
                      method = ruleAt rule (map snd values)
                      ty = constructorResult normaliser constructor constructorLevels parameters (map snd values)
                   in applySpine normaliser (fst (applyPointsWith normaliser liftedEnds method ty [point | (point, _, _) <- layers])) extra
            -- a formal composition is eliminated by composing in the
            -- motive, along the motive at the composition to each point,
            -- from the base eliminated, its sides eliminated on their faces.
            (NCompose ty from to cases base, [])
              | Just (composed, _, _, _) <- familyApplied normaliser ty,
                composed == family ->
                  let line = native \step point -> motiveAt step indices (composeWith step ty from (pointOf point) cases base)
                      sides = [(face, native \step point -> eliminated step indices (instantiateWith step (substituteClosure step (I.substitution face) side) point)) | (face, side) <- cases]
                   in applySpine normaliser (composeAlong normaliser line from to sides (eliminated normaliser indices base)) extra
            -- a formal coercion is eliminated by coercing along the
            -- motive at the coercion to each point, from its value
            -- eliminated at the line's indices at the start.
            (NCarry line from to base, []) ->
              let motiveLine = native \step point -> motiveAt step (carriedIndices step line point) (formalCoerce line from (pointOf point) base)
                  start = eliminated normaliser (carriedIndices normaliser line (intervalValue from)) base
               in applySpine normaliser (coerceWith normaliser motiveLine from to start) extra
            (headValue, _)
              | Just (_, _, count) <- etaInfo info,
                unblocked headValue,
                [rule] <- inductiveRules ->
                  fire rule (map (\index -> field normaliser index scrutinee) [0 .. count - 1])
            _ -> stuck
          _ -> stuck
      where
        (info@InductiveInfo {..}, prefixCount, total) = either broken id (eliminatorCounts (normalGlobals normaliser) family)
        (applied, extra) = splitAt total arguments
        prefix = map snd (take prefixCount applied)
        indices = take (length inductiveIndexPlicities) (drop prefixCount applied)
        (major, eliminee) = last applied
        scrutinee = constructorForm (forceWith normaliser eliminee)
        motive = prefix !! (inductiveParameterCount + fromMaybe 0 (elemIndex family inductiveFamilies))
        -- the eliminator applied to another value, at its indices.
        eliminated step at value = reduceNeutral step (applyNeutral (NGlobal eliminator levels) (take prefixCount applied ++ at ++ [(major, value)]))
        motiveAt step at value = applySpine step motive (at ++ [(Explicit, value)])
        -- a rule computeth over the prefix and the fields, then taketh
        -- any arguments beyond the eliminated value.
        ruleAt rule values = evaluateAt normaliser levels (reverse (prefix ++ values)) rule
        fire rule values = applySpine normaliser (ruleAt rule values) extra
    -- a neutral headed by a hole waiteth for the hole, and a constructor
    -- of another family is no value of this one.
    unblocked = \case
      NMeta {} -> False
      NGlobal name _ | Just Definition {definitionBody = DataConstructor {}} <- Map.lookup name (normalGlobals normaliser) -> False
      NField _ inner -> unblocked (fst (neutralSpine inner))
      _ -> True

-- quotation introduceth a fresh neutral for each binder. the depth turneth its
-- stable level back into a de bruijn index; no eta expansion is performed.
quote :: Globals -> Int -> Value -> Term
quote = quoteWith . closed

quoteWith :: Normaliser -> Int -> Value -> Term
quoteWith normaliser = quoteShaped normaliser False (Just (\_ _ _ -> True)) (const Nothing) []

-- quotation that keepeth each folded definition as its name and spine. it
-- denoteth the same value as 'quoteWith' and is smaller; elaboration useth it to
-- build motives, so a branch goal still nameth its definitions.
quoteFoldedWith :: Normaliser -> Int -> Value -> Term
quoteFoldedWith normaliser = quoteShaped normaliser True Nothing (const Nothing) []

-- a definition's application that quotation is within.
type Unfolding = (SymbolId, [Level], [(Plicity, Value)])

-- one structural walk for normal, folded, and display quotation. normal
-- quotation also unfoldeth implicit inputs; display never useth it for conversion.
-- `Nothing` keepeth a folded definition without forcing its body; a predicate
-- decideth whether its forced value is shown.
-- `refold` may show a stuck neutral as an enclosing definition's application.
quoteShaped :: Normaliser -> Bool -> Maybe ([Unfolding] -> Int -> Value -> Bool) -> (([Unfolding], Int, Neutral) -> Maybe Unfolding) -> [Unfolding] -> Int -> Value -> Term
quoteShaped normaliser foldImplicit unfold refold = go
  where
    go context depth value = case value of
      VGlued name levels spine unfolded -> case unfold of
        Nothing -> applied context depth (name, levels, spine)
        Just shouldUnfold
          | shouldUnfold context depth opened -> go inner depth opened
          -- a definition that reduced to a stuck call of itself is shown
          -- as that call, so `nil app l` showeth `l`.
          | VNeutral neutral <- opened, Just call <- refold (inner, depth, neutral) -> applied context depth call
          | otherwise -> applied context depth (name, levels, spine)
          where
            opened = forceWith normaliser unfolded
            inner = if foldImplicit then (name, levels, spine) : context else []
      VGluedField index record unfolded
        | Just shouldUnfold <- unfold, opened <- forceWith normaliser unfolded, shouldUnfold context depth opened -> go context depth opened
        | otherwise -> Field index (go context depth record)
      -- a solved hole is quoted as its solution folded, as 'gluedAt' yieldeth
      -- it; forced, a dictionary would become its bizen's whole record.
      _ -> maybe (forced context depth value) (go context depth) (solvedGluedWith normaliser value)
    forced context depth value = case forceWith normaliser value of
      VSort level -> Sort (normaliseLevel level)
      VPi plicity domain codomain -> Pi plicity (go context depth domain) (scoped context depth codomain)
      VLambda plicity domain body -> Lambda plicity (go context depth domain) (scoped context depth body)
      VNeutral neutral -> maybe (neutralTerm context depth neutral) (applied context depth) (refold (context, depth, neutral))
      VLiteral name literal -> Literal name literal
      VInterval -> Interval
      VIntervalValue point -> intervalTerm depth point
      VPath family left right -> Path (scoped context depth family) (go context depth left) (go context depth right)
      VPathLambda body -> PathLambda (scoped context depth body)
      VGlue base cases -> Glue (go context depth base) (map (glueCase context depth) cases)
      VGlueIn base cases inner -> GlueIn (go context depth base) [(glueCase context depth glued, go context depth side) | (glued, side) <- cases] (go context depth inner)
      VGlued {} -> broken "a forced value is still folded"
      VGluedField {} -> broken "a forced value is still folded"
    applied context depth (name, levels, spine) =
      foldl' (\function (plicity, argument) -> Apply plicity function (argumentTerm context depth plicity argument)) (Global name (map normaliseLevel levels)) spine
    -- implicit arguments, such as dictionaries, are not shown, so they stay
    -- folded instead of being walked.
    argumentTerm context depth plicity argument = case plicity of
      Implicit | foldImplicit -> quoteFoldedWith normaliser depth argument
      _ -> go context depth argument
    glueCase context depth (GlueCase face ty equivalence) = GlueCase (faceTerm depth face) (go context depth ty) (go context depth equivalence)
    -- a closure's body under a fresh variable.
    scoped context depth body = go context (depth + 1) (openGlued normaliser body (VNeutral (NLocal depth)))
    neutralTerm context depth = \case
      NLocal level -> localTerm depth level
      NGlobal name levels -> Global name (map normaliseLevel levels)
      NApply plicity function argument -> Apply plicity (neutralTerm context depth function) (argumentTerm context depth plicity argument)
      NMeta identity arguments -> Meta identity (map (go context depth) arguments)
      NField index value -> Field index (neutralTerm context depth value)
      NPathApply path point left right -> PathApply (neutralTerm context depth path) (intervalTerm depth point) (go context depth left) (go context depth right)
      NCoerce family from to value -> Coerce (scoped context depth family) (intervalTerm depth from) (intervalTerm depth to) (go context depth value)
      NCarry family from to value -> Carry (scoped context depth family) (intervalTerm depth from) (intervalTerm depth to) (go context depth value)
      NCompose ty from to cases base ->
        Compose (go context depth ty) (intervalTerm depth from) (intervalTerm depth to) [(faceTerm depth face, scoped context depth side) | (face, side) <- cases] (go context depth base)
      NUnglue base cases value -> Unglue (go context depth base) (map (glueCase context depth) cases) (neutralTerm context depth value)

-- a local's level as its index.
localTerm :: Int -> Int -> Term
localTerm depth level
  | level < 0 || level >= depth = broken "neutral local outside quotation scope"
  | otherwise = Local (depth - level - 1)

-- a point as a term.
intervalTerm :: Int -> I.Point -> Term
intervalTerm depth = \case
  I.Zero -> IntervalZero
  I.One -> IntervalOne
  I.Variable level -> localTerm depth level

-- a face as its solved equations, so equal faces quote to equal terms.
faceTerm :: Int -> I.Face -> [(Term, Term)]
faceTerm depth face = [(intervalTerm depth left, intervalTerm depth right) | (left, right) <- I.equations face]

-- a solved hole applied to its spine, as its solution evaluated and applied
-- glued, so the definitions the solution nameth stay folded.
solvedGluedWith :: Normaliser -> Value -> Maybe Value
solvedGluedWith normaliser = \case
  VNeutral neutral
    | (NMeta identity arguments, rest) <- neutralSpine neutral ->
        resolveMeta normaliser identity <&> \solution ->
          applyGluedSpine normaliser (evaluateGlued normaliser [] solution) ([(Explicit, argument) | argument <- arguments] ++ rest)
  _ -> Nothing

-- quotation for a declared type. a definition whose value is a type former
-- unfoldeth, so a telescope, a class, and a family shew their heads; every
-- other definition stayeth by name, as it was written. a stored type is
-- therefore as large as its source, not as its normal form.
quoteSignatureWith :: Normaliser -> Int -> Value -> Term
quoteSignatureWith normaliser = quoteShaped normaliser False (Just former) (const Nothing) []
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
normaliseSignature :: Globals -> Term -> Term
normaliseSignature globals = quoteSignatureWith (closed globals) 0 . evaluateGlued (closed globals) []

normalise :: Globals -> Int -> Term -> Term
normalise globals depth = quote globals depth . evaluate globals (openEnvironment depth)

-- each open local as itself; the innermost index denoteth the newest level.
openEnvironment :: Int -> [Value]
openEnvironment depth = map (VNeutral . NLocal) (reverse [0 .. depth - 1])
