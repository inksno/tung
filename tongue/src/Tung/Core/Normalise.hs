-- | normalisation by evaluation for the checked dependent core. evaluation
-- assumeth well-typed terms and acyclic globals; it is not a termination checker.
module Tung.Core.Normalise
  ( Value (..),
    Closure (..),
    Line (..),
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
    openNormaliser,
    evaluateWith,
    openEnvironment,
    closed,
    evaluateGlued,
    instantiateWith,
    applyValueWith,
    quoteWith,
    quoteFoldedWith,
    quoteSignatureWith,
    normaliseSignature,
    solvedGluedWith,
    unfoldOnceWith,
    foldedEqualWith,
    foldedAlikeWith,
    quoteDisplayWith,
    forceWith,
    etaFamily,
    etaFields,
    pathApplyWith,
    intervalValue,
    pointOf,
  )
where

import Control.Monad (foldM, forM, zipWithM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, modify', runStateT)
import Data.Functor ((<&>))
import Data.List (elemIndex, find, nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing)
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (constructedLiteral, literalConstructor, literalType, literalValue, valueLiteral)
import Tung.Core.Syntax
import Tung.Core.Universe (normaliseLevel)
import Tung.Identity (SymbolId (..), shared)
import Tung.Primitive (HostBinding (..), HostSignature (..), HostType (..), HostValue (..), coerceEquivalenceId, consConstructorId, emptyConstructorId, findForeignBinding, hostConstructor, integerNegativeId, integerPositiveId, listName, naturalSuccessorId, pureOperation)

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
  | -- a field of a folded value, with its projection computed only when
    -- forced: `(s lemma_reciprocate_of z).value` forced is a field of the
    -- eliminator its definition is stuck in, and quoting that quoteth every
    -- method.
    VGluedField Int Value (Either String Value)
  | -- the type of an interval variable, which no universe containeth.
    VInterval
  | -- an interval value that is no variable; a variable is a neutral local,
    -- as 'intervalValue' keepeth it.
    VIntervalValue I.Point
  | VPath Closure Value Value
  | VPathLambda Closure
  | -- a glue type whose cases' faces are neither true nor impossible: its
    -- base, then each case's face, type, and equivalence to the base.
    VGlue Value [(I.Face, Value, Value)]
  | -- a value of a glue type: the type's base and cases, each with its
    -- value on its face, then the base value.
    VGlueIn Value [(I.Face, Value, Value, Value)] Value
  deriving stock (Show)

-- a closure is a body over an environment, or a line that coercion's and
-- composition's rules build, taking the caller's normaliser and input.
data Closure = Closure [Value] Term | Native Line
  deriving stock (Show)

newtype Line = Line (Normaliser -> Value -> Either String Value)

instance Show Line where
  show _ = "<line>"

-- neutral locals use levels, so extending a context requireth no shifting.
-- neutral applications inherit their plicity check from the core checker.
data Neutral
  = NLocal Int
  | NGlobal SymbolId [Level]
  | NApply Plicity Neutral Value
  | NMeta Int [Value]
  | NProject Neutral String
  | NField Int Neutral
  | -- a stuck path at an interval value that is neither endpoint, with its
    -- type's endpoints.
    NPathApply Neutral I.Point Value Value
  | -- a coercion whose line is stuck, as a line of neutral types.
    NCoerce Closure I.Point I.Point Value
  | -- a formal coercion along a line of an indexed family whose parameters
    -- stay put, which only an eliminator taketh apart.
    NCarry Closure I.Point I.Point Value
  | -- a composition whose type is stuck, with the cases whose faces are
    -- neither zero nor one.
    NCompose Value I.Point I.Point [(I.Face, Closure)] Value
  | -- a stuck value of a glue type taken to its base, with the type's base
    -- and cases.
    NUnglue Value [(I.Face, Value, Value)] Neutral
  deriving stock (Show)

-- closures contain syntax and values, never a snapshot of the solution store.
-- elaboration supplieth the current resolver at every evaluation or quotation.
type MetaResolver = Int -> Either String (Maybe Term)

rejectMeta :: MetaResolver
rejectMeta _ = Left "unresolved term inference hole in core"

-- the hole solutions, definitions, and next negative probe level that
-- evaluation and quotation read.
data Normaliser = Normaliser
  { resolveMeta :: MetaResolver,
    normalGlobals :: Globals,
    probeLevel :: Int
  }

openNormaliser :: MetaResolver -> Globals -> Normaliser
openNormaliser resolve globals = Normaliser resolve globals (-1)

-- checked core hath no holes.
closed :: Globals -> Normaliser
closed = openNormaliser rejectMeta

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
  Field index value ->
    evaluateGlued normaliser environment value >>= \case
      record@VGlued {} -> Right (VGluedField index record (field normaliser index record))
      record@VGluedField {} -> Right (VGluedField index record (field normaliser index record))
      record -> field normaliser index record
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
    caseValues <- catMaybes <$> traverse (\(face, ty, equivalence, side) -> faceOf face >>= traverse \solved -> (solved,,,) <$> value ty <*> value equivalence <*> value side) cases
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
    glueCases cases = catMaybes <$> traverse (\(face, ty, equivalence) -> faceOf face >>= traverse \solved -> (solved,,) <$> value ty <*> value equivalence) cases
    -- global bodies are closed; the caller's local environment is irrelevant.
    transparent name levels term =
      let normalLevels = map normaliseLevel levels
       in Right (VGlued name normalLevels [] (evaluateWith normaliser [] (instantiateCheckedLevels normalLevels term)))

-- an interval variable is a neutral local, so holes, patterns, and η treat
-- interval variables as any other local.
intervalValue :: I.Point -> Value
intervalValue = \case
  I.Variable level -> VNeutral (NLocal level)
  point -> VIntervalValue point

-- a value of interval type as a point.
intervalOf :: Value -> Maybe I.Point
intervalOf = \case
  VIntervalValue point -> Just point
  VNeutral (NLocal level) -> Just (I.Variable level)
  _ -> Nothing

pointOf :: Value -> Either String I.Point
pointOf = maybe (Left "an interval value is required") Right . intervalOf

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
  _ -> Right Nothing

-- a closure applied to its input, keeping definitions folded.
openGlued :: Normaliser -> Closure -> Value -> Either String Value
openGlued normaliser (Closure environment body) argument = evaluateGlued normaliser (argument : environment) body
openGlued normaliser (Native (Line body)) argument = body normaliser argument

native :: (Normaliser -> Value -> Either String Value) -> Closure
native = Native . Line

-- a line evaluated at a fresh negative level distinct from every context
-- variable and outer probe, used only to inspect its head type former.
probeLine :: Normaliser -> Closure -> Either String Value
probeLine normaliser@Normaliser {probeLevel} family =
  instantiateWith normaliser {probeLevel = probeLevel - 1} family (VNeutral (NLocal probeLevel))

-- coercion along a line of types from one point to another, after cartesian
-- cubical type theory. from a point to itself it is the value. otherwise the
-- line's type former at a fresh variable chooseth the rule: a universe, the
-- interval, and a family or host type without parameters are constant lines,
-- so a product over the interval carrieth its input unchanged; a product
-- coerceth its result at each input carried back along its domain; a record
-- coerceth each field; a path type composeth at each point along its line,
-- its ends as the cases; a family without indices taketh a constructor to
-- that constructor at the parameters' end, each field coerced along its
-- type, and a path constructor at a point to a composition back through its
-- ends; an indexed family then carrieth the constructor, and each end before
-- the composition, formally along its indices, and one without parameters
-- carrieth every value formally at once. any
-- other line is stuck, as a type variable's is, and so is a family's value
-- that is no constructor or formal form.
coerceWith :: Normaliser -> Closure -> I.Point -> I.Point -> Value -> Either String Value
coerceWith normaliser family from to value
  | from == to = Right value
  | otherwise =
      probeLine normaliser family >>= \probed ->
        -- along a line of an indexed family without parameters every value
        -- is carried formally, so that a constructor, a path constructor at
        -- its points, and their ends agree; an eliminator taketh the
        -- carriage apart. a family with parameters pusheth whether or not
        -- they move, since that is stable under substitution.
        if unparameterised probed then Right (formalCoerce family from to value) else pushed probed
  where
    unparameterised probed = case familyApplied normaliser probed of
      Just (_, _, [], _ : _) -> True
      _ -> False
    pushed = \case
      VSort _ -> Right value
      VInterval -> Right value
      VPi plicity _ _ -> do
        end <- domainAt normaliser (intervalValue to)
        pure . VLambda plicity end $ native \current input -> do
          -- the input carried back from the end to each point.
          let carried step point = pointOf point >>= \target -> coerceWith step (native domainAt) to target input
              result step point = do
                resultLine <- codomain step point
                carried step point >>= instantiateWith step resultLine
          start <- carried current (intervalValue from)
          applyValueWith current plicity value start >>= coerceWith current (native result) from to
      VRecordType fields ->
        VRecord
          <$> sequence
            [ (name,) <$> (project normaliser name value >>= coerceWith normaliser (native (`fieldAt` name)) from to)
            | (name, _) <- fields
            ]
      VPath {} ->
        pure . VPathLambda $ native \current point -> do
          target <- pointOf point
          let pathAt step position =
                instantiateWith step family position >>= \case
                  VPath line left right -> Right (line, left, right)
                  _ -> Left "a coerced path changed its type former"
              typeAt step position = pathAt step position >>= \(line, _, _) -> instantiateWith step line point
              endAt choose = native \step position -> (\(_, left, right) -> choose left right) <$> pathAt step position
          (_, left, right) <- pathAt current (intervalValue from)
          start <- pathApplyWith current value target left right
          composeAlong current (native typeAt) from to (endCases target (endAt const) (endAt (const id))) start
      VNeutral neutral
        | (NGlobal name _, []) <- neutralSpine neutral,
          Just definition <- Map.lookup name (normalGlobals normaliser),
          closedType definition ->
            Right value
      VGlue {} -> coerceGlue normaliser family from to value
      probed
        | Just (name, levels, _, indexed) <- familyApplied normaliser probed -> do
            let lineAt step point = instantiateWith step family point >>= maybe (Left "a coerced family changed its type former") Right . familyApplied step
                parametersAt step point = (\(_, _, parameters, _) -> parameters) <$> lineAt step point
                indicesAt step point = (\(_, _, _, indices) -> indices) <$> lineAt step point
                joined step = composeIndices step levels name parametersAt from
                -- a constructor's fields, each coerced along its type at the
                -- moving parameters, to a point.
                movedFields types fields = moveFields (\step _ line target -> coerceWith step line from target) typeAt types (map snd fields)
                typeAt step point before ty = parametersAt step point >>= \at -> fieldType step levels at before ty
            parameters <- parametersAt normaliser (intervalValue to)
            constructed normaliser name value >>= \case
              Just (constructor, types, fields) -> do
                let movedAt = movedFields types fields
                    -- the constructor's own indices at a point, of its
                    -- fields moved there.
                    own step point = do
                      at <- parametersAt step point
                      movedAt step point >>= constructorIndices step constructor levels at
                    -- from the constructor's indices at the end, where `j`
                    -- is zero, to the line's, where it is one: both lines
                    -- start at the line's indices at the start.
                    across step j = do
                      point <- pointOf j
                      let sides = [(face, side) | (end, side) <- [(I.Zero, own), (I.One, indicesAt)], Just face <- [I.solve [(point, end)]]]
                      indicesAt step (intervalValue from) >>= joined step (intervalValue to) sides
                built <- movedAt normaliser (intervalValue to) >>= rebuild normaliser constructor levels parameters fields
                -- a constructor of an indexed family is carried along
                -- the indices that its moved fields leave unmatched.
                pure if null indexed then built else formalCoerce (familyLine name levels parameters across) I.Zero I.One built
              Nothing ->
                forceWith normaliser value >>= \case
                  -- a formal composition is carried by carrying its base
                  -- and its sides, then composing at the end.
                  VNeutral (NCompose _ start end cases base) -> do
                    ty <- instantiateWith normaliser family (intervalValue to)
                    let carried step = coerceWith step family from to
                        sides = [(face, native \step point -> instantiateWith step side point >>= carried step) | (face, side) <- cases]
                    carried normaliser base >>= composeWith normaliser ty start end sides
                  -- a formal coercion along indices `x ↦ K x` is carried
                  -- through the square that composeth from `K x` along
                  -- the parameters, its side the line's indices where `x`
                  -- is the coercion's end: its value is carried along the
                  -- square's start, then formally along its end.
                  VNeutral (NCarry inner start end carried) -> do
                    let square step x point = do
                          ends <- pointOf x
                          base <- instantiateWith step inner x >>= maybe (Left "a carried line changed its type former") (\(_, _, _, indices) -> Right indices) . familyApplied step
                          joined step point [(face, indicesAt) | Just face <- [I.solve [(ends, end)]]] base
                        startLine = native \step point -> parametersAt step point >>= \at -> familyType name levels at <$> square step (intervalValue start) point
                    moved <- coerceWith normaliser startLine from to carried
                    pure (formalCoerce (familyLine name levels parameters \step x -> square step x (intervalValue to)) start end moved)
                  -- a path constructor at its points, after cavallo and
                  -- harper, is the constructor of its fields moved to the
                  -- end, at those points, composed back to the start with
                  -- a side wherever a point is an end: the constructor of
                  -- the fields moved to a point, at the points with that
                  -- one at its end, coerced from there to the end. so
                  -- where a point is an end the result is that boundary
                  -- coerced.
                  --
                  -- in an indexed family the boundary at `y` lieth at the
                  -- constructor's own indices `own y`, not the line's, so
                  -- the composition is formal in its indices too, as their
                  -- `fcom` is. the square `r y x` composeth from `own y`
                  -- at `x = y` toward `x`, with the line's indices as its
                  -- side where `y` is the start: so `r y y` is `own y` and
                  -- `r start x` the line's. a side coerceth its boundary
                  -- along `x ↦ r y x` to the end and carrieth it from `y`
                  -- to the start along `y ↦ r y end`, and the base is
                  -- carried so too. at the start that carriage is from a
                  -- point to itself, so where a point is an end the result
                  -- is the boundary coerced along the line itself, as a
                  -- constructor's coercion computeth.
                  VNeutral neutral@NPathApply {}
                    | (core, layers@(_ : _)) <- pathLayers neutral ->
                        constructed normaliser name (VNeutral core) >>= \case
                          Just (constructor, types, fields) -> do
                            let points = [point | (point, _, _) <- layers]
                                movedAt = movedFields types fields
                                -- the constructor at a point, its fields
                                -- moved there, with its type.
                                builtAt step point = do
                                  at' <- parametersAt step point
                                  moved <- movedAt step point
                                  (,) <$> rebuild step constructor levels at' fields moved <*> constructorResult step constructor levels at' moved
                                -- its result is a path type; its indices
                                -- are those of the family its paths lie in.
                                own step point = do
                                  (_, ty) <- builtAt step point
                                  inner <- foldM (\layer point' -> forceWith step layer >>= \case VPath line _ _ -> instantiateWith step line (intervalValue point'); _ -> Left "a path constructor applied beyond its paths") ty points
                                  forceWith step inner >>= maybe (Left "a path constructor's paths lie outside its family") (\(_, _, _, indices) -> Right indices) . familyApplied step
                                square step y x = do
                                  start <- pointOf y
                                  base <- own step y
                                  composeIndices step levels name parametersAt start x (endCases' start indicesAt) base
                                endCases' start side = [(face, side) | Just face <- [I.solve [(start, from)]]]
                                -- the line a boundary at `y` is coerced along, and
                                -- the line `y ↦ r y end` it is carried along.
                                lineFrom y = native \step x -> parametersAt step x >>= \at -> familyType name levels at <$> square step y x
                                carriage = familyLine name levels parameters \step y -> square step y (intervalValue to)
                                carried y moved
                                  | null indexed = Right moved
                                  | otherwise = (\start -> formalCoerce carriage start from moved) <$> pointOf y
                                boundaryAt position end = native \step point -> do
                                  target <- pointOf point
                                  (_, ty) <- builtAt step point
                                  layer <- foldM (\inner point' -> forceWith step inner >>= \case VPath line _ _ -> instantiateWith step line (intervalValue point'); _ -> Left "a path constructor applied beyond its paths") ty (take position points)
                                  forceWith step layer >>= \case
                                    VPath line left right -> do
                                      endType <- instantiateWith step line (intervalValue end)
                                      (value, _) <- applyPoints step (if end == I.Zero then left else right) endType (drop (position + 1) points)
                                      coerceWith step (if null indexed then family else lineFrom point) target to value >>= carried point
                                    _ -> Left "a path constructor applied beyond its paths"
                                sides = [(face, boundaryAt position end) | (position, point) <- zip [0 ..] points, end <- [I.Zero, I.One], Just face <- [I.solve [(point, end)]]]
                            (built, ty) <- builtAt normaliser (intervalValue to)
                            (start, _) <- applyPoints normaliser built ty points
                            base <- carried (intervalValue to) start
                            target <- instantiateWith normaliser family (intervalValue to)
                            composeWith normaliser target to from sides base
                          Nothing -> stuck
                  _ -> stuck
      _ -> stuck
    stuck = Right (VNeutral (NCoerce family from to value))
    product step point =
      instantiateWith step family point >>= \case
        VPi plicity domain result -> Right (plicity, domain, result)
        _ -> Left "a coerced product changed its type former"
    domainAt step point = (\(_, domain, _) -> domain) <$> product step point
    codomain step point = (\(_, _, result) -> result) <$> product step point
    fieldAt step name point =
      instantiateWith step family point >>= \case
        VRecordType fields | Just ty <- lookup name fields -> Right ty
        _ -> Left "a coerced record changed its fields"
    -- a family without parameters or indices, or a host value type.
    closedType Definition {definitionType = Sort _, definitionBody} = case definitionBody of
      TypeConstructor InductiveInfo {inductiveParameterCount = 0, inductiveIndexPlicities = []} -> True
      Host {} -> True
      _ -> False
    closedType _ = False

-- the cases where a point is zero and where it is one, each that can hold.
endCases :: I.Point -> Closure -> Closure -> [(I.Face, Closure)]
endCases point zeroSide oneSide = [(face, side) | (end, side) <- [(I.Zero, zeroSide), (I.One, oneSide)], Just face <- [I.solve [(point, end)]]]

-- homogeneous composition from one point to another, after cartesian cubical
-- type theory. from a point to itself it is the base, and where a case's
-- face holdeth it is that side at the second point. otherwise the type's
-- former chooseth the rule: a product composeth its result at each input; a
-- path type composeth at each point, its ends as two more cases; a record
-- composeth each field; a universe giveth a glue type. any other type is
-- stuck, as a family is until its constructors push.
composeWith :: Normaliser -> Value -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Either String Value
composeWith normaliser ty from to written base
  | from == to = Right base
  | (_, side) : _ <- filter (I.isTrue . fst) written = instantiateWith normaliser side (intervalValue to)
  | otherwise =
      forceWith normaliser ty >>= \case
        VPi plicity domain codomain ->
          pure . VLambda plicity domain $ native \current input -> do
            result <- instantiateWith current codomain input
            applied <- applyValueWith current plicity base input
            composeWith current result from to (sides (\step value -> applyValueWith step plicity value input)) applied
        VPath family left right ->
          pure . VPathLambda $ native \current point -> do
            target <- pointOf point
            result <- instantiateWith current family point
            applied <- pathApplyWith current base target left right
            let ends = endCases target (constant left) (constant right)
            composeWith current result from to (sides (\step value -> pathApplyWith step value target left right) ++ ends) applied
        VRecordType fields ->
          VRecord
            <$> sequence
              [ (name,) <$> (project normaliser name base >>= composeWith normaliser field from to (sides (`project` name)))
              | (name, field) <- fields
              ]
        VGlue glueBase glueCases -> composeGlue normaliser glueBase glueCases from to cases base
        VSort level -> composeUniverse normaliser level from to cases base
        -- a family with η composeth each field, the base's and the sides'
        -- fields projected, along its type at the earlier fields composed so
        -- far. any other family without indices keepeth the composition as
        -- a formal composition, a value of the family that eliminators
        -- compute on, after cavallo and harper: a rule that took it apart by
        -- its constructors would not be stable, since a face that later
        -- holdeth must give its side itself.
        forced
          | Just (name, levels, parameters) <- unindexed normaliser forced,
            Just (constructor, _, _) <- etaFamily (normalGlobals normaliser) name,
            Just (_, fieldInfo) <- constructorInfo (normalGlobals normaliser) constructor -> do
              let types = [ty | (_, ty, _) <- fieldInfo]
                  sidesAt index = [(face, native \step point -> instantiateWith step side point >>= field step index) | (face, side) <- cases]
                  typeAt step _ before ty = fieldType step levels parameters before ty
                  move step index line target value
                    | dependent index (types !! index) = composeAlong step line from target (sidesAt index) value
                    | otherwise = instantiateWith step line (intervalValue target) >>= \ty -> composeWith step ty from target (sidesAt index) value
              fields <- traverse (\index -> field normaliser index base) [0 .. length fieldInfo - 1]
              moveFields move typeAt types fields normaliser (intervalValue to)
                >>= rebuild normaliser constructor levels parameters [(plicity, value) | ((plicity, _, _), value) <- zip fieldInfo fields]
        forced -> stuck forced
  where
    -- a side is typed only on its face, so the rules read it there.
    cases = [(face, native \step point -> substituteClosure step (I.substitution face) side >>= \restricted -> instantiateWith step restricted point) | (face, side) <- written]
    -- a repeated face is redundant, as its sides agree there.
    stuck forced = Right (VNeutral (NCompose forced from to (nubBy (\(face, _) (other, _) -> face == other) written) base))
    -- each side with an eliminator applied at every point.
    sides eliminate = [(face, native \current point -> instantiateWith current side point >>= eliminate current) | (face, side) <- cases]
    constant value = native \_ _ -> Right value

-- a family without indices applied to its parameters, as its name, levels,
-- and parameters.
unindexed :: Normaliser -> Value -> Maybe (SymbolId, [Level], [(Plicity, Value)])
unindexed normaliser value = case familyApplied normaliser value of
  Just (name, levels, parameters, []) -> Just (name, levels, parameters)
  _ -> Nothing

-- a type that is a family applied in full, as its name, universe levels,
-- parameters, and indices.
familyApplied :: Normaliser -> Value -> Maybe (SymbolId, [Level], [(Plicity, Value)], [(Plicity, Value)])
familyApplied normaliser = \case
  VNeutral neutral
    | (NGlobal name levels, arguments) <- neutralSpine neutral,
      Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveIndexPlicities}} <- Map.lookup name (normalGlobals normaliser),
      length arguments == inductiveParameterCount + length inductiveIndexPlicities ->
        let (parameters, indices) = splitAt inductiveParameterCount arguments in Just (name, levels, parameters, indices)
  _ -> Nothing

familyType :: SymbolId -> [Level] -> [(Plicity, Value)] -> [(Plicity, Value)] -> Value
familyType name levels parameters indices = VNeutral (applyNeutral (NGlobal name levels) (parameters ++ indices))

-- a line of a family at fixed parameters, its indices given at each point.
familyLine :: SymbolId -> [Level] -> [(Plicity, Value)] -> (Normaliser -> Value -> Either String [(Plicity, Value)]) -> Closure
familyLine name levels parameters indicesAt = native \step point -> familyType name levels parameters <$> indicesAt step point

-- a formal coercion, which from a point to itself is its value.
formalCoerce :: Closure -> I.Point -> I.Point -> Value -> Value
formalCoerce line from to value
  | from == to = value
  | otherwise = VNeutral (NCarry line from to value)

-- a family's index types, each scoped over the parameters and the earlier
-- indices.
indexTypes :: Normaliser -> SymbolId -> Either String [Term]
indexTypes normaliser name = case Map.lookup name (normalGlobals normaliser) of
  Just Definition {definitionType, definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount}} ->
    Right (map snd (drop inductiveParameterCount (fst (termTelescope definitionType))))
  _ -> Left "missing indexed family"

-- the indices of a constructor's type at its parameters and fields.
constructorIndices :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [Value] -> Either String [(Plicity, Value)]
constructorIndices normaliser constructor levels parameters fields = case Map.lookup constructor (normalGlobals normaliser) of
  Just Definition {definitionType}
    | Just (count, _) <- constructorInfo (normalGlobals normaliser) constructor ->
        traverse (traverse (fieldType normaliser levels parameters fields)) (drop count (snd (termSpine (snd (termTelescope definitionType)))))
  _ -> Left "missing constructor"

-- a constructor's type at its parameters and fields: for a path
-- constructor a path type, whose ends and whose line's paths' ends are its
-- boundary.
constructorResult :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [Value] -> Either String Value
constructorResult normaliser constructor levels parameters fields = case Map.lookup constructor (normalGlobals normaliser) of
  Just Definition {definitionType} -> fieldType normaliser levels parameters fields (snd (termTelescope definitionType))
  Nothing -> Left "missing constructor"

-- a value of a path type applied at each point in turn, each application
-- reading its ends from the type, with the type that remaineth.
applyPoints :: Normaliser -> Value -> Value -> [I.Point] -> Either String (Value, Value)
applyPoints _ value ty [] = Right (value, ty)
applyPoints normaliser value ty (point : rest) =
  forceWith normaliser ty >>= \case
    VPath line left right -> do
      applied <- pathApplyWith normaliser value point left right
      next <- instantiateWith normaliser line (intervalValue point)
      applyPoints normaliser applied next rest
    _ -> Left "a path constructor applied beyond its paths"

-- a neutral's path applications from the innermost, and what they apply.
pathLayers :: Neutral -> (Neutral, [(I.Point, Value, Value)])
pathLayers = go []
  where
    go layers (NPathApply inner point left right) = go ((point, left, right) : layers) inner
    go layers neutral = (neutral, layers)

-- a family's indices composed from one point to another in its index
-- telescope, along its parameters at each point, as a record's fields are,
-- with each side giving every index at a point where its face holdeth.
composeIndices ::
  Normaliser ->
  [Level] ->
  SymbolId ->
  (Normaliser -> Value -> Either String [(Plicity, Value)]) ->
  I.Point ->
  Value ->
  [(I.Face, Normaliser -> Value -> Either String [(Plicity, Value)])] ->
  [(Plicity, Value)] ->
  Either String [(Plicity, Value)]
composeIndices normaliser levels name parametersAt from target sides base = do
  types <- indexTypes normaliser name
  let typeAt step point before ty = parametersAt step point >>= \at -> fieldType step levels at before ty
      move step index line to = composeAlong step line from to [(face, native \inner point -> snd . (!! index) <$> side inner point) | (face, side) <- sides]
  zip (map fst base) <$> moveFields move typeAt types (map snd base) normaliser target

-- a value of a family as its constructor, the types of the constructor's
-- fields, and its fields, when it is a constructor of the family applied in
-- full.
constructed :: Normaliser -> SymbolId -> Value -> Either String (Maybe (SymbolId, [Term], [(Plicity, Value)]))
constructed normaliser family value =
  forceWith normaliser value >>= \forced -> Right case constructorForm forced of
    VNeutral neutral
      | (NGlobal constructor _, arguments) <- neutralSpine neutral,
        Just Definition {definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
        owner == family,
        Just (count, fields) <- constructorInfo (normalGlobals normaliser) constructor,
        length arguments == count + length fields ->
          Just (constructor, [ty | (_, ty, _) <- fields], drop count arguments)
    _ -> Nothing

-- a constructor's field type, scoped over the family's parameters and the
-- earlier fields, at given ones.
fieldType :: Normaliser -> [Level] -> [(Plicity, Value)] -> [Value] -> Term -> Either String Value
fieldType normaliser levels parameters earlier ty = instantiateLevels levels ty >>= evaluateWith normaliser (reverse (map snd parameters ++ earlier))

-- whether a field's type nameth an earlier field.
dependent :: Int -> Term -> Bool
dependent index ty = any (< index) (freeIndices ty)

-- a constructor's first fields moved from one point to another, each by
-- `move` along the line of its type, which `typeAt` giveth at a point from
-- the earlier fields moved there. a field whose type nameth no earlier field
-- taketh its type from the unmoved ones.
moveFields ::
  (Normaliser -> Int -> Closure -> I.Point -> Value -> Either String Value) ->
  (Normaliser -> Value -> [Value] -> Term -> Either String Value) ->
  [Term] ->
  [Value] ->
  Normaliser ->
  Value ->
  Either String [Value]
moveFields move typeAt types fields = go (length fields)
  where
    go count step point = do
      target <- pointOf point
      let next earlier (index, ty, field) = do
            let line = native \inner other -> do
                  before <- if dependent index ty then go index inner other else Right (take index fields)
                  typeAt inner other before ty
            (earlier ++) . pure <$> move step index line target field
      foldM next [] (take count (zip3 [0 ..] types fields))

-- a constructor applied to its family's parameters and new fields; a
-- number constructor of a literal is a literal.
rebuild :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [(Plicity, Value)] -> [Value] -> Either String Value
rebuild normaliser constructor levels parameters fields values =
  reduceNeutral normaliser (applyNeutral (NGlobal constructor levels) ([(Implicit, parameter) | (_, parameter) <- parameters] ++ zip (map fst fields) values))

-- a glue type, which is its case's type where that case's face holdeth.
glueType :: Value -> [(I.Face, Value, Value)] -> Value
glueType base cases = case [ty | (face, ty, _) <- cases, I.isTrue face] of
  ty : _ -> ty
  [] -> VGlue base cases

-- a value of a glue type, which is its case's value where that case's face
-- holdeth.
glueValue :: Value -> [(I.Face, Value, Value, Value)] -> Value -> Value
glueValue base cases inner = case [side | (face, _, _, side) <- cases, I.isTrue face] of
  side : _ -> side
  [] -> VGlueIn base cases inner

-- a value of a glue type taken to the base: by a case's equivalence where
-- that case's face holdeth, to the base value of a glued value, and stuck
-- on a neutral.
unglueWith :: Normaliser -> Value -> [(I.Face, Value, Value)] -> Value -> Either String Value
unglueWith normaliser base cases value = case [equivalence | (face, _, equivalence) <- cases, I.isTrue face] of
  equivalence : _ -> field normaliser 0 equivalence >>= \function -> applyValueWith normaliser Explicit function value
  [] ->
    forceWith normaliser value >>= \case
      VGlueIn _ _ inner -> Right inner
      VNeutral neutral -> Right (VNeutral (NUnglue base cases neutral))
      _ -> Left "unglue of a value that is not glued"

-- a value with interval variables replaced by points, computed again where a
-- replaced variable unblocketh it. this restricteth a value to a face. a
-- closure's own input is never replaced, so a closure replaceth in its
-- environment and a native line in its result.
substituteValue :: Normaliser -> I.Substitution -> Value -> Either String Value
substituteValue normaliser replaced
  | Map.null replaced = Right
  | otherwise = go
  where
    go = \case
      VPi plicity domain codomain -> VPi plicity <$> go domain <*> closure codomain
      VLambda plicity domain body -> VLambda plicity <$> go domain <*> closure body
      VNeutral value -> neutral value
      VRecordType fields -> VRecordType <$> traverse (traverse go) fields
      VRecord fields -> VRecord <$> traverse (traverse go) fields
      VGlued name levels spine unfolded -> (\arguments -> VGlued name levels arguments (unfolded >>= go)) <$> traverse (traverse go) spine
      VGluedField index record unfolded -> (\inner -> VGluedField index inner (unfolded >>= go)) <$> go record
      VPath family left right -> VPath <$> closure family <*> go left <*> go right
      VPathLambda body -> VPathLambda <$> closure body
      VGlue base cases -> glueType <$> go base <*> glueCases cases
      VGlueIn base cases inner -> do
        caseValues <- sequence [(,,,) solved <$> go ty <*> go equivalence <*> go side | (face, ty, equivalence, side) <- cases, Just solved <- [I.substitute replaced face]]
        glueValue <$> go base <*> pure caseValues <*> go inner
      value -> Right value
    glueCases cases = sequence [(,,) solved <$> go ty <*> go equivalence | (face, ty, equivalence) <- cases, Just solved <- [I.substitute replaced face]]
    closure = substituteClosure normaliser replaced
    point = I.point replaced
    neutral = \case
      NLocal level -> Right (maybe (VNeutral (NLocal level)) intervalValue (Map.lookup level replaced))
      NGlobal name levels -> Right (VNeutral (NGlobal name levels))
      NApply plicity function argument -> do
        functionValue <- neutral function
        go argument >>= applyValueWith normaliser plicity functionValue
      NMeta identity arguments -> VNeutral . NMeta identity <$> traverse go arguments
      NProject record name -> neutral record >>= project normaliser name
      NField index value -> neutral value >>= field normaliser index
      NPathApply path at left right -> do
        pathValue <- neutral path
        (\leftValue rightValue -> pathApplyWith normaliser pathValue (point at) leftValue rightValue) <$> go left <*> go right >>= id
      NCoerce family from to value -> do
        line <- closure family
        go value >>= coerceWith normaliser line (point from) (point to)
      NCarry family from to value -> formalCoerce <$> closure family <*> pure (point from) <*> pure (point to) <*> go value
      NCompose ty from to cases base -> do
        tyValue <- go ty
        caseValues <- sequence [(solved,) <$> closure side | (face, side) <- cases, Just solved <- [I.substitute replaced face]]
        go base >>= composeWith normaliser tyValue (point from) (point to) caseValues
      NUnglue base cases value -> do
        baseValue <- go base
        caseValues <- glueCases cases
        neutral value >>= unglueWith normaliser baseValue caseValues

-- composition in a universe, after ABCFHL: the glue type of the base along
-- each side at the second point, by coercion back along that side, and along
-- the base itself by the identity where the two points are equal. so where
-- a face holdeth it is that side at the second point, and from a point to
-- itself it is the base.
composeUniverse :: Normaliser -> Level -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Either String Value
composeUniverse normaliser level from to cases base = do
  same <- sequence [(face,base,) <$> coerced (constantLine base) | Just face <- [I.solve [(from, to)]]]
  sides <- forM cases \(face, side) -> (face,,) <$> instantiateWith normaliser side (intervalValue to) <*> coerced side
  Right (glueType base (same ++ sides))
  where
    coerced line = coerceEquivalence normaliser level (VLambda Explicit VInterval line) to from

-- `coerce_≃` applied in full, folded until its fields are read.
coerceEquivalence :: Normaliser -> Level -> Value -> I.Point -> I.Point -> Either String Value
coerceEquivalence normaliser level family from to = do
  function <- evaluateGlued normaliser [] (Global coerceEquivalenceId [level])
  applyGluedSpine normaliser function [(Explicit, family), (Explicit, intervalValue from), (Explicit, intervalValue to)]

-- a closure restricted as 'substituteValue' restricteth a value. a term
-- closure is restricted in its environment before it runneth. a native line
-- is restricted in its result, and runneth with fresh variables below every
-- replaced one: a replaced variable may be a probe that the running rule
-- would otherwise take as its own fresh variable.
substituteClosure :: Normaliser -> I.Substitution -> Closure -> Either String Closure
substituteClosure normaliser replaced
  | Map.null replaced = Right
  | otherwise = \case
      Closure environment body -> (`Closure` body) <$> traverse (substituteValue normaliser replaced) environment
      Native (Line body) -> Right (native \step input -> body (below step) input >>= substituteValue step replaced)
  where
    below step = step {probeLevel = min (probeLevel step) (fst (Map.findMin replaced) - 1)}

-- a line that is the same value at every point.
constantLine :: Value -> Closure
constantLine value = native \_ _ -> Right value

-- coercion along a line of glue types, after ABCFHL. the line is read at a
-- fresh variable, and each point's base and cases by substituting it. the
-- value taken to the base is first composed along the base's line, with
-- each case whose face holdeth along the whole line as a side: the value
-- coerced along that case's type and taken to the base. then, under each
-- case's face at the end, a fibre of its equivalence over that is extended
-- from where the case's face holdeth along the line or the two points are
-- equal, where the coerced value is already a fibre. the base value is
-- composed along each fibre's path to the image of its point, and glued
-- with those points.
coerceGlue :: Normaliser -> Closure -> I.Point -> I.Point -> Value -> Either String Value
coerceGlue outer family from to value =
  instantiateWith normaliser family (VNeutral (NLocal probe)) >>= \case
    VGlue baseLine caseLines -> do
      let at step target = substituteValue step (Map.singleton probe target)
          line lineValue = native \step point -> pointOf point >>= \target -> at step target lineValue
          casesAt target = sequence [(,,) solved <$> at normaliser target ty <*> at normaliser target equivalence | (face, ty, equivalence) <- caseLines, Just solved <- [I.substitute (Map.singleton probe target) face]]
          constant = [entry | entry@(face, _, _) <- caseLines, not (I.mentions probe face)]
          -- the value restricted to a constant case's face, coerced along its type.
          carried step (face, ty, _) target = substituteValue step (I.substitution face) value >>= coerceWith step (line ty) from target
          image step equivalence point = field step 0 equivalence >>= \function -> applyValueWith step Explicit function point
          constantSide entry@(face, _, equivalence) =
            (face,) $ native \step point -> do
              target <- pointOf point
              moved <- carried step entry target
              at step target equivalence >>= \equivalenceAt -> image step equivalenceAt moved
      baseFrom <- at normaliser from baseLine
      start <- casesAt from >>= \casesFrom -> unglueWith normaliser baseFrom casesFrom value
      composed <- composeAlong normaliser (line baseLine) from to (map constantSide constant) start
      baseTo <- at normaliser to baseLine
      casesTo <- casesAt to
      -- where the coerced value is already known: a constant face, or the
      -- points equal.
      let known = [(face, Just entry) | entry@(face, _, _) <- constant] ++ [(face, Nothing) | Just face <- [I.solve [(from, to)]]]
      fibres <- forM casesTo \(face, ty, equivalence) -> do
        let restricted = substituteValue normaliser (I.substitution face)
        over <- restricted composed
        partials <- sequence do
          (knownFace, origin) <- known
          Just solved <- [I.meet face knownFace]
          pure do
            point <- maybe (Right value) (\entry -> carried normaliser entry to) origin >>= substituteValue normaliser (I.substitution solved)
            overThere <- substituteValue normaliser (I.substitution solved) over
            Right (solved, point, VPathLambda (constantLine overThere))
        tyThere <- restricted ty
        equivalenceThere <- restricted equivalence
        baseThere <- restricted baseTo
        (point, path) <- extendFibre normaliser baseThere tyThere equivalenceThere over partials
        end <- image normaliser equivalenceThere point
        Right (face, ty, equivalence, point, path, over, end)
      let pathSide (face, _, _, _, path, over, end) = (face, native \step point -> pointOf point >>= \target -> pathApplyWith step path target over end)
          still = [(face, constantLine composed) | (face, _) <- known]
      glueValue baseTo [(face, ty, equivalence, point) | (face, ty, equivalence, point, _, _, _) <- fibres]
        <$> composeWith normaliser baseTo I.Zero I.One (map pathSide fibres ++ still) composed
    _ -> Left "a coerced glue type changed its type former"
  where
    probe = probeLevel outer
    -- every later step runneth below the probe: a value restricted at the
    -- probe would otherwise take a fresh variable of the same level, given to
    -- a restricted line, for the probe and replace it.
    normaliser = outer {probeLevel = probe - 1}

-- a fibre of an equivalence over a base value, as a point and a path from
-- the base value to the point's image, that is each partial fibre on its
-- face. the equivalence's fibres are contractible, so its centre is
-- composed along the contraction to each partial fibre: the point in the
-- type, and the path along the points composed so far.
extendFibre :: Normaliser -> Value -> Value -> Value -> Value -> [(I.Face, Value, Value)] -> Either String (Value, Value)
extendFibre normaliser base ty equivalence over partials = do
  let part index = field normaliser index equivalence
      apply step function' = foldM (applyValueWith step Explicit) function'
  function <- part 0
  center <- part 1
  centerPath <- part 2
  contract <- part 3
  contractPath <- part 4
  start <- apply normaliser center [over]
  startPath <- apply normaliser centerPath [over]
  contractions <- forM partials \(face, point, path) -> (face,point,path,,) <$> apply normaliser contract [over, point, path] <*> apply normaliser contractPath [over, point, path]
  let pointSides = [(face, native \step at -> pointOf at >>= \target -> pathApplyWith step toPoint target start point) | (face, point, _, toPoint, _) <- contractions]
      filled step target = composeWith step ty I.Zero target pointSides start
      pathLine = native \step at -> do
        filledAt <- pointOf at >>= filled step
        VPath (constantLine base) over <$> applyValueWith step Explicit function filledAt
      pathSides = [(face, native \step at -> pointOf at >>= \target -> pathApplyWith step square target startPath path) | (face, _, path, _, square) <- contractions]
  (,) <$> filled normaliser I.One <*> composeAlong normaliser pathLine I.Zero I.One pathSides startPath

-- homogeneous composition in a glue type, after ABCFHL: each case's value
-- is composed in its type under its face, and the base value is composed
-- with the sides taken to the base and each case's composition taken there
-- by its equivalence as further sides.
composeGlue :: Normaliser -> Value -> [(I.Face, Value, Value)] -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Either String Value
composeGlue normaliser glueBase glueCases from to cases base = do
  let filled (face, ty, _) step target = do
        let restricted = substituteValue step (I.substitution face)
        tyThere <- restricted ty
        baseThere <- restricted base
        let sidesThere = [(solved, native \inner point -> instantiateWith inner side point >>= substituteValue inner (I.substitution face)) | (sideFace, side) <- cases, Just solved <- [I.substitute (I.substitution face) sideFace]]
        composeWith step tyThere from target sidesThere baseThere
      unglued step = unglueWith step glueBase glueCases
      -- a side is a value of the glue type on its face, so it is unglued
      -- there.
      ungluedOn face step value = do
        let restricted = substituteValue step (I.substitution face)
        baseThere <- restricted glueBase
        casesThere <- sequence [(,,) solved <$> restricted ty <*> restricted equivalence | (caseFace, ty, equivalence) <- glueCases, Just solved <- [I.substitute (I.substitution face) caseFace]]
        unglueWith step baseThere casesThere value
      sides =
        [(face, native \step point -> instantiateWith step side point >>= ungluedOn face step) | (face, side) <- cases]
          ++ [ (face,) $ native \step point -> do
                 moved <- pointOf point >>= filled entry step
                 equivalenceThere <- substituteValue step (I.substitution face) equivalence
                 field step 0 equivalenceThere >>= \function -> applyValueWith step Explicit function moved
             | entry@(face, _, equivalence) <- glueCases
             ]
  start <- unglued normaliser base
  composed <- composeWith normaliser glueBase from to sides start
  points <- traverse (\entry -> filled entry normaliser to) glueCases
  Right (glueValue glueBase [(face, ty, equivalence, point) | ((face, ty, equivalence), point) <- zip glueCases points] composed)

-- heterogeneous composition along a line of types: the base is coerced to
-- the second point, and each side from its own point, then they compose in
-- the line's type there.
composeAlong :: Normaliser -> Closure -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Either String Value
composeAlong normaliser line from to cases base = do
  end <- instantiateWith normaliser line (intervalValue to)
  start <- coerceWith normaliser line from to base
  composeWith normaliser end from to (map carry cases) start
  where
    carry (face, side) = (face,) $ native \current point -> do
      target <- pointOf point
      instantiateWith current side point >>= coerceWith current line target to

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
  VNeutral (NPathApply path point left right) -> pathApplyWith normaliser (VNeutral path) point left right
  VNeutral (NCoerce family from to value) -> coerceWith normaliser family from to value
  VNeutral (NCompose ty from to cases base) -> composeWith normaliser ty from to cases base
  VNeutral (NUnglue base cases value) -> unglueWith normaliser base cases (VNeutral value)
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
  (NGlobal eliminator levels, arguments) -> case headDefinition of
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
                        along method _ [] = pure method
                        along method ty (point : rest) =
                          forceWith normaliser ty >>= \case
                            VPath line left right -> do
                              start <- instantiateWith normaliser line (intervalValue I.Zero) >>= \at -> lifted normaliser at left
                              end <- instantiateWith normaliser line (intervalValue I.One) >>= \at -> lifted normaliser at right
                              applied <- pathApplyWith normaliser method point start end
                              next <- instantiateWith normaliser line (intervalValue point)
                              along applied next rest
                            _ -> Left "a path constructor applied beyond its paths"
                    body <- instantiateLevels levels rule
                    method <- evaluateWith normaliser (reverse (prefix ++ map snd values)) body
                    ty <- constructorResult normaliser constructor constructorLevels parameters (map snd values)
                    along method ty [point | (point, _, _) <- layers] >>= \result -> applySpine normaliser result extra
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
                let indicesAt step point = instantiateWith step line point >>= maybe (Left "a carried line changed its type former") (\(_, _, _, at) -> Right at) . familyApplied step
                    motiveLine = native \step point -> pointOf point >>= \target -> indicesAt step point >>= \at -> motiveAt step at (formalCoerce line from target base)
                start <- indicesAt normaliser (intervalValue from) >>= \at -> eliminated normaliser at base
                coerceWith normaliser motiveLine from to start >>= \result -> applySpine normaliser result extra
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
        VRecordType fields -> RecordType <$> traverse (traverse (go context depth)) fields
        VRecord fields -> Record <$> traverse (traverse (go context depth)) fields
        VInterval -> Right Interval
        VIntervalValue point -> intervalTerm depth point
        VPath family left right -> Path <$> scoped context depth family <*> go context depth left <*> go context depth right
        VPathLambda body -> PathLambda <$> scoped context depth body
        VGlue base cases -> Glue <$> go context depth base <*> glueCases context depth cases
        VGlueIn base cases inner ->
          GlueIn
            <$> go context depth base
            <*> traverse (\(face, ty, equivalence, side) -> (,,,) <$> faceTerm depth face <*> go context depth ty <*> go context depth equivalence <*> go context depth side) cases
            <*> go context depth inner
        VGlued {} -> Left "a forced value is still folded"
        VGluedField {} -> Left "a forced value is still folded"
    applied context depth name levels spine =
      foldM (\function (plicity, argument) -> Apply plicity function <$> argumentTerm context depth plicity argument) (Global name (map normaliseLevel levels)) spine
    -- implicit arguments, such as dictionaries, are not shown, so they stay
    -- folded instead of being walked.
    argumentTerm context depth plicity argument = case plicity of
      Implicit | foldImplicit -> quoteFoldedWith normaliser depth argument
      _ -> go context depth argument
    binder context depth constructor domain closure = constructor <$> go context depth domain <*> scoped context depth closure
    glueCases context depth = traverse \(face, ty, equivalence) -> (,,) <$> faceTerm depth face <*> go context depth ty <*> go context depth equivalence
    -- a closure's body under a fresh variable.
    scoped context depth closure = openGlued normaliser closure (VNeutral (NLocal depth)) >>= go context (depth + 1)
    neutralTerm context depth = \case
      NLocal level
        | level < 0 || level >= depth -> Left "neutral local outside quotation scope"
        | otherwise -> Right (Local (depth - level - 1))
      NGlobal name levels -> Right (Global name (map normaliseLevel levels))
      NApply plicity function argument -> Apply plicity <$> neutralTerm context depth function <*> argumentTerm context depth plicity argument
      NMeta identity arguments -> Meta identity <$> traverse (go context depth) arguments
      NProject record name -> (`Project` name) <$> neutralTerm context depth record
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
      VRecordType {} -> True
      VPath {} -> True
      VGlue {} -> True
      VNeutral neutral
        | (NGlobal name _, _) <- neutralSpine neutral -> case definitionBody <$> Map.lookup name (normalGlobals normaliser) of
            Just Eliminator {} -> False
            Just DataConstructor {} -> False
            Just (Host key _) -> isNothing (pureOperation key)
            _ -> True
      _ -> False

-- a closed signature with its binder and result structure exposed and its
-- domains folded, as a declared type is stored.
normaliseSignature :: Globals -> Term -> Either String Term
normaliseSignature globals term = evaluateGlued (closed globals) [] term >>= quoteSignatureWith (closed globals) 0

-- whether two values have the same folded quotation, walking both at once so
-- a difference stoppeth the walk; a shared value is equal without a walk.
-- a folded definition against a forced value is compared by quotation.
foldedEqualWith :: Normaliser -> Int -> Value -> Value -> Either String Bool
foldedEqualWith normaliser depth left right = evalStateT (foldedCompareWith normaliser False depth left right) []

-- the universe level pairs by which two values' folded quotations alone
-- differ, if they differ by nothing else.
foldedAlikeWith :: Normaliser -> Int -> Value -> Value -> Either String (Maybe [(Level, Level)])
foldedAlikeWith normaliser depth left right =
  runStateT (foldedCompareWith normaliser True depth left right) [] <&> \(same, pairs) -> if same then Just pairs else Nothing

-- with 'alike', differing levels are recorded rather than compared.
foldedCompareWith :: Normaliser -> Bool -> Int -> Value -> Value -> StateT [(Level, Level)] (Either String) Bool
foldedCompareWith normaliser alike = go
  where
    go depth left right
      | depth < 0 = lift (Left "negative quotation depth")
      | shared left right = pure True
    go depth left@(VGlued name levels spine _) right@(VGlued otherName otherLevels otherSpine _)
      | name == otherName && length spine == length otherSpine = sameLevels levels otherLevels `andThen` spines depth spine otherSpine
      | alike = unfolded depth left right
      | otherwise = pure False
    -- one side folded and the other not: alike, the folded side is opened,
    -- since the other may be its unfolding at other levels.
    go depth left@VGlued {} right = if alike then unfolded depth left right else quoted depth left right
    go depth left right@VGlued {} = if alike then unfolded depth left right else quoted depth left right
    go depth left@(VGluedField index record _) right@(VGluedField otherIndex otherRecord _)
      | index == otherIndex = go depth record otherRecord
      | alike = unfolded depth left right
      | otherwise = pure False
    go depth left@VGluedField {} right = if alike then unfolded depth left right else quoted depth left right
    go depth left right@VGluedField {} = if alike then unfolded depth left right else quoted depth left right
    go depth left right = do
      actual <- lift (forceWith normaliser left)
      expected <- lift (forceWith normaliser right)
      case (actual, expected) of
        (VSort level, VSort other) -> sameLevels [level] [other]
        (VPi plicity domain codomain, VPi otherPlicity otherDomain otherCodomain) -> binder depth plicity domain codomain otherPlicity otherDomain otherCodomain
        (VLambda plicity domain body, VLambda otherPlicity otherDomain otherBody) -> binder depth plicity domain body otherPlicity otherDomain otherBody
        (VNeutral neutral, VNeutral other) -> neutrals depth neutral other
        (VLiteral name literal, VLiteral otherName otherLiteral) -> pure (name == otherName && literal == otherLiteral)
        (VRecordType fields, VRecordType others) -> records depth fields others
        (VRecord fields, VRecord others) -> records depth fields others
        (VInterval, VInterval) -> pure True
        (VIntervalValue point, VIntervalValue other) -> pure (point == other)
        (VPath family left right, VPath otherFamily otherLeft otherRight) ->
          intervalBinder depth family otherFamily `andThen` go depth left otherLeft `andThen` go depth right otherRight
        (VPathLambda body, VPathLambda other) -> intervalBinder depth body other
        (VGlue base cases, VGlue otherBase otherCases) -> go depth base otherBase `andThen` glueCases depth cases otherCases
        (VGlueIn base cases inner, VGlueIn otherBase otherCases otherInner) ->
          go depth base otherBase
            `andThen` glueCases depth [(face, ty, equivalence) | (face, ty, equivalence, _) <- cases] [(face, ty, equivalence) | (face, ty, equivalence, _) <- otherCases]
            `andThen` allM (\((_, _, _, side), (_, _, _, other)) -> go depth side other) (zip cases otherCases)
            `andThen` go depth inner otherInner
        (VGlued {}, _) -> lift (Left "a forced value is still folded")
        (_, VGlued {}) -> lift (Left "a forced value is still folded")
        (VGluedField {}, _) -> lift (Left "a forced value is still folded")
        (_, VGluedField {}) -> lift (Left "a forced value is still folded")
        _ -> pure False
    unfolded depth left right = do
      actual <- lift (forceWith normaliser left)
      expected <- lift (forceWith normaliser right)
      go depth actual expected
    quoted depth left right = do
      one <- lift (quoteFoldedWith normaliser depth left)
      other <- lift (quoteFoldedWith normaliser depth right)
      if alike
        then pure (mapLevels (const LZero) one == mapLevels (const LZero) other) `andThen` sameLevels (termLevels one) (termLevels other)
        else pure (one == other)
    sameLevels levels otherLevels
      | alike = True <$ modify' (filter (uncurry (/=)) (zip levels otherLevels) ++)
      | otherwise = pure (length levels == length otherLevels && map normaliseLevel levels == map normaliseLevel otherLevels)
    andThen first rest = first >>= \same -> if same then rest else pure False
    glueCases depth cases others =
      pure (map (\(face, _, _) -> face) cases == map (\(face, _, _) -> face) others)
        `andThen` allM (\((_, ty, equivalence), (_, otherTy, otherEquivalence)) -> go depth ty otherTy `andThen` go depth equivalence otherEquivalence) (zip cases others)
    spines depth spine otherSpine = allM (\((plicity, value), (otherPlicity, other)) -> pure (plicity == otherPlicity) `andThen` go depth value other) (zip spine otherSpine)
    records depth fields others = pure (map fst fields == map fst others) `andThen` allM (uncurry (go depth)) (zip (map snd fields) (map snd others))
    binder depth plicity domain body otherPlicity otherDomain otherBody =
      pure (plicity == otherPlicity) `andThen` go depth domain otherDomain `andThen` intervalBinder depth body otherBody
    intervalBinder depth body otherBody = do
      let variable = VNeutral (NLocal depth)
      inner <- lift (openGlued normaliser body variable)
      otherInner <- lift (openGlued normaliser otherBody variable)
      go (depth + 1) inner otherInner
    neutrals depth = curry \case
      (NLocal level, NLocal other)
        | level < 0 || level >= depth || other < 0 || other >= depth -> lift (Left "neutral local outside quotation scope")
        | otherwise -> pure (level == other)
      (NGlobal name levels, NGlobal otherName otherLevels) -> pure (name == otherName) `andThen` sameLevels levels otherLevels
      (NApply plicity function argument, NApply otherPlicity otherFunction otherArgument) ->
        pure (plicity == otherPlicity) `andThen` neutrals depth function otherFunction `andThen` go depth argument otherArgument
      (NMeta identity arguments, NMeta otherIdentity otherArguments) ->
        pure (identity == otherIdentity && length arguments == length otherArguments) `andThen` allM (uncurry (go depth)) (zip arguments otherArguments)
      (NProject record name, NProject otherRecord otherName) -> pure (name == otherName) `andThen` neutrals depth record otherRecord
      (NField index value, NField otherIndex other) -> pure (index == otherIndex) `andThen` neutrals depth value other
      -- the endpoints are fixed by the paths' types.
      (NPathApply path point _ _, NPathApply other otherPoint _ _) -> pure (point == otherPoint) `andThen` neutrals depth path other
      (NCoerce family from to value, NCoerce otherFamily otherFrom otherTo otherValue) ->
        pure (from == otherFrom && to == otherTo) `andThen` intervalBinder depth family otherFamily `andThen` go depth value otherValue
      (NCarry family from to value, NCarry otherFamily otherFrom otherTo otherValue) ->
        pure (from == otherFrom && to == otherTo) `andThen` intervalBinder depth family otherFamily `andThen` go depth value otherValue
      (NCompose ty from to cases base, NCompose otherTy otherFrom otherTo otherCases otherBase) ->
        pure (from == otherFrom && to == otherTo && map fst cases == map fst otherCases)
          `andThen` go depth ty otherTy
          `andThen` allM (\((_, side), (_, other)) -> intervalBinder depth side other) (zip cases otherCases)
          `andThen` go depth base otherBase
      (NUnglue base cases value, NUnglue otherBase otherCases otherValue) -> go depth base otherBase `andThen` glueCases depth cases otherCases `andThen` neutrals depth value otherValue
      _ -> pure False
    allM predicate = foldr (\item rest -> predicate item `andThen` rest) (pure True)

normalise :: Globals -> Int -> Term -> Either String Term
normalise globals depth term
  | depth < 0 = Left "negative normalisation depth"
  | otherwise = evaluate globals (openEnvironment depth) term >>= quote globals depth

-- each open local as itself; the innermost index denoteth the newest level.
openEnvironment :: Int -> [Value]
openEnvironment depth = map (VNeutral . NLocal) (reverse [0 .. depth - 1])
