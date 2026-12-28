{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | the kan rules of cartesian cubical type theory: coercion along a line of
-- types, composition, and glue types, with the walk that restricteth a value
-- to a face. evaluation calleth these rules and they evaluate, so this module
-- and `Tung.Core.Normalise` import each other, that one by its `hs-boot`.
module Tung.Core.Kan
  ( coerceWith,
    composeWith,
    composeAlong,
    unglueWith,
    carriedIndices,
    applyPointsWith,
    constructorResult,
    substituteClosure,
  )
where

import Control.Monad (foldM, forM)
import Data.List (nubBy)
import Data.Map.Strict qualified as Map
import Tung.Core.Interval qualified as I
import {-# SOURCE #-} Tung.Core.Normalise
import Tung.Core.Syntax
import Tung.Core.Value
import Tung.Identity (SymbolId (..))
import Tung.Primitive (coerceEquivalenceId)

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
-- coerceth its result at each input carried back along its domain; a bundle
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
      VConstant name _ []
        | Just definition <- Map.lookup name (normalGlobals normaliser),
          closedType definition ->
            Right value
      VGlue {} -> coerceGlue normaliser family from to value
      probed
        | Just (name, levels, _, indexed) <- familyApplied normaliser probed -> do
            let lineAt step point = instantiateWith step family point >>= maybe (Left "a coerced family changed its type former") Right . familyApplied step
                parametersAt step point = (\(_, _, parameters, _) -> parameters) <$> lineAt step point
                indicesAt step point = (\(_, _, _, indices) -> indices) <$> lineAt step point
                joined step = composeIndices step levels name parametersAt from
                -- the square `r y x` composeth from the indices `own y`
                -- at `x = y` toward `x`, with the line's indices as its
                -- side where `y` is the start: so `r y y` is `own y` and
                -- `r start x` the line's.
                square own step y x = do
                  start <- pointOf y
                  base <- own step y
                  composeIndices step levels name parametersAt start x [(face, indicesAt) | Just face <- [I.solve [(start, from)]]] base
                -- the line `y ↦ r y end` that a constructor at the end is
                -- carried along to the start.
                carriage own parameters = familyLine name levels parameters \step y -> square own step y (intervalValue to)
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
                built <- movedAt normaliser (intervalValue to) >>= rebuild normaliser constructor levels parameters fields
                -- a constructor of an indexed family is carried along
                -- the indices that its moved fields leave unmatched. the
                -- carriage goeth from the end to the start, so from a point
                -- to itself it is nothing, as coercion must be.
                pure if null indexed then built else formalCoerce (carriage own parameters) to from built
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
                          base <- carriedIndices step inner x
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
                  -- `fcom` is. a side coerceth its boundary along
                  -- `x ↦ r y x` to the end and carrieth it from `y` to the
                  -- start along `y ↦ r y end`, and the base is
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
                                  inner <- pathTypeAt step ty points
                                  forceWith step inner >>= maybe (Left "a path constructor's paths lie outside its family") (\(_, _, _, indices) -> Right indices) . familyApplied step
                                -- the line a boundary at `y` is coerced along.
                                lineFrom y = native \step x -> parametersAt step x >>= \at -> familyType name levels at <$> square own step y x
                                carried y moved
                                  | null indexed = Right moved
                                  | otherwise = (\start -> formalCoerce (carriage own parameters) start from moved) <$> pointOf y
                                boundaryAt position end = native \step point -> do
                                  target <- pointOf point
                                  (_, ty) <- builtAt step point
                                  layer <- pathTypeAt step ty (take position points)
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
-- path type composeth at each point, its ends as two more cases; an η-family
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
                  typeAt step _ = fieldType step levels parameters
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

-- a line of a family at fixed parameters, its indices given at each point.
familyLine :: SymbolId -> [Level] -> [(Plicity, Value)] -> (Normaliser -> Value -> Either String [(Plicity, Value)]) -> Closure
familyLine name levels parameters indicesAt = native \step point -> familyType name levels parameters <$> indicesAt step point

-- the indices of an indexed family line at a point.
carriedIndices :: Normaliser -> Closure -> Value -> Either String [(Plicity, Value)]
carriedIndices step line point =
  instantiateWith step line point >>= maybe (Left "a carried line changed its type former") (\(_, _, _, indices) -> Right indices) . familyApplied step

-- the codomain of nested path types instantiated at each point in turn.
pathTypeAt :: Normaliser -> Value -> [I.Point] -> Either String Value
pathTypeAt step = foldM \layer point ->
  forceWith step layer >>= \case
    VPath line _ _ -> instantiateWith step line (intervalValue point)
    _ -> Left "a path constructor applied beyond its paths"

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
applyPoints normaliser = applyPointsWith normaliser \_ left right -> Right (left, right)

-- 'applyPoints' with each application's ends made from the type's line and
-- ends.
applyPointsWith :: Normaliser -> (Closure -> Value -> Value -> Either String (Value, Value)) -> Value -> Value -> [I.Point] -> Either String (Value, Value)
applyPointsWith _ _ value ty [] = Right (value, ty)
applyPointsWith normaliser ends value ty (point : rest) =
  forceWith normaliser ty >>= \case
    VPath line left right -> do
      (start, end) <- ends line left right
      applied <- pathApplyWith normaliser value point start end
      next <- instantiateWith normaliser line (intervalValue point)
      applyPointsWith normaliser ends applied next rest
    _ -> Left "a path constructor applied beyond its paths"

-- a family's indices composed from one point to another in its index
-- telescope, along its parameters at each point, as a bundle's fields are,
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
    VConstant constructor _ arguments
      | Just Definition {definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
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

-- a value of a glue type taken to the base: by a case's equivalence where
-- that case's face holdeth, to the base value of a glued value, and stuck
-- on a neutral.
unglueWith :: Normaliser -> Value -> [GlueCase I.Face Value] -> Value -> Either String Value
unglueWith normaliser base cases value = case [equivalence | GlueCase face _ equivalence <- cases, I.isTrue face] of
  equivalence : _ -> applyEquivalence normaliser equivalence value
  [] ->
    forceWith normaliser value >>= \case
      VGlueIn _ _ inner -> Right inner
      VNeutral neutral -> Right (VNeutral (NUnglue base cases neutral))
      _ -> Left "unglue of a value that is not glued"

applyEquivalence :: Normaliser -> Value -> Value -> Either String Value
applyEquivalence normaliser equivalence value = field normaliser 0 equivalence >>= \function -> applyValueWith normaliser Explicit function value

-- glue cases restricted by a substitution, without those whose faces it
-- maketh impossible.
substituteGlueCases :: Normaliser -> I.Substitution -> [GlueCase I.Face Value] -> Either String [GlueCase I.Face Value]
substituteGlueCases normaliser replaced cases =
  sequence [traverse (substituteValue normaliser replaced) glued {caseFace = solved} | glued <- cases, Just solved <- [I.substitute replaced (caseFace glued)]]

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
      VGlued name levels spine unfolded -> (\arguments -> VGlued name levels arguments (unfolded >>= go)) <$> traverse (traverse go) spine
      VGluedField index record unfolded -> (\inner -> VGluedField index inner (unfolded >>= go)) <$> go record
      VPath family left right -> VPath <$> closure family <*> go left <*> go right
      VPathLambda body -> VPathLambda <$> closure body
      VGlue base cases -> glueType <$> go base <*> glueCases cases
      VGlueIn base cases inner -> do
        caseValues <- sequence [(,) <$> traverse go glued {caseFace = solved} <*> go side | (glued, side) <- cases, Just solved <- [I.substitute replaced (caseFace glued)]]
        glueValue <$> go base <*> pure caseValues <*> go inner
      value -> Right value
    glueCases = substituteGlueCases normaliser replaced
    closure = substituteClosure normaliser replaced
    point = I.point replaced
    neutral = \case
      NLocal level -> Right (maybe (VNeutral (NLocal level)) intervalValue (Map.lookup level replaced))
      NGlobal name levels -> Right (VNeutral (NGlobal name levels))
      NApply plicity function argument -> do
        functionValue <- neutral function
        go argument >>= applyValueWith normaliser plicity functionValue
      NMeta identity arguments -> VNeutral . NMeta identity <$> traverse go arguments
      NField index value -> neutral value >>= field normaliser index
      NPathApply path at left right -> do
        pathValue <- neutral path
        leftValue <- go left
        rightValue <- go right
        pathApplyWith normaliser pathValue (point at) leftValue rightValue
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
  same <- sequence [GlueCase face base <$> coerced (constantLine base) | Just face <- [I.solve [(from, to)]]]
  sides <- forM cases \(face, side) -> GlueCase face <$> instantiateWith normaliser side (intervalValue to) <*> coerced side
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
          casesAt target = substituteGlueCases normaliser (Map.singleton probe target) caseLines
          constant = [glued | glued <- caseLines, not (I.mentions probe (caseFace glued))]
          -- the value restricted to a constant case's face, coerced along its type.
          carried step (GlueCase face ty _) target = substituteValue step (I.substitution face) value >>= coerceWith step (line ty) from target
          constantSide entry@(GlueCase face _ equivalence) =
            (face,) $ native \step point -> do
              target <- pointOf point
              moved <- carried step entry target
              at step target equivalence >>= \equivalenceAt -> applyEquivalence step equivalenceAt moved
      baseFrom <- at normaliser from baseLine
      start <- casesAt from >>= \casesFrom -> unglueWith normaliser baseFrom casesFrom value
      composed <- composeAlong normaliser (line baseLine) from to (map constantSide constant) start
      baseTo <- at normaliser to baseLine
      casesTo <- casesAt to
      -- where the coerced value is already known: a constant face, or the
      -- points equal.
      let known = [(caseFace glued, Just glued) | glued <- constant] ++ [(face, Nothing) | Just face <- [I.solve [(from, to)]]]
      fibres <- forM casesTo \glued@(GlueCase face ty equivalence) -> do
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
        end <- applyEquivalence normaliser equivalenceThere point
        Right ((glued, point), path, over, end)
      let pathSide ((glued, _), path, over, end) = (caseFace glued, native \step point -> pointOf point >>= \target -> pathApplyWith step path target over end)
          still = [(face, constantLine composed) | (face, _) <- known]
      glueValue baseTo [fibre | (fibre, _, _, _) <- fibres]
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
      apply step = foldM (applyValueWith step Explicit)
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
composeGlue :: Normaliser -> Value -> [GlueCase I.Face Value] -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Either String Value
composeGlue normaliser glueBase glueCases from to cases base = do
  let filled (GlueCase face ty _) step target = do
        let restricted = substituteValue step (I.substitution face)
        tyThere <- restricted ty
        baseThere <- restricted base
        let sidesThere = [(solved, native \inner point -> instantiateWith inner side point >>= substituteValue inner (I.substitution face)) | (sideFace, side) <- cases, Just solved <- [I.substitute (I.substitution face) sideFace]]
        composeWith step tyThere from target sidesThere baseThere
      unglued step = unglueWith step glueBase glueCases
      -- a side is a value of the glue type on its face, so it is unglued
      -- there.
      ungluedOn face step value = do
        baseThere <- substituteValue step (I.substitution face) glueBase
        casesThere <- substituteGlueCases step (I.substitution face) glueCases
        unglueWith step baseThere casesThere value
      sides =
        [(face, native \step point -> instantiateWith step side point >>= ungluedOn face step) | (face, side) <- cases]
          ++ [ (face,) $ native \step point -> do
                 moved <- pointOf point >>= filled entry step
                 equivalenceThere <- substituteValue step (I.substitution face) equivalence
                 applyEquivalence step equivalenceThere moved
             | entry@(GlueCase face _ equivalence) <- glueCases
             ]
  start <- unglued normaliser base
  composed <- composeWith normaliser glueBase from to sides start
  points <- traverse (\entry -> filled entry normaliser to) glueCases
  Right (glueValue glueBase (zip glueCases points) composed)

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
