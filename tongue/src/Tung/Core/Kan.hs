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

import Data.List (nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Tung.Core.Interval qualified as I
import {-# SOURCE #-} Tung.Core.Normalise
import Tung.Core.Syntax
import Tung.Core.Value
import Tung.Identity (SymbolId (..))
import Tung.Primitive (coerceEquivalenceId)

-- a line evaluated at a fresh negative level distinct from every context
-- variable and outer probe, used only to inspect its head type former.
probeLine :: Normaliser -> Closure -> Value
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
coerceWith :: Normaliser -> Closure -> I.Point -> I.Point -> Value -> Value
coerceWith normaliser family from to value
  | from == to = value
  -- along a line of an indexed family without parameters every value
  -- is carried formally, so that a constructor, a path constructor at
  -- its points, and their ends agree; an eliminator taketh the
  -- carriage apart. a family with parameters pusheth whether or not
  -- they move, since that is stable under substitution.
  | Just (_, _, [], _ : _) <- familyApplied normaliser probed = formalCoerce family from to value
  | otherwise = case probed of
      VSort _ -> value
      VInterval -> value
      VPi plicity _ _ ->
        VLambda plicity (domainAt normaliser (intervalValue to)) $ native \current input ->
          -- the input carried back from the end to each point.
          let carried step point = coerceWith step (native domainAt) to (pointOf point) input
              result step point = instantiateWith step (codomain step point) (carried step point)
           in coerceWith current (native result) from to (applyValueWith current plicity value (carried current (intervalValue from)))
      VPath {} ->
        VPathLambda $ native \current point ->
          let target = pointOf point
              pathAt step position = case instantiateWith step family position of
                VPath line left right -> (line, left, right)
                _ -> broken "a coerced path changed its type former"
              typeAt step position = let (line, _, _) = pathAt step position in instantiateWith step line point
              zeroEnd = native \step position -> let (_, left, _) = pathAt step position in left
              oneEnd = native \step position -> let (_, _, right) = pathAt step position in right
              (_, left, right) = pathAt current (intervalValue from)
           in composeAlong current (native typeAt) from to (endCases target zeroEnd oneEnd) (pathApplyWith current value target left right)
      VConstant name _ []
        | Just definition <- Map.lookup name (normalGlobals normaliser),
          closedType definition ->
            value
      VGlue {} -> coerceGlue normaliser family from to value
      _
        | Just (name, levels, _, indexed) <- familyApplied normaliser probed -> coerceFamily name levels (null indexed)
        | otherwise -> stuck
  where
    probed = probeLine normaliser family
    stuck = VNeutral (NCoerce family from to value)
    product step point = case instantiateWith step family point of
      VPi _ domain result -> (domain, result)
      _ -> broken "a coerced product changed its type former"
    domainAt step = fst . product step
    codomain step = snd . product step
    -- a family without parameters or indices, or a host value type.
    closedType Definition {definitionType = Sort _, definitionBody} = case definitionBody of
      TypeConstructor InductiveInfo {inductiveParameterCount = 0, inductiveIndexPlicities = []} -> True
      Host {} -> True
      _ -> False
    closedType _ = False
    coerceFamily name levels unindexedLine = case constructed normaliser name value of
      Just (constructor, types, fields) ->
        let movedAt = movedFields types fields
            -- the constructor's own indices at a point, of its
            -- fields moved there.
            own step point = constructorIndices step constructor levels (parametersAt step point) (movedAt step point)
            built = rebuild normaliser constructor levels parameters fields (movedAt normaliser (intervalValue to))
         in -- a constructor of an indexed family is carried along
            -- the indices that its moved fields leave unmatched. the
            -- carriage goeth from the end to the start, so from a point
            -- to itself it is nothing, as coercion must be.
            if unindexedLine then built else formalCoerce (carriage own) to from built
      Nothing -> case forceWith normaliser value of
        -- a formal composition is carried by carrying its base
        -- and its sides, then composing at the end.
        VNeutral (NCompose _ start end cases base) ->
          let carried step = coerceWith step family from to
              sides = [(face, native \step point -> carried step (instantiateWith step side point)) | (face, side) <- cases]
           in composeWith normaliser (instantiateWith normaliser family (intervalValue to)) start end sides (carried normaliser base)
        -- a formal coercion along indices `x ↦ K x` is carried
        -- through the square that composeth from `K x` along
        -- the parameters, its side the line's indices where `x`
        -- is the coercion's end: its value is carried along the
        -- square's start, then formally along its end.
        VNeutral (NCarry inner start end carried) ->
          let across step x point = joined step point [(face, indicesAt) | Just face <- [I.solve [(pointOf x, end)]]] (carriedIndices step inner x)
              startLine = native \step point -> familyType name levels (parametersAt step point) (across step (intervalValue start) point)
           in formalCoerce (familyLine name levels parameters \step x -> across step x (intervalValue to)) start end (coerceWith normaliser startLine from to carried)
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
          | (core, layers@(_ : _)) <- pathLayers neutral,
            Just (constructor, types, fields) <- constructed normaliser name (VNeutral core) ->
              let points = [point | (point, _, _) <- layers]
                  movedAt = movedFields types fields
                  -- the constructor at a point, its fields
                  -- moved there, with its type.
                  builtAt step point =
                    let at = parametersAt step point
                        moved = movedAt step point
                     in (rebuild step constructor levels at fields moved, constructorResult step constructor levels at moved)
                  -- its result is a path type; its indices
                  -- are those of the family its paths lie in.
                  own step point = case familyApplied step (forceWith step (pathTypeAt step (snd (builtAt step point)) points)) of
                    Just (_, _, _, indices) -> indices
                    Nothing -> broken "a path constructor's paths lie outside its family"
                  -- the line a boundary at `y` is coerced along.
                  lineFrom y = native \step x -> familyType name levels (parametersAt step x) (square own step y x)
                  carried y moved
                    | unindexedLine = moved
                    | otherwise = formalCoerce (carriage own) (pointOf y) from moved
                  boundaryAt position end = native \step point -> case forceWith step (pathTypeAt step (snd (builtAt step point)) (take position points)) of
                    VPath line left right ->
                      let endType = instantiateWith step line (intervalValue end)
                          (boundary, _) = applyPoints step (if end == I.Zero then left else right) endType (drop (position + 1) points)
                       in carried point (coerceWith step (if unindexedLine then family else lineFrom point) (pointOf point) to boundary)
                    _ -> broken "a path constructor applied beyond its paths"
                  sides = [(face, boundaryAt position end) | (position, point) <- zip [0 ..] points, end <- [I.Zero, I.One], Just face <- [I.solve [(point, end)]]]
                  (built, ty) = builtAt normaliser (intervalValue to)
                  (start, _) = applyPoints normaliser built ty points
               in composeWith normaliser (instantiateWith normaliser family (intervalValue to)) to from sides (carried (intervalValue to) start)
        _ -> stuck
      where
        lineAt step point = fromMaybe (broken "a coerced family changed its type former") (familyApplied step (instantiateWith step family point))
        parametersAt step point = let (_, _, at, _) = lineAt step point in at
        indicesAt step point = let (_, _, _, indices) = lineAt step point in indices
        joined step = composeIndices step levels name parametersAt from
        -- the square `r y x` composeth from the indices `own y`
        -- at `x = y` toward `x`, with the line's indices as its
        -- side where `y` is the start: so `r y y` is `own y` and
        -- `r start x` the line's.
        square own step y x =
          let start = pointOf y
           in composeIndices step levels name parametersAt start x [(face, indicesAt) | Just face <- [I.solve [(start, from)]]] (own step y)
        -- the line `y ↦ r y end` that a constructor at the end is
        -- carried along to the start.
        carriage own = familyLine name levels parameters \step y -> square own step y (intervalValue to)
        -- a constructor's fields, each coerced along its type at the
        -- moving parameters, to a point.
        movedFields types fields = moveFields (\step _ line target -> coerceWith step line from target) typeAt types (map snd fields)
        typeAt step point = fieldType step levels (parametersAt step point)
        parameters = parametersAt normaliser (intervalValue to)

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
composeWith :: Normaliser -> Value -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Value
composeWith normaliser ty from to written base
  | from == to = base
  | (_, side) : _ <- filter (I.isTrue . fst) written = instantiateWith normaliser side (intervalValue to)
  | otherwise = case forceWith normaliser ty of
      VPi plicity domain codomain ->
        VLambda plicity domain $ native \current input ->
          composeWith current (instantiateWith current codomain input) from to (sides (\step value -> applyValueWith step plicity value input)) (applyValueWith current plicity base input)
      VPath family left right ->
        VPathLambda $ native \current point ->
          let target = pointOf point
              ends = endCases target (constantLine left) (constantLine right)
           in composeWith current (instantiateWith current family point) from to (sides (\step value -> pathApplyWith step value target left right) ++ ends) (pathApplyWith current base target left right)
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
          Just (_, fieldInfo) <- constructorInfo (normalGlobals normaliser) constructor ->
            let types = [ty | (_, ty, _) <- fieldInfo]
                sidesAt index = [(face, native \step point -> field step index (instantiateWith step side point)) | (face, side) <- cases]
                typeAt step _ = fieldType step levels parameters
                move step index line target value
                  | dependent index (types !! index) = composeAlong step line from target (sidesAt index) value
                  | otherwise = composeWith step (instantiateWith step line (intervalValue target)) from target (sidesAt index) value
                fields = [field normaliser index base | index <- [0 .. length fieldInfo - 1]]
             in rebuild normaliser constructor levels parameters [(plicity, value) | ((plicity, _, _), value) <- zip fieldInfo fields] (moveFields move typeAt types fields normaliser (intervalValue to))
        -- a repeated face is redundant, as its sides agree there.
        | otherwise -> VNeutral (NCompose forced from to (nubBy (\(face, _) (other, _) -> face == other) written) base)
  where
    -- a side is typed only on its face, so the rules read it there.
    cases = [(face, native \step point -> instantiateWith step (substituteClosure step (I.substitution face) side) point) | (face, side) <- written]
    -- each side with an eliminator applied at every point.
    sides eliminate = [(face, native \current point -> eliminate current (instantiateWith current side point)) | (face, side) <- cases]

-- a family without indices applied to its parameters, as its name, levels,
-- and parameters.
unindexed :: Normaliser -> Value -> Maybe (SymbolId, [Level], [(Plicity, Value)])
unindexed normaliser value = case familyApplied normaliser value of
  Just (name, levels, parameters, []) -> Just (name, levels, parameters)
  _ -> Nothing

-- a line of a family at fixed parameters, its indices given at each point.
familyLine :: SymbolId -> [Level] -> [(Plicity, Value)] -> (Normaliser -> Value -> [(Plicity, Value)]) -> Closure
familyLine name levels parameters indicesAt = native \step point -> familyType name levels parameters (indicesAt step point)

-- the indices of an indexed family line at a point.
carriedIndices :: Normaliser -> Closure -> Value -> [(Plicity, Value)]
carriedIndices step line point = case familyApplied step (instantiateWith step line point) of
  Just (_, _, _, indices) -> indices
  Nothing -> broken "a carried line changed its type former"

-- the codomain of nested path types instantiated at each point in turn.
pathTypeAt :: Normaliser -> Value -> [I.Point] -> Value
pathTypeAt step = foldl' \layer point -> case forceWith step layer of
  VPath line _ _ -> instantiateWith step line (intervalValue point)
  _ -> broken "a path constructor applied beyond its paths"

-- a family's index types, each scoped over the parameters and the earlier
-- indices.
indexTypes :: Normaliser -> SymbolId -> [Term]
indexTypes normaliser name = case Map.lookup name (normalGlobals normaliser) of
  Just Definition {definitionType, definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount}} ->
    map snd (drop inductiveParameterCount (fst (termTelescope definitionType)))
  _ -> broken "missing indexed family"

-- the indices of a constructor's type at its parameters and fields.
constructorIndices :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [Value] -> [(Plicity, Value)]
constructorIndices normaliser constructor levels parameters fields = case Map.lookup constructor (normalGlobals normaliser) of
  Just Definition {definitionType}
    | Just (count, _) <- constructorInfo (normalGlobals normaliser) constructor ->
        map (fmap (fieldType normaliser levels parameters fields)) (drop count (snd (termSpine (snd (termTelescope definitionType)))))
  _ -> broken "missing constructor"

-- a constructor's type at its parameters and fields: for a path
-- constructor a path type, whose ends and whose line's paths' ends are its
-- boundary.
constructorResult :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [Value] -> Value
constructorResult normaliser constructor levels parameters fields = case Map.lookup constructor (normalGlobals normaliser) of
  Just Definition {definitionType} -> fieldType normaliser levels parameters fields (snd (termTelescope definitionType))
  Nothing -> broken "missing constructor"

-- a value of a path type applied at each point in turn, each application
-- reading its ends from the type, with the type that remaineth.
applyPoints :: Normaliser -> Value -> Value -> [I.Point] -> (Value, Value)
applyPoints normaliser = applyPointsWith normaliser \_ left right -> (left, right)

-- 'applyPoints' with each application's ends made from the type's line and
-- ends.
applyPointsWith :: Normaliser -> (Closure -> Value -> Value -> (Value, Value)) -> Value -> Value -> [I.Point] -> (Value, Value)
applyPointsWith _ _ value ty [] = (value, ty)
applyPointsWith normaliser ends value ty (point : rest) = case forceWith normaliser ty of
  VPath line left right ->
    let (start, end) = ends line left right
     in applyPointsWith normaliser ends (pathApplyWith normaliser value point start end) (instantiateWith normaliser line (intervalValue point)) rest
  _ -> broken "a path constructor applied beyond its paths"

-- a family's indices composed from one point to another in its index
-- telescope, along its parameters at each point, as a bundle's fields are,
-- with each side giving every index at a point where its face holdeth.
composeIndices ::
  Normaliser ->
  [Level] ->
  SymbolId ->
  (Normaliser -> Value -> [(Plicity, Value)]) ->
  I.Point ->
  Value ->
  [(I.Face, Normaliser -> Value -> [(Plicity, Value)])] ->
  [(Plicity, Value)] ->
  [(Plicity, Value)]
composeIndices normaliser levels name parametersAt from target sides base =
  zip (map fst base) (moveFields move typeAt (indexTypes normaliser name) (map snd base) normaliser target)
  where
    typeAt step point = fieldType step levels (parametersAt step point)
    move step index line to = composeAlong step line from to [(face, native \inner point -> snd (side inner point !! index)) | (face, side) <- sides]

-- a value of a family as its constructor, the types of the constructor's
-- fields, and its fields, when it is a constructor of the family applied in
-- full.
constructed :: Normaliser -> SymbolId -> Value -> Maybe (SymbolId, [Term], [(Plicity, Value)])
constructed normaliser family value = case constructorForm (forceWith normaliser value) of
  VConstant constructor _ arguments
    | Just Definition {definitionBody = DataConstructor owner _} <- Map.lookup constructor (normalGlobals normaliser),
      owner == family,
      Just (count, fields) <- constructorInfo (normalGlobals normaliser) constructor,
      length arguments == count + length fields ->
        Just (constructor, [ty | (_, ty, _) <- fields], drop count arguments)
  _ -> Nothing

-- a constructor's field type, scoped over the family's parameters and the
-- earlier fields, at given ones.
fieldType :: Normaliser -> [Level] -> [(Plicity, Value)] -> [Value] -> Term -> Value
fieldType normaliser levels parameters earlier = evaluateAt normaliser levels (reverse (map snd parameters ++ earlier))

-- whether a field's type nameth an earlier field.
dependent :: Int -> Term -> Bool
dependent index ty = any (< index) (freeIndices ty)

-- a constructor's first fields moved from one point to another, each by
-- `move` along the line of its type, which `typeAt` giveth at a point from
-- the earlier fields moved there. a field whose type nameth no earlier field
-- taketh its type from the unmoved ones.
moveFields ::
  (Normaliser -> Int -> Closure -> I.Point -> Value -> Value) ->
  (Normaliser -> Value -> [Value] -> Term -> Value) ->
  [Term] ->
  [Value] ->
  Normaliser ->
  Value ->
  [Value]
moveFields move typeAt types fields = go (length fields)
  where
    go count step point = [move step index (line index ty) (pointOf point) value | (index, ty, value) <- take count (zip3 [0 ..] types fields)]
    line index ty = native \inner other -> typeAt inner other (if dependent index ty then go index inner other else take index fields) ty

-- a constructor applied to its family's parameters and new fields; a
-- number constructor of a literal is a literal.
rebuild :: Normaliser -> SymbolId -> [Level] -> [(Plicity, Value)] -> [(Plicity, Value)] -> [Value] -> Value
rebuild normaliser constructor levels parameters fields values =
  reduceNeutral normaliser (applyNeutral (NGlobal constructor levels) ([(Implicit, parameter) | (_, parameter) <- parameters] ++ zip (map fst fields) values))

-- a value of a glue type taken to the base: by a case's equivalence where
-- that case's face holdeth, to the base value of a glued value, and stuck
-- on a neutral.
unglueWith :: Normaliser -> Value -> [GlueCase I.Face Value] -> Value -> Value
unglueWith normaliser base cases value = case [equivalence | GlueCase face _ equivalence <- cases, I.isTrue face] of
  equivalence : _ -> applyEquivalence normaliser equivalence value
  [] -> case forceWith normaliser value of
    VGlueIn _ _ inner -> inner
    VNeutral neutral -> VNeutral (NUnglue base cases neutral)
    _ -> broken "unglue of a value that is not glued"

applyEquivalence :: Normaliser -> Value -> Value -> Value
applyEquivalence normaliser equivalence = applyValueWith normaliser Explicit (field normaliser 0 equivalence)

-- glue cases restricted by a substitution, without those whose faces it
-- maketh impossible.
substituteGlueCases :: Normaliser -> I.Substitution -> [GlueCase I.Face Value] -> [GlueCase I.Face Value]
substituteGlueCases normaliser replaced cases =
  [(substituteValue normaliser replaced <$> glued) {caseFace = solved} | glued <- cases, Just solved <- [I.substitute replaced (caseFace glued)]]

-- a value with interval variables replaced by points, computed again where a
-- replaced variable unblocketh it. this restricteth a value to a face. a
-- closure's own input is never replaced, so a closure replaceth in its
-- environment and a native line in its result.
substituteValue :: Normaliser -> I.Substitution -> Value -> Value
substituteValue normaliser replaced
  | Map.null replaced = id
  | otherwise = go
  where
    go = \case
      VPi plicity domain codomain -> VPi plicity (go domain) (scoped codomain)
      VLambda plicity domain body -> VLambda plicity (go domain) (scoped body)
      VNeutral value -> neutral value
      VGlued name levels spine unfolded -> VGlued name levels (map (fmap go) spine) (go unfolded)
      VGluedField index record unfolded -> VGluedField index (go record) (go unfolded)
      VPath family left right -> VPath (scoped family) (go left) (go right)
      VPathLambda body -> VPathLambda (scoped body)
      VGlue base cases -> glueType (go base) (glueCases cases)
      VGlueIn base cases inner ->
        glueValue (go base) [((go <$> glued) {caseFace = solved}, go side) | (glued, side) <- cases, Just solved <- [I.substitute replaced (caseFace glued)]] (go inner)
      value -> value
    glueCases = substituteGlueCases normaliser replaced
    scoped = substituteClosure normaliser replaced
    point = I.point replaced
    neutral = \case
      NLocal level -> maybe (VNeutral (NLocal level)) intervalValue (Map.lookup level replaced)
      NGlobal name levels -> VNeutral (NGlobal name levels)
      NApply plicity function argument -> applyValueWith normaliser plicity (neutral function) (go argument)
      NMeta identity arguments -> VNeutral (NMeta identity (map go arguments))
      NField index value -> field normaliser index (neutral value)
      NPathApply path at left right -> pathApplyWith normaliser (neutral path) (point at) (go left) (go right)
      NCoerce family from to value -> coerceWith normaliser (scoped family) (point from) (point to) (go value)
      NCarry family from to value -> formalCoerce (scoped family) (point from) (point to) (go value)
      NCompose ty from to cases base ->
        composeWith normaliser (go ty) (point from) (point to) [(solved, scoped side) | (face, side) <- cases, Just solved <- [I.substitute replaced face]] (go base)
      NUnglue base cases value -> unglueWith normaliser (go base) (glueCases cases) (neutral value)

-- composition in a universe, after ABCFHL: the glue type of the base along
-- each side at the second point, by coercion back along that side, and along
-- the base itself by the identity where the two points are equal. so where
-- a face holdeth it is that side at the second point, and from a point to
-- itself it is the base.
composeUniverse :: Normaliser -> Level -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Value
composeUniverse normaliser level from to cases base =
  glueType base $
    [GlueCase face base (coerced (constantLine base)) | Just face <- [I.solve [(from, to)]]]
      ++ [GlueCase face (instantiateWith normaliser side (intervalValue to)) (coerced side) | (face, side) <- cases]
  where
    coerced line = coerceEquivalence normaliser level (VLambda Explicit VInterval line) to from

-- `coerce_≃` applied in full, folded until its fields are read.
coerceEquivalence :: Normaliser -> Level -> Value -> I.Point -> I.Point -> Value
coerceEquivalence normaliser level family from to =
  applyGluedSpine normaliser (evaluateGlued normaliser [] (Global coerceEquivalenceId [level])) [(Explicit, family), (Explicit, intervalValue from), (Explicit, intervalValue to)]

-- a closure restricted as 'substituteValue' restricteth a value. a term
-- closure is restricted in its environment before it runneth. a native line
-- is restricted in its result, and runneth with fresh variables below every
-- replaced one: a replaced variable may be a probe that the running rule
-- would otherwise take as its own fresh variable.
substituteClosure :: Normaliser -> I.Substitution -> Closure -> Closure
substituteClosure normaliser replaced
  | Map.null replaced = id
  | otherwise = \case
      Closure levels environment body -> Closure levels (map (substituteValue normaliser replaced) environment) body
      Native (Line body) -> native \step input -> substituteValue step replaced (body (below step) input)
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
coerceGlue :: Normaliser -> Closure -> I.Point -> I.Point -> Value -> Value
coerceGlue outer family from to value = case instantiateWith normaliser family (VNeutral (NLocal probe)) of
  VGlue baseLine caseLines ->
    let at step target = substituteValue step (Map.singleton probe target)
        line lineValue = native \step point -> at step (pointOf point) lineValue
        casesAt target = substituteGlueCases normaliser (Map.singleton probe target) caseLines
        constant = [glued | glued <- caseLines, not (I.mentions probe (caseFace glued))]
        -- the value restricted to a constant case's face, coerced along its type.
        carried step (GlueCase face ty _) target = coerceWith step (line ty) from target (substituteValue step (I.substitution face) value)
        constantSide entry@(GlueCase face _ equivalence) =
          (face, native \step point -> let target = pointOf point in applyEquivalence step (at step target equivalence) (carried step entry target))
        start = unglueWith normaliser (at normaliser from baseLine) (casesAt from) value
        composed = composeAlong normaliser (line baseLine) from to (map constantSide constant) start
        baseTo = at normaliser to baseLine
        -- where the coerced value is already known: a constant face, or the
        -- points equal.
        known = [(caseFace glued, Just glued) | glued <- constant] ++ [(face, Nothing) | Just face <- [I.solve [(from, to)]]]
        fibre glued@(GlueCase face ty equivalence) =
          let restricted = substituteValue normaliser (I.substitution face)
              over = restricted composed
              partials =
                [ (solved, there (maybe value (\entry -> carried normaliser entry to) origin), VPathLambda (constantLine (there over)))
                | (knownFace, origin) <- known,
                  Just solved <- [I.meet face knownFace],
                  let there = substituteValue normaliser (I.substitution solved)
                ]
              equivalenceThere = restricted equivalence
              (point, path) = extendFibre normaliser (restricted baseTo) (restricted ty) equivalenceThere over partials
              end = applyEquivalence normaliser equivalenceThere point
           in ((glued, point), (face, native \step at' -> pathApplyWith step path (pointOf at') over end))
        fibres = map fibre (casesAt to)
        still = [(face, constantLine composed) | (face, _) <- known]
     in glueValue baseTo (map fst fibres) (composeWith normaliser baseTo I.Zero I.One (map snd fibres ++ still) composed)
  _ -> broken "a coerced glue type changed its type former"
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
extendFibre :: Normaliser -> Value -> Value -> Value -> Value -> [(I.Face, Value, Value)] -> (Value, Value)
extendFibre normaliser base ty equivalence over partials =
  (filled normaliser I.One, composeAlong normaliser pathLine I.Zero I.One pathSides startPath)
  where
    -- a part of the equivalence at some inputs: its function, its centre
    -- and that centre's path, and its contraction and that one's path.
    part index = foldl' (applyValueWith normaliser Explicit) (field normaliser index equivalence)
    function = part 0 []
    start = part 1 [over]
    startPath = part 2 [over]
    contractions = [(face, point, path, part 3 [over, point, path], part 4 [over, point, path]) | (face, point, path) <- partials]
    pointSides = [(face, native \step at -> pathApplyWith step toPoint (pointOf at) start point) | (face, point, _, toPoint, _) <- contractions]
    filled step target = composeWith step ty I.Zero target pointSides start
    pathLine = native \step at -> VPath (constantLine base) over (applyValueWith step Explicit function (filled step (pointOf at)))
    pathSides = [(face, native \step at -> pathApplyWith step square (pointOf at) startPath path) | (face, _, path, _, square) <- contractions]

-- homogeneous composition in a glue type, after ABCFHL: each case's value
-- is composed in its type under its face, and the base value is composed
-- with the sides taken to the base and each case's composition taken there
-- by its equivalence as further sides.
composeGlue :: Normaliser -> Value -> [GlueCase I.Face Value] -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Value
composeGlue normaliser glueBase glueCases from to cases base =
  glueValue glueBase [(entry, filled entry normaliser to) | entry <- glueCases] (composeWith normaliser glueBase from to sides (unglueWith normaliser glueBase glueCases base))
  where
    filled (GlueCase face ty _) step target =
      let restricted inner = substituteValue inner (I.substitution face)
          sidesThere = [(solved, native \inner point -> restricted inner (instantiateWith inner side point)) | (sideFace, side) <- cases, Just solved <- [I.substitute (I.substitution face) sideFace]]
       in composeWith step (restricted step ty) from target sidesThere (restricted step base)
    -- a side is a value of the glue type on its face, so it is unglued
    -- there.
    ungluedOn face step = unglueWith step (substituteValue step (I.substitution face) glueBase) (substituteGlueCases step (I.substitution face) glueCases)
    sides =
      [(face, native \step point -> ungluedOn face step (instantiateWith step side point)) | (face, side) <- cases]
        ++ [ (face, native \step point -> applyEquivalence step (substituteValue step (I.substitution face) equivalence) (filled entry step (pointOf point)))
           | entry@(GlueCase face _ equivalence) <- glueCases
           ]

-- heterogeneous composition along a line of types: the base is coerced to
-- the second point, and each side from its own point, then they compose in
-- the line's type there.
composeAlong :: Normaliser -> Closure -> I.Point -> I.Point -> [(I.Face, Closure)] -> Value -> Value
composeAlong normaliser line from to cases base =
  composeWith normaliser (instantiateWith normaliser line (intervalValue to)) from to (map carry cases) (coerceWith normaliser line from to base)
  where
    carry (face, side) = (face, native \current point -> coerceWith current line (pointOf point) to (instantiateWith current side point))
