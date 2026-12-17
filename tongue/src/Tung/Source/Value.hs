-- | value comparisons and quotations that elaboration needeth beyond the
-- kernel's: folded equality for unification and the shape of goals in
-- messages. the kernel's normaliser evaluateth and quoteth; nothing here is
-- trusted, since every definition is rechecked by the kernel.
module Tung.Source.Value
  ( foldedEqualWith,
    foldedAlikeWith,
    quoteDisplayWith,
  )
where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, modify', runStateT)
import Data.Functor ((<&>))
import Data.List (find)
import Data.Map.Strict qualified as Map
import Tung.Core.Normalise
import Tung.Core.Syntax
import Tung.Core.Universe (normaliseLevel)
import Tung.Identity (shared)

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
            `andThen` glueCases depth (glueTypeCases cases) (glueTypeCases otherCases)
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
