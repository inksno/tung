-- | one declaration's elaboration run: instance solving, goal rendering, and the
-- check that no hole remaineth. each checked result carrieth the checking
-- references `Unify` collected, and `elaborateHoles` rendereth goals after
-- instance selection.
module Tung.Source.Elaborate
  ( elaborateHoles,
    elaborateHolesReport,
    runWithHoles,
    universalLevels,
  )
where

import Control.Monad (unless)
import Data.Containers.ListUtils (nubOrd)
import Data.List (nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (Lambda, Literal)
import Tung.Core.Universe qualified as U
import Tung.Identity (SymbolId (..))
import Tung.Source.Environment
import Tung.Source.Error qualified as Error
import Tung.Source.Instance (solveInstances)
import Tung.Source.Unify qualified as E
import Tung.Source.Value qualified as V
import Tung.Token (SourceFailure (..))

-- universe holes are fresh across the complete declaration, including its
-- annotation and every occurrence of a universe-polymorphic global.
type Elaboration = E.Elaboration

-- one declaration's run, with the goal of each `sorry`, rendered once the
-- declaration's instances are chosen. resolved checking references travel
-- beside the result. a type must be determined: a top-level let is never
-- generalised over its holes, so a polymorphic let writeth its parameters.
elaborateHoles :: SourceProgram -> Elaboration (Term, N.Value) -> Either SourceFailure (K.Inferred, [Hole], Set.Set SymbolId)
elaborateHoles program action = fst (elaborateHolesReport program action)

-- keep diagnostic goals even when checking faileth. only the Right result may
-- cross the kernel boundary or enter the module environment.
elaborateHolesReport :: SourceProgram -> Elaboration (Term, N.Value) -> (Either SourceFailure (K.Inferred, [Hole], Set.Set SymbolId), Report)
elaborateHolesReport program@SourceProgram {..} action = (finish =<< checked, report)
  where
    (checked, report) = runWithHoles program (globals programEnvironment) do
      (term, ty) <- action
      solveInstances programEnvironment globalNames
      remaining <- E.takeInstanceGoals
      unless (null remaining) (E.failure "a bizen requirement hath a type that is still unknown; add an annotation")
      open <- E.unsolved
      unless (null open) (E.failure "a type is still unknown; write the polymorphic parameters, as [@α: *, x: α, α], or add an annotation")
      annotation <- E.quoteSignature 0 ty
      term <- E.zonk term
      annotation <- E.zonk annotation
      references <- E.takeReferences
      pure (term, annotation, references)
    finish ((term, annotation, references), constraints) = do
      -- folded solutions bring each global instantiation's constraints once.
      let constants = [(name, levels) | Global name levels <- concatMap subterms [term, annotation]]
      folded <- Error.fromString (traverse (uncurry instantiated) (nubOrd constants))
      result <- Error.fromString (K.generalise (Map.size programLevels) term annotation (constraints ++ concat folded))
      universalLevels programLevels (K.inferredConstraints result)
      pure (result, reportHoles report, references)
    instantiated name levels = case Map.lookup name (globals programEnvironment) of
      Just definition -> traverse (U.instantiateConstraint levels) (definitionConstraints definition)
      Nothing -> Right []

-- a written level holdeth for every level, as lean's universe names do: a
-- constraint among written levels alone would hold for only some of them. one
-- that also nameth an inferred level qualifieth that level instead.
universalLevels :: Map.Map String Int -> [Constraint] -> Either SourceFailure ()
universalLevels levels constraints = case filter (all written . concatMap (Set.toList . levelAtoms) . constraintLevels) constraints of
  [] -> Right ()
  constraint : _ -> Error.failure ("a written level holdeth for every level, but this declaration needeth " ++ shown constraint)
  where
    names = Map.fromList [(index, name) | (name, index) <- Map.toList levels]
    written = \case
      LParam index -> Map.member index names
      LZero -> True
      _ -> False
    shown = \case
      LevelEqual left right -> level left ++ " = " ++ level right
      LevelBelow left right -> level left ++ " ≤ " ++ level right
    level = \case
      LZero -> "0"
      LParam index -> Map.findWithDefault "?" index names
      LMax left right -> "(" ++ level left ++ " ⊔ " ++ level right ++ ")"
      LSucc inner -> case raised 1 inner of
        (LZero, count) -> show count
        (base, count) -> level base ++ " + " ++ show (count :: Int)
      LMeta _ -> "?"
    raised count = \case
      LSucc inner -> raised (count + 1) inner
      base -> (base, count)

-- the exception is caught inside inference so goal rendering can read its last
-- metavariable solutions. rejected speculative trials have already rolled back.
runWithHoles :: SourceProgram -> Globals -> Elaboration a -> (Either SourceFailure (a, [Constraint]), Report)
runWithHoles SourceProgram {globalNames, programLevels} base action =
  case E.runElaboration (displayName globalNames) base do
    E.nameLevels programLevels
    result <- E.recover action
    holes <- nubBy (\left right -> holeSpan left == holeSpan right) <$> (E.takeHoles >>= traverse (renderHole base render))
    names <- nubOrd <$> E.takeNames
    pure (result, Report holes names) of
    Left failure -> (Left failure, mempty)
    Right ((result, report), constraints) -> ((,constraints) <$> result, report)
  where
    render = renderTermIn base (briefName globalNames)

-- a hole's goal and its named locals, outermost first. generated locals,
-- whose names start with `#`, are omitted.
-- the text is built lazily from a snapshot of the hole solutions, so a goal
-- that is never printed, such as one in an imported module, costeth nothing.
renderHole :: Globals -> (K.Context -> [String] -> Term -> String) -> E.HoleSite -> Elaboration Hole
renderHole base render E.HoleSite {..} = do
  resolve <- E.resolver
  let depthNow = length holeNames
      -- a pattern variable is a named alias of an unnamed field local.
      aliases = Map.fromList [(field, name) | (Just name, N.VNeutral (N.NLocal field)) <- zip holeNames (K.contextValues holeContext)]
      names = [fromMaybe (Map.findWithDefault "_" (depthNow - position - 1) aliases) name | (position, name) <- zip [0 ..] holeNames]
      outer count = K.Context (drop count (K.contextValues holeContext)) (drop count (K.contextTypes holeContext))
      shown count value =
        let current = outer count
         in either (const "?") (render current (drop count names)) (V.quoteDisplayWith (N.openNormaliser resolve base) (depthNow - count) value)
      goal = shown 0 holeGoal
      context = [(name, shown (position + 1) (K.contextTypes holeContext !! position)) | (position, name) <- zip [0 ..] holeNames]
  pure (Hole holeSpan goal [(name, ty) | (Just name, ty) <- reverse context, take 1 name /= "#"])
