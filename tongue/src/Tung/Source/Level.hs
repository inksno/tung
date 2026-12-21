-- | universe display and conflict-explanation helpers for source elaboration
-- and diagnostics. none of these enter kernel checking.
module Tung.Source.Level
  ( leastParameters,
    parameterLevel,
    conflict,
    universeLeast,
    universeConflict,
  )
where

import Control.Applicative ((<|>))
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Tung.Core.Syntax (Constraint (..), Level (..))
import Tung.Core.Universe qualified as U

-- each of `count` universe parameters at the least natural number the
-- constraints allow, for display. every parameter starteth at zero and a
-- violated constraint raiseth the first parameter of its larger side just
-- enough; a constraint whose larger side is a maximum may thus raise a
-- parameter that another choice would have left lower. if raising doth not
-- settle, the solver's own satisfying assignment is shown instead.
leastParameters :: Int -> [Constraint] -> [Integer]
leastParameters count constraints = settle (1000 :: Int) (Map.fromList [(index, 0) | index <- [0 .. count - 1]])
  where
    settle fuel values = case mapMaybe (raise values) constraints of
      [] -> Map.elems values
      (index, value) : _
        | fuel > 0 -> settle (fuel - 1) (Map.insert index value values)
        | otherwise -> witnessed
    witnessed = case U.satisfy constraints >>= U.universeAssignment of
      Just assignment ->
        let base = Map.findWithDefault 0 U.Zero assignment
         in [Map.findWithDefault base (U.Parameter index) assignment - base | index <- [0 .. count - 1]]
      Nothing -> replicate count 0
    raise values = \case
      LevelBelow left right -> lift values left right
      LevelEqual left right -> lift values left right <|> lift values right left
    lift values smaller larger
      | needed <= value larger = Nothing
      | otherwise = listToMaybe [(index, needed - offset) | (U.Parameter index, offset) <- Map.toList (U.levelAtoms larger)]
      where
        value = U.levelValue \case
          U.Parameter index -> Map.findWithDefault 0 index values
          _ -> 0
        needed = value smaller

-- a level's number with each parameter at its value in the list, and every
-- other atom at zero.
parameterLevel :: [Integer] -> Level -> Integer
parameterLevel values = U.levelValue \case
  U.Parameter index | (value : _) <- drop index values -> value
  _ -> 0

-- the held constraints that no assignment meeteth together with a new one,
-- least in that removing any one leaveth the rest and the new one
-- satisfiable. junker's quickxplain halveth the candidates, so it searcheth
-- a number of times about the result's size times the logarithm of all.
conflict :: Constraint -> U.Universes -> [Constraint]
conflict constraint U.Universes {U.universeConstraints} = explain [constraint] True (reverse universeConstraints)
  where
    explain background added candidates
      | added && not (U.satisfiable background) = []
      | null candidates = []
      | [_] <- candidates = candidates
      | otherwise =
          let (front, back) = splitAt (length candidates `div` 2) candidates
              kept = explain (background ++ front) (not (null front)) back
           in explain (background ++ kept) (not (null kept)) front ++ kept

-- each universe parameter at the least level the constraints allow, for display.
universeLeast :: Int -> [Constraint] -> [Integer]
universeLeast = leastParameters

-- the least of the held constraints that conflict with a new one.
universeConflict :: [Constraint] -> Constraint -> [Constraint]
universeConflict held constraint = conflict constraint (U.universes held)
