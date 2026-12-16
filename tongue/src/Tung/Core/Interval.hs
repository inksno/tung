-- | the interval of cartesian cubical type theory. its points are zero, one,
-- and variables, with no operations on them. a face is a conjunction of
-- equations between points, kept solved as the substitution that maketh
-- them hold, so equal faces are equal values.
module Tung.Core.Interval
  ( Point (..),
    Face,
    solve,
    isTrue,
    equations,
    meet,
    substitution,
    Substitution,
    point,
    substitute,
    mentions,
  )
where

import Control.Monad (foldM)
import Data.Map.Strict qualified as Map

-- a variable is its stable level. the order putteth the endpoints first.
data Point = Zero | One | Variable Int
  deriving stock (Eq, Ord, Show)

-- each variable that the face equateth with a lesser point, mapped to the
-- least point of its class: an endpoint if the class hath one, else its
-- least variable.
newtype Face = Face (Map.Map Int Point)
  deriving stock (Eq, Ord, Show)

-- the face where the equations hold, or nothing where they cannot, as
-- where zero is one.
solve :: [(Point, Point)] -> Maybe Face
solve written = do
  parents <- foldM union Map.empty written
  pure (Face (Map.fromList [(level, find parents (Variable level)) | Variable level <- Map.keys parents]))
  where
    find parents point = maybe point (find parents) (Map.lookup point parents)
    union parents (left, right)
      | leftRoot == rightRoot = Just parents
      | Variable _ <- larger = Just (Map.insert larger smaller parents)
      | otherwise = Nothing
      where
        leftRoot = find parents left
        rightRoot = find parents right
        smaller = min leftRoot rightRoot
        larger = max leftRoot rightRoot

-- a face that holdeth everywhere equateth nothing.
isTrue :: Face -> Bool
isTrue (Face classes) = Map.null classes

-- the face's equations, in a fixed order.
equations :: Face -> [(Point, Point)]
equations (Face classes) = [(Variable level, point) | (level, point) <- Map.toList classes]

meet :: Face -> Face -> Maybe Face
meet left right = solve (equations left ++ equations right)

substitution :: Face -> Map.Map Int Point
substitution (Face classes) = classes

-- interval variables, by level, replaced by points.
type Substitution = Map.Map Int Point

-- a point under a substitution.
point :: Substitution -> Point -> Point
point replaced = \case
  Variable level -> Map.findWithDefault (Variable level) level replaced
  other -> other

-- a face under a substitution, or nothing where it can no longer hold.
substitute :: Substitution -> Face -> Maybe Face
substitute replaced face = solve [(point replaced left, point replaced right) | (left, right) <- equations face]

-- whether a face nameth a variable.
mentions :: Int -> Face -> Bool
mentions level face = Variable level `elem` concat [[left, right] | (left, right) <- equations face]
