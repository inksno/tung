-- | natural-number universes with successor, maximum, and exact constraints.
module Tung.Core.Universe
  ( normaliseLevel,
    satisfiable,
    satisfy,
    Universes,
    universes,
    universeConstraints,
    hasConstraint,
    constrain,
    conflict,
    trivial,
    entails,
    entailsAll,
    instantiateConstraint,
    leastHoles,
    leastParameters,
    parameterLevel,
  )
where

import Control.Applicative ((<|>))
import Data.Foldable (asum, traverse_)
import Data.Graph (flattenSCC, stronglyConnComp)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Tung.Core.Syntax (Constraint (..), Level (..), constraintLevels, instantiateLevel, traverseConstraint, validLevel)

data Atom = Zero | Parameter Int | Meta Int
  deriving stock (Eq, Ord)

-- an edge from x to y with weight c meaneth y - x <= c.
data Edge = Edge Atom Atom Integer
  deriving stock (Eq, Ord)

normaliseLevel :: Level -> Level
normaliseLevel = atomsLevel . levelAtoms

atomsLevel :: Map.Map Atom Integer -> Level
atomsLevel = foldl1 LMax . map rebuild . Map.toAscList
  where
    rebuild (atom, offset) = iterate LSucc (base atom) !! fromInteger offset
    base = \case
      Zero -> LZero
      Parameter index -> LParam index
      Meta index -> LMeta index

-- max of variable-plus-offset atoms; natural variables dominate smaller constants.
levelAtoms :: Level -> Map.Map Atom Integer
levelAtoms level = case Map.lookup Zero atoms of
  Just constant
    | any (\(atom, offset) -> atom /= Zero && offset >= constant) (Map.toList atoms) ->
        Map.delete Zero atoms
  _ -> atoms
  where
    atoms = collect 0 level
    collect offset = \case
      LZero -> Map.singleton Zero offset
      LParam index -> Map.singleton (Parameter index) offset
      LMeta index -> Map.singleton (Meta index) offset
      LSucc inner -> collect (offset + 1) inner
      LMax left right -> Map.unionWith max (collect offset left) (collect offset right)

satisfiable :: [Constraint] -> Bool
satisfiable = isJust . satisfy

-- constraints with an assignment that satisfieth them, when one is known. a
-- new constraint that the assignment already satisfieth keepeth it, so only a
-- constraint that contradicteth the current assignment re-solveth the set.
-- the set answereth membership; the list keepeth insertion order. atoms and
-- simplified clauses grow with each constraint, since simplification is per
-- clause. a violated constraint first extendeth the last solution and its
-- edges; only when that faileth is the whole set searched again.
data Universes = Universes
  { universeConstraints :: [Constraint],
    universeKnown :: Set.Set Constraint,
    universeAtoms :: Set.Set Atom,
    universeClauses :: Set.Set [Edge],
    universeWitness :: Maybe Solution
  }

-- an assignment and the difference edges it was built on.
type Solution = (Map.Map Atom Integer, Graph)

-- difference edges by their source, so a changed vertex findeth the edges
-- it may tighten.
type Graph = Map.Map Atom [Edge]

addEdges :: [Edge] -> Graph -> Graph
addEdges edges graph = foldr (\edge@(Edge source _ _) -> Map.insertWith (++) source [edge]) graph edges

hasConstraint :: Constraint -> Universes -> Bool
hasConstraint constraint = Set.member constraint . universeKnown

universes :: [Constraint] -> Universes
universes constraints = Universes constraints (Set.fromList constraints) (constraintAtoms constraints) (Set.fromList (constraintClauses constraints)) Nothing

-- checking an initial set retaineth its witness for the following judgement.
satisfy :: [Constraint] -> Maybe Universes
satisfy constraints = resolve (universes constraints)

resolve :: Universes -> Maybe Universes
resolve current@Universes {..} = (\solution -> current {universeWitness = Just solution}) <$> solveFrom (maybe Map.empty fst universeWitness) universeAtoms (List.sortOn length (Set.toList universeClauses)) []

-- 'Nothing' when the extended set is unsatisfiable.
constrain :: Constraint -> Universes -> Maybe Universes
constrain constraint current@Universes {..}
  | Just (assignment, _) <- universeWitness, holds assignment constraint = Just added
  | Just solution <- universeWitness >>= extend = Just added {universeWitness = Just solution}
  | otherwise = resolve added
  where
    atoms = constraintAtoms [constraint]
    clauses = constraintClauses [constraint]
    added =
      current
        { universeConstraints = constraint : universeConstraints,
          universeKnown = Set.insert constraint universeKnown,
          universeAtoms = Set.union universeAtoms atoms,
          universeClauses = allClauses
        }
    allClauses = Set.union universeClauses (Set.fromList clauses)
    -- the new single edges join the last solution's edges, and every clause
    -- of several alternatives is searched from that solution.
    extend previous =
      extendSolution
        previous
        (Set.union universeAtoms atoms)
        ([Edge atom Zero 0 | atom <- Set.toList (Set.difference atoms universeAtoms), atom /= Zero] ++ concat [clause | clause@[_] <- clauses])
        (List.sortOn length [clause | clause <- Set.toList allClauses, length clause /= 1])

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
    witnessed = case satisfy constraints >>= universeWitness of
      Just (assignment, _) ->
        let base = Map.findWithDefault 0 Zero assignment
         in [Map.findWithDefault base (Parameter index) assignment - base | index <- [0 .. count - 1]]
      Nothing -> replicate count 0
    raise values = \case
      LevelBelow left right -> lift values left right
      LevelEqual left right -> lift values left right <|> lift values right left
    lift values smaller larger
      | needed <= value larger = Nothing
      | otherwise = listToMaybe [(index, needed - offset) | (Parameter index, offset) <- Map.toList (levelAtoms larger)]
      where
        value = levelValue \case
          Parameter index -> Map.findWithDefault 0 index values
          _ -> 0
        needed = value smaller

-- a level's number with each parameter at its value in the list, and every
-- other atom at zero.
parameterLevel :: [Integer] -> Level -> Integer
parameterLevel values = levelValue \case
  Parameter index | (value : _) <- drop index values -> value
  _ -> 0

-- a level's number with each atom at the value that the function giveth.
levelValue :: (Atom -> Integer) -> Level -> Integer
levelValue atomValue level = maximum [atomValue atom + offset | (atom, offset) <- Map.toList (levelAtoms level)]

-- the held constraints that no assignment meeteth together with a new one,
-- least in that removing any one leaveth the rest and the new one
-- satisfiable. junker's quickxplain halveth the candidates, so it searcheth
-- a number of times about the result's size times the logarithm of all.
conflict :: Constraint -> Universes -> [Constraint]
conflict constraint Universes {universeConstraints} = explain [constraint] True (reverse universeConstraints)
  where
    explain background added candidates
      | added && not (satisfiable background) = []
      | null candidates = []
      | [_] <- candidates = candidates
      | otherwise =
          let (front, back) = splitAt (length candidates `div` 2) candidates
              kept = explain (background ++ front) (not (null front)) back
           in explain (background ++ kept) (not (null kept)) front ++ kept

-- an atom the assignment doth not mention taketh the value of zero, which keepeth
-- every other constraint satisfied.
holds :: Map.Map Atom Integer -> Constraint -> Bool
holds assignment = \case
  LevelBelow left right -> value left <= value right
  LevelEqual left right -> value left == value right
  where
    base = Map.findWithDefault 0 Zero assignment
    value = levelValue (\atom -> Map.findWithDefault base atom assignment)

-- exact tautologies for natural levels: a variable-plus-offset atom requireth
-- the same variable at least as high on the right. a constant requireth an
-- offset at least as high, since every variable is nonnegative. an unmatched
-- variable can grow beyond every other atom, so no further case is universal.
trivial :: Constraint -> Bool
trivial = \case
  LevelBelow left right -> below left right
  LevelEqual left right -> below left right && below right left
  where
    below left right =
      let rightAtoms = levelAtoms right
       in and [maybe (atom == Zero && any (>= offset) (Map.elems rightAtoms)) (>= offset) (Map.lookup atom rightAtoms) | (atom, offset) <- Map.toList (levelAtoms left)]

entails :: [Constraint] -> Constraint -> Bool
entails assumptions conclusion = entailsAll assumptions [conclusion]

-- a declaration's obligations share the same assumptions. prepare their clauses
-- once; each conclusion addeth only its own atoms and negated edges.
entailsAll :: [Constraint] -> [Constraint] -> Bool
entailsAll assumptions = all entailed
  where
    atoms = constraintAtoms assumptions
    clauses = constraintClauses assumptions
    entailed conclusion = all proved (constraintClauses [conclusion])
      where
        allAtoms = Set.union atoms (constraintAtoms [conclusion])
        proved target =
          any (`impliesClause` target) clauses
            || isNothing (solveFrom Map.empty allAtoms clauses (map negateEdge target))
    -- a premise disjunction implieth a target when every premise alternative
    -- hath a weaker target edge. uncovered clauses still use the exact solver.
    impliesClause premise target = all (\edge -> any (weaker edge) target) premise
    weaker (Edge source target weight) (Edge source' target' weight') =
      source == source' && target == target' && weight <= weight'
    -- integer strictness reverseth the edge and subtracteth one from its bound.
    negateEdge (Edge source target weight) = Edge target source (-weight - 1)

constraintAtoms :: [Constraint] -> Set.Set Atom
constraintAtoms constraints = Set.fromList (Zero : concatMap atoms constraints)
  where
    atoms constraint = concatMap (Map.keys . levelAtoms) (constraintLevels constraint)

-- max(left) <= max(right) holdeth iff each left atom is below some right atom.
-- each clause chooseth one difference edge; no finite bound on universes is assumed.
constraintClauses :: [Constraint] -> [[Edge]]
constraintClauses = simplifyClauses . concatMap clauses
  where
    clauses = \case
      LevelBelow left right -> below left right
      LevelEqual left right -> below left right ++ below right left
    below left right =
      [ [Edge rightAtom leftAtom (rightOffset - leftOffset) | (rightAtom, rightOffset) <- Map.toList (levelAtoms right)]
      | (leftAtom, leftOffset) <- Map.toList (levelAtoms left)
      ]

-- a self-edge is either a tautology or an impossible alternative. an empty
-- clause stayeth empty, since no choice can satisfy it.
simplifyClauses :: [[Edge]] -> [[Edge]]
simplifyClauses = List.sortOn length . Set.toList . Set.fromList . mapMaybe simplify
  where
    simplify edges
      | any tautology edges = Nothing
      | otherwise = Just (Set.toList (Set.fromList [edge | edge@(Edge source target _) <- edges, source /= target]))
    tautology (Edge source target weight) = source == target && weight >= 0

-- single-edge clauses are fixed first. branch on a shortest violated clause;
-- unchosen clauses stay available, since a later solution may invalidate one
-- that holdeth now. every alternative is still tried on failure. a seed only
-- starteth the search nearer a solution; feasibility doth not depend on it.
solveFrom :: Map.Map Atom Integer -> Set.Set Atom -> [[Edge]] -> [Edge] -> Maybe Solution
solveFrom seed atoms clauses initial =
  extendSolution (seed, Map.empty) atoms (initial ++ [Edge atom Zero 0 | atom <- Set.toList atoms, atom /= Zero] ++ concat units) choices
  where
    (units, choices) = List.partition ((== 1) . length) clauses

extendSolution :: Solution -> Set.Set Atom -> [Edge] -> [[Edge]] -> Maybe Solution
extendSolution (seed, graph) atoms new choices = do
  let extended = addEdges new graph
  solution <- potentials (Map.union (Map.restrictKeys seed atoms) (Map.fromSet (const 0) atoms)) extended new
  search solution extended choices

-- branch on the first violated clause; a clause no alternative can satisfy
-- endeth the branch.
search :: Map.Map Atom Integer -> Graph -> [[Edge]] -> Maybe Solution
search solution graph remaining =
  case span (any (satisfied solution)) remaining of
    (_, []) -> Just (solution, graph)
    (before, alternatives : after)
      | any impossible remaining -> Nothing
      | otherwise -> asum (map (extend (before ++ after)) alternatives)
  where
    impossible alternatives =
      not (any (satisfied solution) alternatives)
        && all (isNothing . added) alternatives
    added edge = potentials solution (addEdges [edge] graph) [edge]
    extend rest edge = added edge >>= \next -> search next (addEdges [edge] graph) rest
    satisfied assignment (Edge source target weight) =
      Map.findWithDefault 0 target assignment <= Map.findWithDefault 0 source assignment + weight

-- bellman-ford starteth with finite distances for every vertex: zero for the
-- initial graph, or its existing solution when adding an edge. each seed is
-- equivalent to weighted edges from a fresh source. a change on the nth pass
-- proveth a negative cycle; integer weights give integral solutions. the
-- initial distances satisfy every edge of the graph but the pending ones, so
-- those are relaxed first; then only the edges leaving a vertex that last
-- changed can tighten, as in yen's refinement.
potentials :: Map.Map Atom Integer -> Graph -> [Edge] -> Maybe (Map.Map Atom Integer)
potentials initial graph = passes (Map.size initial + 1) initial
  where
    passes 0 _ _ = Nothing
    passes count distances pending =
      let (next, changed) = List.foldl' relax (distances, Set.empty) pending
       in if Set.null changed
            then Just next
            else passes (count - 1) next (concatMap (\atom -> Map.findWithDefault [] atom graph) (Set.toList changed))
    relax (distances, changed) (Edge source target weight) =
      let candidate = Map.findWithDefault 0 source distances + weight
       in if candidate < Map.findWithDefault 0 target distances
            then (Map.insert target candidate distances, Set.insert target changed)
            else (distances, changed)

-- the least value of each candidate hole, as a level over the other atoms. a
-- clause with a candidate on its right must be a lower bound of it alone, as
-- `a + 1 <= ?u`; any other right occurrence keepeth the hole out. every other
-- clause hath the candidates only on its left, where a smaller value still
-- satisfieth it. substitution therefore projecteth a satisfiable set onto the
-- remaining atoms, and a hole without a lower bound becometh zero.
leastHoles :: Set.Set Int -> [Constraint] -> Map.Map Int Level
leastHoles candidates constraints = Map.map rebuild (List.foldl' assign Map.empty components)
  where
    clauses = [clause | constraint <- constraints, clause <- split constraint, not (tautology clause)]
    split = \case
      LevelBelow left right -> below left right
      LevelEqual left right -> below left right ++ below right left
    below left right = [(atom, offset, levelAtoms right) | (atom, offset) <- Map.toList (levelAtoms left)]
    tautology (atom, offset, right) = maybe (atom == Zero && any (>= offset) (Map.elems right)) (>= offset) (Map.lookup atom right)
    -- 'Nothing' marketh a hole that may not be lowered.
    bounds = Map.fromListWith (liftA2 (++)) (concatMap classify clauses)
    classify (atom, offset, right) = case Map.toList right of
      [(Meta hole, shift)]
        | atom == Zero -> [(hole, Just [(Zero, max 0 (offset - shift))])]
        | offset >= shift -> [(hole, Just [(atom, offset - shift)])]
      _ -> [(hole, Nothing) | Meta hole <- Map.keys right]
    lowered = Map.fromList [(hole, lowers) | hole <- Set.toList candidates, Just lowers <- [Map.findWithDefault (Just []) hole bounds]]
    -- a component's lower bounds come after it in this order. a cycle of
    -- lower bounds is zero-weight in a satisfiable set, so its holes are equal.
    components = stronglyConnComp [(hole, hole, [other | (Meta other, _) <- lowers, Map.member other lowered]) | (hole, lowers) <- Map.toList lowered]
    assign known component =
      let members = flattenSCC component
          inside = Set.fromList (map Meta members)
          value = Map.unionsWith max (Map.singleton Zero 0 : [Map.map (+ offset) (atomValue known atom) | hole <- members, (atom, offset) <- lowered Map.! hole, Set.notMember atom inside])
       in List.foldl' (\current hole -> Map.insert hole value current) known members
    atomValue known = \case
      Meta hole | Just value <- Map.lookup hole known -> value
      atom -> Map.singleton atom 0
    -- a lower bound may dominate the zero every value starteth from.
    rebuild = normaliseLevel . atomsLevel

-- the arguments are checked and indexed once per partial application.
instantiateConstraint :: [Level] -> Constraint -> Either String Constraint
instantiateConstraint arguments = \constraint -> checked >> traverseConstraint (fmap normaliseLevel . instantiate) constraint
  where
    checked = traverse_ (validLevel Nothing True) arguments
    instantiate = instantiateLevel arguments
