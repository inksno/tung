-- | pattern matrices and total recursion lower to dependent eliminators. this
-- module lowereth structural and course-of-values recursion and re-exporteth
-- the match api from `Pattern.Match`. general expressions are delegated to the
-- checking operations of the supplied `ExpressionChecker`, which carrieth the
-- environment and names its callbacks were built from. `Pattern.Common`
-- holdeth the shared binder and memo helpers, breaking the cycle between
-- matching and recursion. `tongue/dependent.md` owneth the algorithms.
module Tung.Source.Pattern
  ( ExpressionChecker (..),
    constructorBinder,
    constructorNamed,
    checkCases,
    checkMatch,
    elaborateRecursive,
    MutualLet (..),
    elaborateMutual,
    recursiveCall,
  )
where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Bifunctor (second)
import Data.Foldable (foldlM, foldrM)
import Data.Functor ((<&>))
import Data.List (elemIndex, nub, partition)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust, listToMaybe)
import Tung.Core.Check qualified as K
import Tung.Core.Host (effectInputs)
import Tung.Core.Host qualified as H
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (Lambda, Literal)
import Tung.Core.Syntax qualified as Core
import Tung.Identity (SymbolId (..), inducedFamily, inductionSymbol)
import Tung.Source.Environment (globals)
import Tung.Source.Pattern.Common
import Tung.Source.Pattern.Index (columnValue, constructorValue, contextType, indexBindings, indexPattern, patternLeaves, unifiedMotive)
import Tung.Source.Pattern.Match
import Tung.Source.Scope
import Tung.Source.Syntax
import Tung.Source.Unify qualified as E
import Tung.Token (SourceSpan)

type Elaboration = E.Elaboration

gatherClauses :: ExpressionChecker -> Scope -> N.Value -> Expression -> Elaboration Clauses
gatherClauses checker@ExpressionChecker {checkerEnvironment = environment, checkerNames = names} start annotation body = go start annotation body [] []
  where
    go scope ty source inputs columnNames =
      E.force ty >>= \case
        N.VPi plicity domain codomain
          | Lambda (Binder {..} : rest) inner <- source,
            binderPlicity == plicity -> do
              forM_ binderAnnotation \annotation -> do
                written <- annotationType checker scope annotation
                E.unify (scopeContext scope) written domain
              bind plicity binderName domain codomain (Lambda rest inner) [maybe Wildcard Name binderName | plicity == Explicit]
          | Lambda [] inner <- source -> go scope ty inner inputs columnNames
          -- an unwritten implicit input belongeth to a following lambda or case
          -- function. a match keepeth the rest of the type as its result.
          | plicity == Implicit,
            bindsInputs source ->
              bind Implicit Nothing domain codomain source []
          | Cases rows <- source,
            rowArity rows > 0 ->
              casesColumns rows
        resultType -> finish resultType
      where
        bindsInputs = \case
          Lambda _ _ -> True
          Cases _ -> True
          _ -> False
        bind plicity name domain codomain next newColumns = do
          let level = depth scope
          (current, resultType) <- bindDomain scope name domain codomain
          go current resultType next ((level, plicity, domain) : inputs) (newColumns ++ columnNames)
        casesColumns rows = do
          (current, added, resultType) <- bindCaseInputs scope (rowArity rows) ty
          resolved <- matchRows environment names [Row (reverse columnNames ++ rowPatterns) rowBody | Row {..} <- rows]
          pure (Clauses current (reverse inputs ++ added) resultType resolved resolved [])
        finish resultType = do
          let columns = reverse columnNames
              unwrap = \case
                Lambda [] inner -> unwrap inner
                other -> other
          (rows, writtenRows, aliases) <- case unwrap source of
            Match scrutinees matchRows'
              | Just positions <- traverse (scrutineeColumn columns) scrutinees -> do
                  requireRowArity matchRows'
                  requireMatchArity scrutinees matchRows'
                  resolved <- matchRows environment names matchRows'
                  defaults <- traverse (resolvePattern environment names) columns
                  projected <- projectRows environment [[index | (index, input) <- zip [0 ..] positions, input == position] | position <- [0 .. length columns - 1]] defaults resolved
                  pure
                    ( projected,
                      resolved,
                      [(position, input) | position <- nub positions, Name input <- [columns !! position]]
                    )
            other -> do
              resolved <- matchRows environment names [Row columns other]
              pure (resolved, resolved, [])
          pure (Clauses scope (reverse inputs) resultType rows writtenRows aliases)
    scrutineeColumn columnNames = \case
      Name name | name /= "_" -> elemIndex (Name name) columnNames
      _ -> Nothing

-- `let f:annotation ^ body` whose body nameth `f`. the recursion is compiled
-- to the eliminator of one structurally decreasing input.
elaborateRecursive :: ExpressionChecker -> Scope -> String -> N.Value -> Expression -> Elaboration Term
elaborateRecursive checker@ExpressionChecker {checkerEnvironment = environment} start name annotation body = do
  clauses@Clauses {..} <- gatherClauses checker start annotation body
  let rows = aliasedRows clauses
      explicitInputs = clauseExplicit clauses
      scope = clauseScope
  loops <- isEffectful scope clauseResult
  candidates <- structuralInputs environment clauses
  let -- candidate checking useth the same local bindings and induction evidence
      -- as expression checking. failed trials cannot influence later choices.
      compile deep (position, indexPatterns) = do
        Structure {..} <- structureOf environment clauses position indexPatterns
        let indexLevels = concatMap patternLeaves indexPatterns
            split@Split {splitEliminator} = structureSplit
            quantified = structureQuantified
            -- an explicit index input is no column: the structural input
            -- determineth it, and each branch nameth its refined value.
            dropped = [inputPosition | (inputPosition, (level, _)) <- zip [0 ..] explicitInputs, level `elem` indexLevels]
            columnOf level = length [() | (other, Explicit, _) <- clauseInputs, other < level, other `notElem` indexLevels]
        (motive, memo) <-
          if deep
            then do
              root <- maybe (E.failure "missing structural family") pure (inducedFamily splitEliminator)
              motives <- memoisedMotives environment scope split [(root, [structureMotive])]
              (motive, _) <- maybe (E.failure "missing structural motive") pure (lookup root motives)
              pure (motive, Just (Memo root name [] (map (second snd) motives) []))
            else pure (structureMotive, Nothing)
        forM_ rows \row -> forM_ dropped \inputPosition -> case unnamed (matchPatterns row !! inputPosition) of
          (_, PVariable _) -> pure ()
          _ -> E.failure "an index input of the structural input must be matched by a variable"
        let columns = [Column level ty Nothing | (level, ty) <- explicitInputs, level `notElem` indexLevels]
            structuralColumn = columnOf structureLevel
            keptRows = [row {matchPatterns = [pattern | (inputPosition, pattern) <- zip [0 ..] (matchPatterns row), inputPosition `notElem` dropped]} | row <- rows]
            recursion = Recursion name Nothing structureRoles indexPatterns [(columnOf level, plicity) | (level, plicity) <- quantified] [] memo loops
            enter current hypotheses = current {scopeRecursions = recursion {recursionHypotheses = hypotheses} : scopeRecursions current}
        (split, used) <- splitColumn checker scope columns keptRows clauseResult structuralColumn (Just (motive, memo, enter))
        requireUsed clauseWrittenRows used
        let result = if deep then Field 1 split else split
            applied = applyArguments result [(plicity, localTerm scope level) | (level, plicity) <- quantified]
        appliedType <- inferCore scope applied
        E.unify (scopeContext scope) appliedType clauseResult
        wrapInputs clauseInputs applied
  firstSuccess (recursionFailure loops ("'" ++ name ++ "' needs a structurally decreasing input")) (compile <$> [False, True] <*> candidates)

-- whether a type endeth in an effect after its inputs.
isEffectful :: Scope -> N.Value -> Elaboration Bool
isEffectful scope ty = isJust <$> E.normalised \normal -> effectInputs normal (depth scope) ty

-- the first attempt that checketh, or the first one's failure.
firstSuccess :: Elaboration a -> [Elaboration a] -> Elaboration a
firstSuccess none = go Nothing
  where
    go previous [] = maybe none E.raise previous
    go previous (attempt : rest) =
      E.trial attempt >>= \case
        Right (result, commit) -> commit >> pure result
        Left failure -> go (previous <|> Just failure) rest

clauseExplicit :: Clauses -> [(Int, N.Value)]
clauseExplicit Clauses {clauseInputs} = [(level, ty) | (level, Explicit, ty) <- clauseInputs]

-- an input a `match` nameth is rebound in each row to the value there.
aliasedRows :: Clauses -> [MatchRow]
aliasedRows Clauses {clauseRows, clauseAliases} =
  [row {matchPatterns = [maybe pattern (`PNamed` pattern) (lookup position clauseAliases) | (position, pattern) <- zip [0 ..] (matchPatterns row)]} | row <- clauseRows]

-- the explicit inputs recursion may descend on, by position, each with its
-- index patterns. these have distinct leaf inputs, bound before the structural
-- input and unused by parameters. their shape stayeth part of the function's
-- domain even when induction abstracteth the whole index.
--
-- inputs the first row matcheth come first: the case tree then splitteth
-- where the definition's first row sayeth, as `m, 0 ^ m` maketh `x ∸ 0`
-- reduce to `x` for any `x`, and a failure nameth the matched input.
structuralInputs :: K.Environment -> Clauses -> Elaboration [(Int, [IndexPattern])]
structuralInputs environment clauses@Clauses {..} = do
  indexed <- forM (zip [0 ..] (clauseExplicit clauses)) \(position, (structuralLevel, ty)) ->
    familyOf environment ty >>= \case
      Just Split {splitIndices, splitParameters} -> do
        patterns <- traverse (indexPattern environment) splitIndices
        parameterLevels <- concat <$> traverse (mentionedAmong clauseScope (concatMap patternLeaves (catMaybes patterns))) splitParameters
        pure case sequence patterns of
          Just patterns
            | let leaves = concatMap patternLeaves patterns,
              length (nub leaves) == length leaves,
              all (\level -> level < structuralLevel && level `notElem` parameterLevels && level `elem` [input | (input, _, _) <- clauseInputs]) leaves ->
                Just (position, patterns)
          _ -> Nothing
      Nothing -> pure Nothing
  let (first, rest) = partition ((`elem` demanded) . fst) (catMaybes indexed)
  pure (first ++ rest)
  where
    demanded = [position | row <- take 1 clauseRows, (position, pattern) <- zip [0 ..] (matchPatterns row), refutable (snd (unnamed pattern))]

-- how a definition's inputs serve recursion on one of them.
data Structure = Structure
  { structureLevel :: Int,
    structureSplit :: Split,
    structureIndices :: [IndexPattern],
    -- the role of each explicit input.
    structureRoles :: [Role],
    -- inputs every call passeth on unchanged: implicit ones before the
    -- structural input, and those its type nameth.
    structureFixed :: [Int],
    -- inputs the motive bindeth after the matched value.
    structureQuantified :: [(Int, Plicity)],
    -- `[indices; x: T indices; quantified inputs; result]`.
    structureMotive :: Term
  }

structureOf :: K.Environment -> Clauses -> Int -> [IndexPattern] -> Elaboration Structure
structureOf environment clauses@Clauses {..} position indexPatterns = do
  let (structuralLevel, structuralType) = clauseExplicit clauses !! position
      scope = clauseScope
  when (any (\(level, plicity, _) -> plicity == Implicit && level > structuralLevel) clauseInputs) (E.failure "implicit inputs after the structural input are not supported")
  split@Split {..} <- columnFamily environment structuralType
  -- a family is inert, so its application nameth the locals its
  -- parameters and indices name.
  dependencies <- concat <$> traverse (mentionedAmong scope [level | (level, _, _) <- clauseInputs]) (splitParameters ++ splitIndices)
  let indexLevels = concatMap patternLeaves indexPatterns
      fixed level plicity = level < structuralLevel && level `notElem` indexLevels && (plicity == Implicit || level `elem` dependencies)
      role level
        | level == structuralLevel = Structural
        | level `elem` indexLevels = Index level
        | fixed level Explicit = Fixed level
        | otherwise = Quantified
      quantified = [(level, plicity) | (level, plicity, _) <- clauseInputs, level /= structuralLevel, level `notElem` indexLevels, not (fixed level plicity)]
  -- matching and recursion share index abstraction and the quantified
  -- input telescope; no second annotation walk is needed.
  levels <- E.freshUniverses splitEliminator
  parameters <- traverse (quoteFolded scope) splitParameters
  motive <- unifiedMotive environment scope structuralLevel split levels parameters indexPatterns (map fst quantified) clauseResult
  pure (Structure structuralLevel split indexPatterns (map (role . fst) (clauseExplicit clauses)) [level | (level, plicity, _) <- clauseInputs, fixed level plicity] quantified motive)

-- | one of several lets that call each other: where it standeth, its
-- identity, its type, and its body.
data MutualLet = MutualLet
  { mutualSpan :: Maybe SourceSpan,
    mutualSymbol :: SymbolId,
    mutualType :: N.Value,
    mutualBody :: Expression
  }

-- a member once its structural input is chosen, with its place among the
-- results at its target.
data Member = Member
  { memberLet :: MutualLet,
    memberClauses :: Clauses,
    memberStructure :: Structure,
    memberTarget :: SymbolId,
    memberPath :: [Int]
  }

-- closed top-level lets that call each other, each recurring over a target of
-- one joint eliminator: a family, its mutual peers, or a container it nesteth
-- in. each target's motive paireth `Below` with the results of every member
-- there. a member's body becometh a step
-- `[inputs; Below at its structural input; result]`, checked once, in which a
-- descendant's tuple answereth a call of any member. the joint eliminator
-- then runneth every step in its methods, so no fixpoint entereth the kernel.
elaborateMutual :: ExpressionChecker -> [MutualLet] -> Elaboration [Term]
elaborateMutual checker@ExpressionChecker {checkerEnvironment = environment} lets = do
  gathered <- forM lets \given@MutualLet {..} -> maybe id E.located mutualSpan do
    clauses@Clauses {..} <- gatherClauses checker emptyScope mutualType mutualBody
    loops <- isEffectful clauseScope clauseResult
    candidates <- structuralInputs environment clauses
    let plain = filter (all (\case IndexVariable _ -> True; IndexConstructor _ _ -> False) . snd) candidates
    when (null candidates) (recursionFailure loops ("'" ++ symbolName mutualSymbol ++ "' needs a structurally decreasing input"))
    when (null plain) (E.failure ("'" ++ symbolName mutualSymbol ++ "' is called by a let it calleth, so each index of its structural input must be an input"))
    pure (given, clauses, plain)
  firstSuccess (E.failure "missing structural inputs") $
    forM gathered (\(given, clauses, candidates) -> [(given, clauses, candidate) | candidate <- candidates]) <&> \chosen -> do
      structures <- forM chosen \(given, clauses, (position, patterns)) -> (given,clauses,) <$> structureOf environment clauses position patterns
      (root, members) <- jointMembers structures
      steps <- traverse (step root members) members
      traverse (finish root (zip members steps)) members
  where
    names = [symbolName mutualSymbol | MutualLet {mutualSymbol} <- lets]
    -- the first member's family whose eliminator reacheth every member's.
    jointMembers structures = do
      let fixedCounts = [length (structureFixed structure) | (_, _, structure) <- structures]
      unless (all (== head' fixedCounts) fixedCounts) (E.failure (sharing "take the same implicit inputs, and the same inputs their structural types name"))
      found <- forM structures \(_, clauses, structure) -> do
        targets <- groupTargets environment (splitInfo (structureSplit structure)) (splitEliminator (structureSplit structure))
        -- a record of every descendant is not built along a path.
        when (any ((> 0) . pathDimension (globals environment) . fst) (concatMap (inductiveConstructorInfo . snd) targets)) $
          E.failure (sharing "recur over types without path constructors")
        places <- traverse (placeAmong (clauses, structure) targets) structures
        pure ((clauses, structure), sequence places)
      case [(root, places) | (root, Just places) <- found] of
        [] -> E.failure (sharing "recur over one type, mutual types, or a type and what containeth it")
        (root, places) : _ -> do
          let pathAt index = [1 | _ <- earlier] ++ [0 | not (null later)]
                where
                  target = places !! index
                  earlier = filter (== target) (take index places)
                  later = filter (== target) (drop (index + 1) places)
          pure (root, [Member given clauses structure target (pathAt index) | (index, ((given, clauses, structure), target)) <- zip [0 ..] (zip structures places)])
    head' = fromMaybe 0 . listToMaybe
    sharing what = "'" ++ foldr1 (\name rest -> name ++ "', '" ++ rest) names ++ "' call each other, so they must " ++ what
    -- the target whose type at the root's parameters is the member's.
    placeAmong (rootClauses, rootStructure) targets (_, clauses, structure) = do
      let scope = clauseScope clauses
          memberType = contextType scope (structureLevel structure)
          Split {splitInfo, splitIndices, splitEliminator} = structureSplit structure
          Split {splitLevels, splitParameters} = structureSplit rootStructure
          direct = [target | (target, _) <- targets, Just target == inducedFamily splitEliminator]
      parameters <- traverse (across (clauseScope rootClauses, structureFixed rootStructure) (scope, structureFixed structure)) splitParameters
      parameterTerms <- traverse (quoteFolded scope) parameters
      indices <- traverse (quoteFolded scope) splitIndices
      let attempt target = E.trial do
            let plicities = foldMap (map fst . fst . termTelescope . definitionType) (Map.lookup target (globals environment))
            written <- eval scope (applyArguments (Global target splitLevels) (zip plicities (parameterTerms ++ indices)))
            E.unify (scopeContext scope) written memberType
          search [] = pure Nothing
          search (target : rest) =
            attempt target >>= \case
              Right (_, commit) -> Just target <$ commit
              Left _ -> search rest
      search (direct ++ [target | (target, info) <- targets, null direct, inductiveIndexPlicities info == inductiveIndexPlicities splitInfo])
    -- a value over one member's fixed inputs, over another's.
    across (source, own) (scope, fixed) value = do
      term <- quoteFolded source value
      let replace level = maybe (columnValue scope level) (\place -> columnValue scope (fixed !! place)) (elemIndex level own)
      unless (all (`elem` own) (mentionedLevels source term)) (E.failure (sharing "fix the same inputs before their structural ones"))
      E.evaluate (K.Context (map replace (reverse [0 .. depth source - 1])) (K.contextTypes (scopeContext source))) term
    -- the joint family over a scope's own fixed inputs, and each target's
    -- motive there.
    joint (rootClauses, rootStructure) members scope fixed = do
      let split = structureSplit rootStructure
      parameters <- traverse (across (clauseScope rootClauses, structureFixed rootStructure) (scope, fixed)) (splitParameters split)
      motives <- forM members \Member {..} -> do
        value <- eval (clauseScope memberClauses) (structureMotive memberStructure) >>= across (clauseScope memberClauses, structureFixed memberStructure) (scope, fixed)
        (memberTarget,) <$> quoteFolded scope value
      let here = split {splitParameters = parameters}
          targets = nub (map fst motives)
      (here,) <$> memoisedMotives environment scope here [(target, [motive | (other, motive) <- motives, other == target]) | target <- targets]
    memoOf motives Member {memberTarget, memberPath} = Memo memberTarget (concat (take 1 names)) memberPath (map (second snd) motives)
    step root members own@Member {..} = maybe id E.located (mutualSpan memberLet) do
      let Clauses {..} = memberClauses
          fixed = structureFixed memberStructure
          scope = clauseScope
          structural = structureLevel memberStructure
      -- the members' fixed inputs are one telescope.
      let telescope = [(source, structureFixed structure) | Member {memberClauses = Clauses {clauseScope = source}, memberStructure = structure} <- take 1 members]
      forM_ telescope \(source, theirs) -> forM_ (zip theirs fixed) \(outer, mine) -> do
        expected <- across (source, theirs) (scope, fixed) (contextType source outer)
        E.unify (scopeContext scope) (contextType scope mine) expected
      (_, motives) <- joint root members scope fixed
      loops <- isEffectful scope clauseResult
      let recordLevel = depth scope
          evidence = Evidence memberTarget recordLevel [] False
          value = columnValue scope structural
          recursion member@Member {memberLet = MutualLet {mutualSymbol}, memberStructure = structure} =
            Recursion (symbolName mutualSymbol) (Just mutualSymbol) (map (localRole (structureFixed structure)) (structureRoles structure)) (structureIndices structure) [] [] (Just (memoOf motives member [(value, evidence)])) loops
          -- a name for an index input is bound before the split, which then
          -- refineth it with the row's other bindings.
          leaves = concatMap patternLeaves (structureIndices memberStructure)
          indexNames row = foldl bindIndex row [(position, level, ty) | (position, (level, ty)) <- zip [0 ..] (clauseExplicit memberClauses), level `elem` leaves]
          bindIndex row (position, level, ty) = case unnamed (matchPatterns row !! position) of
            (aliases, PVariable name) ->
              row
                { matchPatterns = [if other == position then PVariable Nothing else pattern | (other, pattern) <- zip [0 ..] (matchPatterns row)],
                  matchBindings = matchBindings row ++ [(bound, columnValue scope level, ty) | bound <- aliases ++ maybe [] pure name]
                }
            _ -> row
          localRole theirs = \case
            Fixed level | Just place <- elemIndex level theirs -> Fixed (fixed !! place)
            role -> role
      below <- recordType scope (memoOf motives own []) evidence value >>= eval scope
      let entered = (extend scope Nothing below) {scopeRecursions = map recursion members}
      (term, used) <- compileMatch checker entered [Column level ty Nothing | (level, ty) <- clauseExplicit memberClauses] (map indexNames (aliasedRows memberClauses)) clauseResult
      requireUsed clauseWrittenRows used
      wrapInputs (clauseInputs ++ [(recordLevel, Explicit, below)]) term
    finish root steps Member {..} = do
      let Clauses {..} = memberClauses
          scope = clauseScope
          fixed = structureFixed memberStructure
      (split, motives) <- joint root (map fst steps) scope fixed
      targets <- groupTargets environment (splitInfo split) (splitEliminator split)
      levels <- E.freshUniverses (splitEliminator split)
      parameters <- traverse (quoteFolded scope) (splitParameters split)
      let prefix = foldl (Apply Implicit) (Global (inductionSymbol memberTarget) levels) parameters
          supply partial term = fst <$> applyInput "invalid inductive motive type" scope partial \_ -> pure (term, ())
      prefixType <- inferCore scope prefix
      withMotives <- foldM supply (prefix, prefixType) [motive | (_, (motive, _)) <- motives]
      (applied, _) <-
        foldM
          ( \partial (target, (constructor, fields)) ->
              fst <$> applyInput "invalid eliminator method type" scope partial \methodType -> (,()) <$> method fixed scope [entry | entry@(Member {memberTarget = other}, _) <- steps, other == target] constructor scope methodType fields [] []
          )
          withMotives
          [(target, entry) | (target, info) <- targets, entry <- inductiveConstructorInfo info]
      let own = localTerm scope (structureLevel memberStructure)
          indices = zip (inductiveIndexPlicities (splitInfo (structureSplit memberStructure))) [localTerm scope leaf | IndexVariable leaf <- structureIndices memberStructure]
          record = applyArguments applied (indices ++ [(Explicit, own)])
          result = foldl (flip Field) (Field 1 record) memberPath
          called = applyArguments result [(plicity, localTerm scope level) | (level, plicity) <- structureQuantified memberStructure]
      calledType <- inferCore scope called
      E.unify (scopeContext scope) calledType clauseResult
      wrapInputs clauseInputs called
    -- a method's fields and records, then the tuple of its children's records
    -- and each step's result at the rebuilt value.
    method fixed outer steps constructor current ty (field : rest) fieldLevels hypotheses = do
      (fieldLevel, hypothesis, inner, next, wrap) <- methodField current ty field
      wrap <$> method fixed outer steps constructor inner next rest (fieldLevels ++ [(fieldPlicity field, fieldLevel)]) (hypotheses ++ foldMap pure hypothesis)
    method fixed _ steps constructor current ty [] fieldLevels hypotheses =
      memoResult current ty hypotheses \resultsType below -> results resultsType below steps
      where
        results _ _ [] = pure (Global H.onlySymbol [LZero])
        results resultType below [(member, term)] = result member term below resultType
        results resultsType below ((member, term) : rest) = do
          (firstLevel, restLevel, firstType, restType) <- pairFields resultsType
          first <- result member term below firstType
          others <- results restType below rest
          pairOf current firstLevel restLevel firstType restType first others
        result Member {..} term below resultType = do
          let split = structureSplit memberStructure
          parameters <- traverse (across (clauseScope memberClauses, structureFixed memberStructure) (current, fixed)) (splitParameters split)
          let built = constructorValue constructor (splitLevels split) parameters [(plicity, columnValue current level) | (plicity, level) <- fieldLevels]
          builtTerm <- quoteFolded current built
          indices <- inferCore current builtTerm >>= familyOf environment >>= maybe (E.failure "invalid mutual method") (traverse (quoteFolded current) . splitIndices)
          let leaves = zip [leaf | IndexVariable leaf <- structureIndices memberStructure] indices
          quantify current resultType (structureQuantified memberStructure) \inner bound -> do
            let shift = shiftTerm (depth inner - depth current)
                argument level
                  | level == structureLevel memberStructure = shift builtTerm
                  | Just index <- lookup level leaves = shift index
                  | Just place <- elemIndex level (structureFixed memberStructure) = localTerm inner (fixed !! place)
                  | otherwise = localTerm inner (fromMaybe level (lookup level bound))
            pure (Apply Explicit (applyArguments term [(plicity, argument level) | (level, plicity, _) <- clauseInputs memberClauses]) (shift below))
        quantify inner _ [] continue = continue inner []
        quantify inner ty ((level, plicity) : rest) continue = do
          (domain, _, next, resultType) <- bindInput "invalid recursive motive" plicity Nothing inner ty
          Core.Lambda plicity domain <$> quantify next resultType rest \last bound -> continue last ((level, depth inner) : bound)

-- each target's motive `[indices; x: T indices; #pair (Below indices x) (P indices x)]`,
-- as a term and as its type's index plicities and value. `Below` eliminateth
-- into types: each constructor's tuple holdeth, per recursive field, that
-- field's own tuple. joint targets retain tuples through nested containers.
-- `P` paireth the given result motives of a target; one without any hath
-- `#unit`. function fields retain their checked input telescope before each
-- child's tuple.
memoisedMotives :: K.Environment -> Scope -> Split -> [(SymbolId, [Term])] -> Elaboration [(SymbolId, (Term, ([Plicity], N.Value)))]
memoisedMotives environment scope Split {splitInfo, splitParameters, splitEliminator} motivesOf = do
  targets <- groupTargets environment splitInfo splitEliminator
  levels <- E.freshUniverses splitEliminator
  belowLevel <- E.freshLevel
  parameterTerms <- traverse (quoteFolded scope) splitParameters
  let parameterPrefix = foldl (Apply Implicit) (Global splitEliminator levels) parameterTerms
  parameterType <- inferCore scope parameterPrefix
  ((prefix, prefixType), domains) <- foldM (supplySort belowLevel) ((parameterPrefix, parameterType), []) targets
  results <- forM targets \(target, info) -> (target,) . (inductiveIndexPlicities info,) <$> traverse (eval scope) (resultsAt target)
  (applied, _) <-
    foldM
      ( \partial (_, fields) ->
          fmap fst . applyInput "invalid eliminator method type" scope partial $ \methodType -> (,()) <$> belowMethod belowLevel results scope methodType fields []
      )
      (prefix, prefixType)
      (concatMap (inductiveConstructorInfo . snd) targets)
  let (_, arguments) = termSpine applied
  forM domains \(target, plicities, motiveType) -> do
    motive <- telescope scope motiveType [] \current inputs -> do
      let shift = depth current - depth scope
          prefix = [(plicity, shiftTerm shift argument) | (plicity, argument) <- arguments]
          below = applyArguments (Global (inductionSymbol target) levels) (prefix ++ inputs)
      pairType current below =<< resultsType current [applyArguments (shiftTerm shift motive) inputs | motive <- resultsAt target]
    _ <- inferCore scope motive
    value <- eval scope motive
    pure (target, (motive, (plicities, value)))
  where
    resultsAt target = fromMaybe [] (lookup target motivesOf)
    resultsType current = \case
      [] -> pure (Global H.unitSymbol [LZero])
      [result] -> pure result
      result : rest -> resultsType current rest >>= pairType current result
    -- motive domains include each target's own dependent index telescope.
    -- walking the checked type preserveth both its domains and plicities.
    telescope current ty inputs finish =
      E.force ty >>= \case
        N.VPi plicity domain codomain -> do
          (annotation, inner, next) <- bindQuoted current Nothing domain codomain
          Core.Lambda plicity annotation <$> telescope inner next (inputs ++ [(plicity, depth current)]) finish
        N.VSort _ -> finish current [(plicity, localTerm current level) | (plicity, level) <- inputs]
        _ -> E.failure "invalid course-of-values motive telescope"
    supplySort level (partial, domains) (target, info) =
      applyInput "invalid inductive motive type" scope partial \motiveType -> do
        motive <- telescope scope motiveType [] \_ _ -> pure (Sort level)
        inferred <- inferCore scope motive
        E.unify (scopeContext scope) inferred motiveType
        pure (motive, domains ++ [(target, inductiveIndexPlicities info, motiveType)])
    -- bind the fields and their type-valued hypotheses, then build the tuple.
    belowMethod baseLevel results current _ [] children = do
      entries <- forM (reverse children) \(target, field, hypothesis) -> do
        let fieldTerm = localTerm current field
            hypothesisTerm = localTerm current hypothesis
        fieldType <- inferCore current fieldTerm
        childRecord results target current fieldType fieldTerm hypothesisTerm
      foldrM (pairType current) (Global H.unitSymbol [baseLevel]) entries
    belowMethod baseLevel results current ty (field@(_, _, target) : rest) children = do
      (fieldLevel, hypothesis, inner, next, wrap) <- methodField current ty field
      wrap <$> belowMethod baseLevel results inner next rest ([(family, fieldLevel, level) | Just family <- [target], Just level <- [hypothesis]] ++ children)
    -- a function child's tuple taketh the field's own dependent arguments.
    -- its type-valued hypothesis and result motive see the same applications.
    childRecord results target current ty field hypothesis =
      E.force ty >>= \case
        N.VPi plicity domain codomain -> do
          (annotation, inner, next) <- bindQuoted current Nothing domain codomain
          let apply term = Apply plicity (shiftTerm 1 term) (Local 0)
          Pi plicity annotation <$> childRecord results target inner next (apply field) (apply hypothesis)
        _ -> do
          value <- eval current field
          let (plicities, motives) = fromMaybe ([], []) (lookup target results)
          now <- traverse (\motive -> applyIndexedMotive current plicities motive value >>= quoteFolded current) motives
          pairType current hypothesis =<< resultsType current now

-- the families and containers a joint eliminator descendeth through, in the
-- order of its motives.
groupTargets :: K.Environment -> InductiveInfo -> SymbolId -> Elaboration [(SymbolId, InductiveInfo)]
groupTargets environment info eliminator = case inductiveFamilies info of
  [_] -> maybe (E.failure "missing structural family") (\family -> pure [(family, info)]) (inducedFamily eliminator)
  families -> forM families \family -> (family,) <$> E.fromEither (inductiveInfo (globals environment) family)

-- `children f arguments` becometh the hypothesis applied to quantified inputs.
recursiveCall :: ExpressionChecker -> Scope -> Recursion -> [Argument] -> Elaboration (Term, N.Value)
recursiveCall checker scope Recursion {..} arguments = do
  unless (all ((== Explicit) . argumentPlicity) arguments) (refuse "a recursive call cannot supply implicit arguments")
  let explicit = map argumentExpression arguments
  unless (all (== Quantified) (drop (length explicit) recursionRoles)) (refuse "a recursive call must supply its structural, fixed, and index inputs")
  passed <- fmap concat . forM (zip recursionRoles explicit) $ \(role, argument) ->
    case role of
      Structural -> pure []
      Index _ -> pure []
      Quantified -> pure [Argument Explicit argument]
      Fixed level -> do
        value <- localLevel argument
        unless (value == Just level) (refuse "a recursive call must pass fixed inputs unchanged")
        pure []
  let rest = passed ++ map (Argument Explicit) (drop (length recursionRoles) explicit)
      structural = [argument | (Structural, argument) <- zip recursionRoles explicit]
  case (recursionMemo, structural) of
    (Just memo, [argument]) -> do
      value <- inferStructural argument
      memoRecord scope memo value >>= \case
        Just (Evidence {evidenceTarget, evidenceProper = True}, record) | evidenceTarget == memoRoot memo -> do
          checkIndices value
          results <- inferCore scope record >>= memoNow
          (result, ty) <- foldlM component (Field 1 record, results) (memoResultPath memo)
          applyTerm checker scope result ty rest []
        _ -> refuse "a recursive call must pass a descendant of the matched input"
    _ -> directCall rest structural
  where
    refuse = recursionFailure recursionLoops
    component (term, ty) index = (\(_, _, left, right) -> (Field index term, if index == 0 then left else right)) <$> pairFields ty
    inferStructural argument = do
      (term, _) <- inferTerm checker scope argument
      eval scope term >>= E.force
    directCall rest structural = do
      value <- case structural of
        [argument] -> inferStructural argument
        _ -> E.failure "invalid recursive call"
      (hypothesis, childArguments, points) <- case value of
        N.VNeutral neutral
          | (N.NLocal level, arguments) <- N.neutralSpine neutral,
            Just hypothesis <- lookup level recursionHypotheses ->
              pure (hypothesis, arguments, [])
          | Just (level, points) <- pathChild neutral [],
            Just hypothesis <- lookup level recursionHypotheses ->
              pure (hypothesis, [], points)
        _ -> refuse "a recursive call must pass a direct child of the matched input"
      checkIndices value
      -- a function child's hypothesis first taketh the child's inputs, and
      -- a path child's, a path over the motive, the child's points.
      arguments <- traverse (traverse (quote scope)) childArguments
      term <- foldM pathAt (applyArguments (localTerm scope hypothesis) arguments) points
      ty <- inferCore scope term
      applyTerm checker scope term ty rest []
    -- a path field at points, innermost first, as `j (i q)`.
    pathChild neutral points = case neutral of
      N.NPathApply inner point _ _ -> pathChild inner (point : points)
      N.NLocal level | not (null points) -> Just (level, points)
      _ -> Nothing
    pathAt term point = do
      ty <- inferCore scope term
      E.force ty >>= \case
        N.VPath _ left right -> PathApply term <$> quote scope (N.VIntervalValue point) <*> quote scope left <*> quote scope right
        _ -> E.failure "invalid path hypothesis"
    -- both kinds of evidence require the declaration's entire index shape.
    -- a supplied leaf denoteth the matched part, not the full index.
    checkIndices value =
      unless (null recursionIndices) do
        childTerm <- quote scope value
        childType <- inferCore scope childTerm
        indices <-
          familyOf (checkerEnvironment checker) childType
            >>= maybe (refuse "a recursive call must pass a child of the indexed family") (pure . splitIndices)
        bindings <- indexBindings (checkerEnvironment checker) recursionIndices indices
        forM_ [(leaf, argument) | (Index leaf, argument) <- zip recursionRoles (map argumentExpression arguments)] \(leaf, argument) -> do
          (term, _) <- inferTerm checker scope argument
          written <- eval scope term
          matched <- maybe (E.failure "missing recursive index leaf") pure (lookup leaf bindings)
          E.unify (scopeContext scope) written matched
    localLevel argument =
      inferStructural argument <&> \case
        N.VNeutral (N.NLocal level) -> Just level
        _ -> Nothing
