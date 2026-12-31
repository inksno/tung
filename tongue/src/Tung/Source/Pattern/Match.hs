-- | pattern matrices lowered to eliminators: coverage, splitting, and literal
-- rows.
--
-- `splitColumn` keepeth its preparation and its per-constructor branch in one
-- closure, as both read the column, rows, scope, recursion, and index
-- unification. its other steps, memo records, reverting, refining aliases,
-- rebinding quantified inputs, and splitting index fields, are top-level
-- functions that take only what they read.
module Tung.Source.Pattern.Match
  ( constructorBinder,
    constructorNamed,
    resolvePattern,
    rowArity,
    matchRows,
    requireRowArity,
    requireMatchArity,
    projectRows,
    checkCases,
    wrapInputs,
    bindCaseInputs,
    checkMatch,
    compileMatch,
    memoResult,
    pairOf,
    fieldPlicity,
    requireUsed,
    splitColumn,
    unnamed,
    refutable,
  )
where

import Control.Applicative ((<|>))
import Control.Monad (filterM, foldM, forM, forM_, unless, when, zipWithM)
import Data.Bifunctor (first)
import Data.Foldable (foldrM)
import Data.Function (on)
import Data.Functor ((<&>))
import Data.List (elemIndex, find, nub, nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing, mapMaybe, maybeToList)
import Data.Set qualified as Set
import GHC.TypeLits qualified
import Tung.Core.Check qualified as K
import Tung.Core.Host qualified as H
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (literalType)
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (Lambda, Literal)
import Tung.Core.Syntax qualified as Core
import Tung.Identity (SymbolId (..), inducedFamily)
import Tung.Primitive (naturalSuccessorId, naturalZeroId)
import Tung.Source.Environment
import Tung.Source.Pattern.Common
import Tung.Source.Pattern.Index
import Tung.Source.Scope
import Tung.Source.Syntax
import Tung.Source.Unify qualified as E

type Elaboration = E.Elaboration

-- a list with the item at an index replaced by others.
spliceAt :: Int -> [a] -> [a] -> [a]
spliceAt index new items = take index items ++ new ++ drop (index + 1) items

-- the pattern a row hath at a column, beneath its names.
columnPattern :: Int -> MatchRow -> PatternTree
columnPattern index row = snd (unnamed (matchPatterns row !! index))

-- the names a column pattern bindeth to the whole value, and the pattern beneath.
unnamed :: PatternTree -> ([String], PatternTree)
unnamed = \case
  PNamed name pattern -> let (names, inner) = unnamed pattern in (name : names, inner)
  pattern -> ([], pattern)

-- a pattern that only some values match, which a split must inspect.
refutable :: PatternTree -> Bool
refutable = \case
  PConstructor {} -> True
  PPoint {} -> True
  PLiteral _ -> True
  _ -> False

constructorBinder :: K.Environment -> Names -> Binder -> Bool
constructorBinder environment names Binder {binderPlicity = Explicit, binderName = Just name, binderAnnotation = Nothing} =
  isJust (constructorNamed environment names name)
constructorBinder _ _ _ = False

constructorNamed :: K.Environment -> Names -> String -> Maybe SymbolId
constructorNamed environment names name = do
  identity <- lookupName name names >>= bindingSymbol
  Definition {definitionBody = DataConstructor _ _} <- Map.lookup identity (globals environment)
  pure identity

-- a name that is not a constructor bindeth a variable, even when it shadoweth
-- a local or global value. an ambiguous name is rejected only when one of its
-- meanings is a constructor; otherwise it can only bind.
resolvePattern :: K.Environment -> Names -> Expression -> Elaboration PatternTree
resolvePattern environment names = \case
  Name name
    | Just (AmbiguousName modules) <- lookupName name names,
      any (\space -> isJust (constructorNamed environment names (space ++ "~" ++ name))) modules ->
        E.failure (ambiguousName name modules)
    | Just (AmbiguousName _) <- lookupName name names -> pure (PVariable (bindingName name))
  Wildcard -> pure (PVariable Nothing)
  -- a natural literal is `0` or the successor of its predecessor, so a match
  -- goeth as deep as the number, and its cost groweth with the cube.
  LiteralExpression (NaturalValue value)
    | value > 1000 -> E.failure "a natural number in a pattern is at most 1000; compare a greater one with '≍'"
    | otherwise -> pure (naturalPattern value)
  LiteralExpression literal -> pure (PLiteral literal)
  pattern@(Name name) -> do
    let constructor = constructorNamed environment names name
    forM_ ((,) <$> expressionSpan pattern <*> constructor) (uncurry E.recordName)
    pure (maybe (PVariable (bindingName name)) (`PConstructor` []) constructor)
  -- a path constructor's pattern taketh its fields, then its points, as a
  -- path is applied: `i loop` and `a squash b i` are paths at `i`.
  Application function@(Name name) arguments
    | Just constructor <- constructorNamed environment names name,
      pathDimension (globals environment) constructor > 0,
      Just (_, fields) <- constructorInfo (globals environment) constructor,
      length [() | Argument {argumentPlicity = Explicit} <- arguments] > length [() | (Explicit, _, _) <- fields] -> do
        forM_ (expressionSpan function) (`E.recordName` constructor)
        let explicitFields = length [() | (Explicit, _, _) <- fields]
            split (taken, rest) argument@Argument {argumentPlicity}
              | argumentPlicity == Explicit && length [() | Argument {argumentPlicity = Explicit} <- taken] >= explicitFields = (taken, rest ++ [argument])
              | null rest = (taken ++ [argument], rest)
              | otherwise = (taken, rest ++ [argument])
            (fieldArguments, pointArguments) = foldl split ([], []) arguments
        inner <- PConstructor constructor <$> traverse argumentPattern fieldArguments
        foldM point inner pointArguments
  Application function@(Name name) arguments
    | Just constructor <- constructorNamed environment names name -> do
        forM_ (expressionSpan function) (`E.recordName` constructor)
        PConstructor constructor <$> traverse argumentPattern arguments
  -- a path pattern applied at a point, as `i (a squash b)`.
  Application function [argument] ->
    resolvePattern environment names function >>= \case
      inner | pathPattern inner -> point inner argument
      _ -> E.failure "a pattern application must name a constructor"
  Application _ _ -> E.failure "a pattern application must name a constructor"
  _ -> E.failure "unsupported pattern"
  where
    argumentPattern Argument {..} = (argumentPlicity,) <$> resolvePattern environment names argumentExpression
    point inner = \case
      Argument {argumentPlicity = Explicit, argumentExpression = Wildcard} -> pure (PPoint Nothing inner)
      Argument {argumentPlicity = Explicit, argumentExpression = Name name}
        | isNothing (constructorNamed environment names name) -> pure (PPoint (bindingName name) inner)
      _ -> E.failure "a path pattern's point is a name"
    pathPattern = \case
      PConstructor constructor _ -> pathDimension (globals environment) constructor > 0
      PPoint _ _ -> True
      PNamed _ inner -> pathPattern inner
      _ -> False

-- `{}` hath one input, of an empty family.
naturalPattern :: GHC.TypeLits.Natural -> PatternTree
naturalPattern value = iterate (\inner -> PConstructor naturalSuccessorId [(Explicit, inner)]) (PConstructor naturalZeroId []) !! fromIntegral value

rowArity :: [Row] -> Int
rowArity = \case
  Row {rowPatterns} : _ -> length rowPatterns
  [] -> 1

matchRows :: K.Environment -> Names -> [Row] -> Elaboration [MatchRow]
matchRows environment names rows = do
  requireRowArity rows
  resolved <- sequence [MatchRow index <$> traverse (resolvePattern environment names) rowPatterns <*> pure [] <*> pure rowBody | (index, Row {..}) <- zip [0 ..] rows]
  -- a row bindeth each name once.
  forM_ resolved \MatchRow {matchPatterns} ->
    forM_ (take 1 (repeatedNames (concatMap variables matchPatterns))) \name -> E.failure ("'" ++ name ++ "' is bound twice in one row")
  pure resolved
  where
    variables = \case
      PVariable (Just name) -> [name]
      PVariable Nothing -> []
      PConstructor _ subpatterns -> concatMap (variables . snd) subpatterns
      PLiteral _ -> []
      PNamed _ pattern -> variables pattern
      PPoint name pattern -> maybeToList name ++ variables pattern

-- validate the written matrix before recursive clauses project its columns.
requireRowArity :: [Row] -> Elaboration ()
requireRowArity rows =
  unless (all ((== rowArity rows) . length . rowPatterns) rows) (E.failure "every case must have the same number of patterns")

requireMatchArity :: [Expression] -> [Row] -> Elaboration ()
requireMatchArity scrutinees rows =
  unless (null rows || length scrutinees == rowArity rows) (E.failure "a match needs one pattern per scrutinee")

-- each group containeth all written columns that denote one input. their
-- patterns intersect; aliases retain every binder and impossible rows retain
-- their original identity for the caller's redundancy check.
projectRows :: K.Environment -> [[Int]] -> [PatternTree] -> [MatchRow] -> Elaboration [MatchRow]
projectRows environment groups defaults rows = catMaybes <$> traverse project rows
  where
    project row@MatchRow {..} = do
      patterns <- if any ((> 1) . length) groups then traverse align matchPatterns else pure matchPatterns
      let merge (positions, fallback) = case map (patterns !!) positions of
            [] -> Just fallback
            first : rest -> foldM intersectPattern first rest
          merged = traverse merge (zip groups defaults)
      pure ((\patterns' -> row {matchPatterns = patterns'}) <$> merged)
    -- constructor fields have one canonical order before intersection, so
    -- omitted implicit patterns and explicit patterns cannot be misaligned.
    align = \case
      PConstructor constructor subpatterns -> do
        (_, fields) <- maybe (E.failure "missing constructor fields") pure (constructorInfo (globals environment) constructor)
        assigned <- assignFields fields subpatterns >>= traverse align
        pure (PConstructor constructor (zip [plicity | (plicity, _, _) <- fields] assigned))
      PNamed name pattern -> PNamed name <$> align pattern
      PPoint name pattern -> PPoint name <$> align pattern
      pattern -> pure pattern

-- the inputs are aligned by projectRows. two patterns of one value require
-- compatible constructors or literals; variables add whole-value aliases.
intersectPattern :: PatternTree -> PatternTree -> Maybe PatternTree
intersectPattern left right =
  let (leftNames, leftPattern) = unnamed left
      (rightNames, rightPattern) = unnamed right
      named = foldr PNamed
   in case (leftPattern, rightPattern) of
        (PVariable name, _) -> Just (named rightPattern (leftNames ++ maybeToList name ++ rightNames))
        (_, PVariable name) -> Just (named leftPattern (leftNames ++ rightNames ++ maybeToList name))
        (PConstructor constructor leftFields, PConstructor other rightFields)
          | constructor == other -> do
              fields <- zipWithM (\(plicity, first) (_, second) -> (plicity,) <$> intersectPattern first second) leftFields rightFields
              pure (named (PConstructor constructor fields) (leftNames ++ rightNames))
        (PLiteral literal, PLiteral other)
          | literal == other -> Just (named (PLiteral literal) (leftNames ++ rightNames))
        (PPoint point inner, PPoint other otherInner)
          | point == other || isNothing point || isNothing other -> (\merged -> named (PPoint (point <|> other) merged) (leftNames ++ rightNames)) <$> intersectPattern inner otherInner
        _ -> Nothing

-- explicit patterns fill explicit fields; omitted implicit fields are wildcards.
assignFields :: [(Plicity, Term, Maybe SymbolId)] -> [(Plicity, PatternTree)] -> Elaboration [PatternTree]
assignFields fields subpatterns = do
  let explicitFields = length [() | (Explicit, _, _) <- fields]
      explicitPatterns = [pattern | (Explicit, pattern) <- subpatterns]
      implicitPatterns = [pattern | (Implicit, pattern) <- subpatterns]
  unless (length explicitPatterns == explicitFields) (E.failure ("a constructor pattern needs " ++ show explicitFields ++ " explicit arguments"))
  unless (length implicitPatterns <= length fields - explicitFields) (E.failure "too many implicit constructor pattern arguments")
  pure (distribute fields explicitPatterns implicitPatterns)
  where
    distribute [] _ _ = []
    distribute ((Explicit, _, _) : rest) (pattern : explicitPatterns) implicitPatterns = pattern : distribute rest explicitPatterns implicitPatterns
    distribute ((Implicit, _, _) : rest) explicitPatterns (pattern : implicitPatterns) = pattern : distribute rest explicitPatterns implicitPatterns
    distribute (_ : rest) explicitPatterns implicitPatterns = PVariable Nothing : distribute rest explicitPatterns implicitPatterns

-- explicit inputs become columns; an implicit product before them gaineth an
-- unnamed binder, as with an ordinary lambda.
checkCases :: ExpressionChecker -> Scope -> [Row] -> N.Value -> Elaboration Term
checkCases checker@ExpressionChecker {checkerEnvironment = environment, checkerNames = names} scope rows expected = do
  resolved <- matchRows environment names rows
  (current, inputs, resultType) <- bindCaseInputs scope (rowArity rows) expected
  let columns = [Column level domain Nothing | (level, Explicit, domain) <- inputs]
  (term, used) <- compileMatch checker current columns resolved resultType
  requireUsed resolved used
  wrapInputs inputs term

-- domains are quoted at their original binder depth after body checking,
-- so inferred holes need no parallel list of quoted annotations.
wrapInputs :: [(Int, Plicity, N.Value)] -> Term -> Elaboration Term
wrapInputs inputs term = foldrM wrap term inputs
  where
    wrap (level, plicity, domain) body = do
      annotation <- E.quoteFolded level domain
      pure (Core.Lambda plicity annotation body)

-- consume one product spine for ordinary and recursive case functions.
-- implicit inputs gain anonymous locals without consuming written patterns.
bindCaseInputs :: Scope -> Int -> N.Value -> Elaboration (Scope, [(Int, Plicity, N.Value)], N.Value)
bindCaseInputs start count expected = go start count expected []
  where
    go current 0 ty inputs = pure (current, reverse inputs, ty)
    go current remaining ty inputs =
      E.force ty >>= \case
        N.VPi plicity domain codomain -> do
          let level = depth current
              remaining' = if plicity == Explicit then remaining - 1 else remaining
          (inner, resultType) <- bindDomain current Nothing domain codomain
          go inner remaining' resultType ((level, plicity, domain) : inputs)
        _ -> E.failure "a case function needs a function type with one input per pattern"

-- a scrutinee that is already a local is matched in place, so the result
-- type may depend on it. other scrutinees are bound first.
checkMatch :: ExpressionChecker -> Scope -> [Expression] -> [Row] -> N.Value -> Elaboration Term
checkMatch checker@ExpressionChecker {checkerEnvironment = environment, checkerNames = names} scope scrutinees rows expected = do
  written <- matchRows environment names rows
  -- a local scrutinee is rebound in each row to the value matched there, so
  -- a branch seeth it at its refined type, as `nil` in `match v { nil ^ v }`.
  -- only an indexed family's value changeth type in a branch.
  localNames <- forM scrutinees \scrutinee -> case unlocated scrutinee of
    Name name
      | Just position <- elemIndex (Just name) (scopeNames scope) ->
          familyOf environment (K.contextTypes (scopeContext scope) !! position) <&> \case
            Just Split {splitIndices = _ : _} -> Just name
            _ -> Nothing
    _ -> pure Nothing
  let resolved = [row {matchPatterns = [maybe pattern (`PNamed` pattern) local | (local, pattern) <- zip localNames (matchPatterns row)]} | row <- written]
  requireMatchArity scrutinees rows
  bindScrutinees scope scrutinees [] expected \current columns goal -> do
    let distinct = nubBy ((==) `on` columnLevel) columns
        levels = map columnLevel distinct
        groups = [[index | (index, column) <- zip [0 ..] columns, columnLevel column == level] | level <- levels]
    projected <- projectRows environment groups (PVariable Nothing <$ distinct) resolved
    (term, used) <- compileMatch checker current distinct projected goal
    requireUsed resolved used
    pure term
  where
    bindScrutinees current [] columns goal continue = continue current (reverse columns) goal
    bindScrutinees current (scrutinee : remaining) columns goal continue = do
      (term, ty) <- inferTerm checker current scrutinee
      value <- eval current term >>= E.force
      annotation <- quoteFolded current ty
      let level = depth current
      case value of
        N.VNeutral (N.NLocal local) -> bindScrutinees current remaining (Column local ty Nothing : columns) goal continue
        _ -> do
          records <- memoRecords current value
          generalise current value ty goal >>= \case
            Nothing | null records -> Let annotation term <$> bindScrutinees (define current Nothing value ty) remaining (Column level ty Nothing : columns) goal continue
            -- the computed scrutinee becometh an input, so each row seeth its
            -- constructor in the goal, as agda's `with` doth. carried records
            -- need this input even when the ordinary goal stayeth constant.
            abstracted -> do
              -- a fresh value needeth records at that value, not at the old
              -- computation. bind both, then apply them to the checked pair.
              let fresh = N.VNeutral (N.NLocal level)
                  bindRecords inner [] = bindScrutinees inner remaining (Column level ty Nothing : columns) (fromMaybe goal abstracted) continue
                  bindRecords inner ((memo, evidence, _) : rest) = do
                    annotation <- recordType inner memo evidence fresh
                    domain <- eval inner annotation
                    let entered = remember memo [(fresh, evidence {evidenceLevel = depth inner, evidencePath = []})] (extend inner Nothing domain)
                    Core.Lambda Explicit annotation <$> bindRecords entered rest
              body <- bindRecords (extend current Nothing ty) records
              pure (applyArguments (Core.Lambda Explicit annotation body) ((Explicit, term) : [(Explicit, record) | (_, _, record) <- records]))
    -- the goal over a new input in place of each occurrence of a stuck
    -- computation. constructors and literals are not abstracted, nor is a
    -- goal that doth not mention the value or would be ill-typed without it.
    -- occurrences are found in normal forms, so `match a f` reacheth the `a f`
    -- inside an unfolded `sift`. the normal form of a computed scrutinee
    -- unfoldeth every definition it nameth, such as a whole proof by match
    -- or the coercion that `extend` becometh, so it is built only when the
    -- goal's normal form hath a subterm with the scrutinee's head: the same
    -- global, or the same former, such as a coercion or a composition;
    -- otherwise the goal cannot mention it. occurrences match up to
    -- universe levels; reinstating the scrutinee equateth those levels and
    -- confirmeth that the goal is unchanged.
    generalise current value ty goal = do
      if not (computation value)
        then pure Nothing
        else do
          settleInstances checker
          goalTerm <- quote current goal
          found <-
            if namesHead goalTerm
              then (`occurrences` goalTerm) <$> quote current value
              else pure Nothing
          case found of
            Nothing -> pure Nothing
            Just abstracted -> E.speculate (abstraction (extend current Nothing ty) abstracted) >>= traverse (uncurry (<$))
      where
        abstraction inner abstracted = do
          requireUniverse inner =<< typeCore inner abstracted
          reinstated <- eval (define current Nothing value ty) abstracted
          E.unify (scopeContext current) reinstated goal
          eval inner abstracted
        occurrences pattern goalTerm = case abstractTerms [pattern] goalTerm of
          (abstracted, found) | or found -> Just abstracted
          _ -> Nothing
        namesHead goalTerm = case value of
          N.VNeutral neutral -> case fst (N.neutralSpine neutral) of
            N.NLocal _ -> True
            N.NMeta {} -> True
            headed -> any (sameHead headed) (subterms goalTerm)
          _ -> True
        sameHead = \cases
          (N.NGlobal name _) (Global other _) -> name == other
          (N.NField index _) (Field other _) -> index == other
          N.NPathApply {} PathApply {} -> True
          N.NCoerce {} Coerce {} -> True
          N.NCarry {} Carry {} -> True
          N.NCompose {} Compose {} -> True
          N.NUnglue {} Unglue {} -> True
          _ _ -> False
    computation = \case
      N.VNeutral neutral -> case N.neutralSpine neutral of
        (N.NGlobal name _, _) | Just Definition {definitionBody = DataConstructor {}} <- Map.lookup name (globals environment) -> False
        _ -> True
      _ -> False

requireUsed :: [MatchRow] -> Set.Set Int -> Elaboration ()
requireUsed rows used =
  forM_ (find ((`Set.notMember` used) . matchRowId) rows) \row -> E.failure ("case " ++ show (matchRowId row + 1) ++ " is redundant")

-- without rows, only a column of an empty family can still be split.
compileMatch :: ExpressionChecker -> Scope -> [Column] -> [MatchRow] -> N.Value -> Elaboration (Term, Set.Set Int)
compileMatch checker@ExpressionChecker {checkerEnvironment = environment} scope columns [] expected = do
  -- a column's type may wait on a known dictionary before its indices
  -- compute through the selected operations.
  settleInstances checker
  empty <- filterM (emptyColumn . columnType . snd) (zip [0 ..] columns)
  case empty of
    (index, _) : _ -> splitColumn checker scope columns [] expected index Nothing
    [] -> E.failure "the match is not exhaustive"
  where
    -- a column is empty when its family hath no constructor, or when its
    -- indices rule out every constructor.
    emptyColumn ty =
      familyOf environment ty >>= \case
        Nothing -> pure False
        Just split@Split {splitInfo, splitIndices} -> do
          patterns <- sequence <$> traverse (indexPattern environment) splitIndices
          case patterns of
            Just indexPatterns
              | not (all isVariable indexPatterns) ->
                  and
                    <$> traverse
                      ( \(constructor, fields) ->
                          (== Just False) <$> constructorFits environment split indexPatterns constructor (fieldValues scope fields)
                      )
                      (inductiveConstructorInfo splitInfo)
            _ -> pure (null (inductiveConstructorInfo splitInfo))
    isVariable = \case
      IndexVariable _ -> True
      _ -> False
compileMatch checker@ExpressionChecker {checkerEnvironment = environment} scope columns rows@(row : _) expected =
  case [(index, inner) | (index, pattern) <- zip [0 ..] (matchPatterns row), let inner = snd (unnamed pattern), refutable inner] of
    (index, PLiteral literal) : _ -> splitLiteral checker scope columns rows expected index literal
    [] -> do
      -- a variable of a column nameth the column's local, as a target doth.
      let bindings =
            [(name, value, ty, Nothing) | (name, value, ty) <- matchBindings row]
              ++ [ (name, columnValue scope columnLevel, columnType, Just (localTerm scope columnLevel))
                 | (pattern, Column {..}) <- zip (matchPatterns row) columns,
                   let (aliases, inner) = unnamed pattern,
                   name <- aliases ++ [variable | PVariable (Just variable) <- [inner]]
                 ]
      term <- bindAll scope bindings
      pure (term, Set.singleton (matchRowId row))
    (index, _) : _ ->
      case columnConstructor (columns !! index) of
        Nothing -> splitColumn checker scope columns rows expected index Nothing
        Just (constructor, values) -> do
          let Column level ty _ = columns !! index
          records <- memoRecords scope (columnValue scope level)
          if not (null records)
            -- a carried recursion record must be split with the value so its
            -- descendants retain their respective induction hypotheses.
            then splitColumn checker scope columns rows expected index Nothing
            else do
              Split {splitInfo} <- columnFamily environment ty
              fields <- maybe (E.failure "missing constructor fields") pure (lookup constructor (inductiveConstructorInfo splitInfo))
              let selected = [candidate | candidate <- rows, case columnPattern index candidate of PConstructor name _ -> name == constructor; PPoint {} -> False; _ -> True]
              rows' <- traverse (expandConstructorRow index fields (columnValue scope level) ty) selected
              bindKnown scope values [] \current fieldColumns ->
                compileMatch checker current (spliceAt index fieldColumns columns) rows' expected
  where
    bindAll current [] = checkTerm checker current (matchBody row) expected
    -- a binding's type and value keep definitions folded: a field's type such
    -- as `at regular_holdeth` would unfold into the computation it nameth.
    bindAll current ((name, value, ty, written) : rest) = do
      annotation <- quoteFolded current ty
      -- the local is named at the binding's own depth, past earlier lets.
      valueTerm <- maybe (quoteFolded current value) (pure . shiftTerm (depth current - depth scope)) written
      Let annotation valueTerm <$> bindAll (define current (Just name) value ty) rest
    -- transparent constructor columns already have known fields. decomposing
    -- them needeth no eliminator and cannot introduce unreachable cases.
    bindKnown current [] fields continue = continue current (reverse fields)
    bindKnown current (value : rest) fields continue = do
      term <- quoteFolded current value
      ty <- typeCore current term
      annotation <- quoteFolded current ty
      let level = depth current
      known <- constructorView environment value
      first (Let annotation term) <$> bindKnown (define current Nothing value ty) rest (Column level ty known : fields) continue

-- every enclosing recursive definition may carry evidence for this value.
-- mutual functions share their tuples, so one of them speaketh for all.
memoRecords :: Scope -> N.Value -> Elaboration [(Memo, Evidence, Term)]
memoRecords scope value = fmap catMaybes . forM (nubBy ((==) `on` memoOwner) (mapMaybe recursionMemo (scopeRecursions scope))) $ \memo ->
  memoRecord scope memo value <&> fmap (\(evidence, record) -> (memo, evidence, record))

-- each enclosing recursion retaineth its own checked descendant projections.
remember :: Memo -> [(N.Value, Evidence)] -> Scope -> Scope
remember Memo {memoOwner = owner} entries current =
  current {scopeRecursions = [recursion {recursionMemo = add <$> recursionMemo recursion} | recursion <- scopeRecursions current]}
  where
    add memo
      | memoOwner memo == owner = memo {memoEntries = entries ++ memoEntries memo}
      | otherwise = memo

expandConstructorRow :: Int -> [(Plicity, Term, Maybe SymbolId)] -> N.Value -> N.Value -> MatchRow -> Elaboration MatchRow
expandConstructorRow index fields constructed columnTy row@MatchRow {..} = do
  let (aliases, pattern) = unnamed (matchPatterns !! index)
  (subpatterns, bound) <- case pattern of
    PConstructor _ subpatterns -> (,aliases) <$> assignFields fields subpatterns
    PVariable name -> pure (PVariable Nothing <$ fields, aliases ++ maybeToList name)
    _ -> E.failure "a literal pattern cannot match an inductive type"
  pure row {matchPatterns = spliceAt index subpatterns matchPatterns, matchBindings = matchBindings ++ [(binding, constructed, columnTy) | binding <- bound]}

-- a literal row splitteth its column in two: rows that accept the literal, and
-- rows that accept any other value. `literal_case` chooseth between them.
splitLiteral :: ExpressionChecker -> Scope -> [Column] -> [MatchRow] -> N.Value -> Int -> HostLiteral -> Elaboration (Term, Set.Set Int)
splitLiteral checker scope columns rows expected index literal = do
  let Column level ty _ = columns !! index
      literalTy = N.VNeutral (N.NGlobal (literalType literal) [])
      value = columnValue scope level
  E.unify (scopeContext scope) ty literalTy
  kind <- typeCore scope =<< quoteFolded scope expected
  resultLevel <- requireUniverse scope kind
  -- an accepting row's names bind the column; the column becometh a wildcard.
  let accept row@MatchRow {..} = case unnamed (matchPatterns !! index) of
        (aliases, PLiteral written)
          | written == literal -> Just (settle row aliases)
          | otherwise -> Nothing
        (aliases, PVariable name) -> Just (settle row (aliases ++ maybeToList name))
        _ -> Nothing
      reject row = case columnPattern index row of
        PLiteral written -> written /= literal
        _ -> True
      settle row bound = row {matchPatterns = spliceAt index [PVariable Nothing] (matchPatterns row), matchBindings = matchBindings row ++ [(name, value, ty) | name <- bound]}
  when (or [True | PConstructor {} <- map (columnPattern index) rows]) (E.failure "a constructor pattern cannot match a literal type")
  (yes, yesUsed) <- compileMatch checker scope columns (mapMaybe accept rows) expected
  (no, noUsed) <- compileMatch checker scope columns (filter reject rows) expected
  result <- quoteFolded scope expected
  typeTerm <- quoteFolded scope ty
  let chosen = applyArguments (Global H.literalCaseSymbol [resultLevel]) [(Implicit, typeTerm), (Implicit, result), (Explicit, localTerm scope level), (Explicit, Core.Literal (literalType literal) literal), (Explicit, yes), (Explicit, no)]
  pure (chosen, Set.union yesUsed noUsed)

-- the motive abstracteth the split column from the expected type. recursion
-- supplieth its own motive and records induction hypotheses for children.
splitColumn :: ExpressionChecker -> Scope -> [Column] -> [MatchRow] -> N.Value -> Int -> Maybe (Term, Maybe Memo, Scope -> [(Int, Int)] -> Scope) -> Elaboration (Term, Set.Set Int)
splitColumn checker@ExpressionChecker {checkerEnvironment = environment} scope columns rows expected index recursive = do
  let Column level ty _ = columns !! index
  Split {..} <- columnFamily environment ty
  levels <- E.freshUniverses splitEliminator
  parameterTerms <- traverse (quoteFolded scope) splitParameters
  -- indices that are distinct locals are abstracted in place. otherwise each
  -- index is a constructor pattern over distinct locals, unified by large
  -- elimination: the motive computeth the goal where the constructors agree.
  patterns <- traverse (indexPattern environment) splitIndices
  let simple = [indexLevel | Just (IndexVariable indexLevel) <- patterns]
      inPlace = length simple == length splitIndices && length (nub simple) == length simple && level `notElem` simple
  unified <-
    if inPlace
      then pure Nothing
      else case sequence patterns of
        Nothing -> E.failure "matching needs each index of an indexed family to be a variable or a constructor applied to variables"
        Just indexPatterns -> do
          let leaves = concatMap patternLeaves indexPatterns
          unless (length (nub leaves) == length leaves && level `notElem` leaves) (E.failure "matching needs the variables in the indices of an indexed family to be distinct")
          bound <- and <$> traverse (\leaf -> E.force (columnValue scope leaf) <&> \case N.VNeutral (N.NLocal same) -> same == leaf; _ -> False) leaves
          unless bound (E.failure "matching needs the variables in the indices of an indexed family to be inputs")
          pure (Just indexPatterns)
  let indexLevels = maybe simple (concatMap patternLeaves) unified
  -- an index variable that a parameter also useth would need axiom K, which
  -- stayeth unprovable.
  parameterLevels <- concat <$> traverse (mentionedAmong scope indexLevels) splitParameters
  unless (null parameterLevels) (E.failure "matching would equate an index with a parameter, which needeth axiom K")
  generalised <- case recursive of
    Nothing -> memoRecords scope (columnValue scope level)
    Just _ -> pure []
  -- indexed matches revert inputs that depend on their indices or value.
  -- carried records form the inner telescope, after those reverted inputs;
  -- the matched input's own record is one, and is not reverted twice.
  let own = [evidenceLevel evidence | (_, evidence, _) <- generalised, not (evidenceProper evidence)]
  dependents <-
    if isJust recursive || (null indexLevels && not (null generalised) && null own)
      then pure []
      else filter (`notElem` own) <$> dependentInputs scope (level : indexLevels)
  motive <- case recursive of
    Just (motive, _, _) -> pure motive
    Nothing -> do
      -- every enclosing recursion whose memo containeth the matched value
      -- contributeth a checked record binder. index abstraction then refineth
      -- that same telescope with the ordinary goal.
      let bindRecords current [] = quoteFolded current expected
          bindRecords current ((memo, evidence, _) : rest) = do
            record <- recordType current memo evidence (columnValue current level)
            domain <- eval current record
            Pi Explicit record <$> bindRecords (extend current Nothing domain) rest
      result <- bindRecords scope generalised >>= eval scope
      unifiedMotive environment scope level Split {..} levels parameterTerms (fromMaybe (map IndexVariable simple) unified) dependents result
  let memo = recursive >>= \(_, memo, _) -> memo
  (prefix, prefixType) <- eliminatorPrefix scope Split {..} levels parameterTerms motive (columnValue scope level) memo
  ((applied, appliedType), used) <-
    applyMethods environment scope splitInfo (prefix, prefixType) (constructorMethod unified generalised dependents indexLevels ty Split {..}) case memo of
      Just _ -> \methodType fields -> memoMethod scope methodType fields []
      Nothing -> trivialMethod scope
  -- the eliminator taketh the indices, then the matched value.
  -- a column target nameth its local: quoting the value of a let-bound
  -- scrutinee would unfold its computation into the term, which then runneth
  -- again, so a nested match would copy it at each split.
  let column at = (columnValue scope at, Just (localTerm scope at))
      indexTargets = case unified of
        Just _ -> zip (inductiveIndexPlicities splitInfo) (map (,Nothing) splitIndices)
        Nothing -> zip (inductiveIndexPlicities splitInfo) (map column indexLevels)
      supply = foldM \partial (plicity, (value, written)) -> applyValue "invalid eliminator target type" plicity partial (maybe (quote scope value) pure written) value
  atIndices@(_, valueType) <- supply (applied, appliedType) indexTargets
  -- the eliminator's fresh universes are those of the matched value's type,
  -- even one that no parameter fixeth.
  E.force valueType >>= \case
    N.VPi _ domain _ -> E.unify (scopeContext scope) domain ty
    _ -> E.failure "invalid eliminator target type"
  (target, targetType) <- supply atIndices ((Explicit, column level) : [(Explicit, column dependent) | dependent <- dependents])
  (term, resultType) <-
    foldM
      (\partial (_, _, record) -> fst <$> applyInput "invalid generalised motive" scope partial \_ -> pure (record, ()))
      (target, targetType)
      generalised
  when (isNothing recursive) (E.unify (scopeContext scope) resultType expected)
  pure (term, used)
  where
    constructorMethod unified generalised dependents indexLevels columnTy Split {..} constructor fields methodType = do
      let dimension = pathDimension (globals environment) constructor
          selected = filter keeps rows
          keeps row = case columnPattern index row of
            PConstructor name _ -> name == constructor
            PPoint _ inner -> pointed inner == Just constructor
            PLiteral _ -> False
            _ -> True
          pointed = \case
            PConstructor name _ -> Just name
            PPoint _ inner -> pointed inner
            PNamed _ inner -> pointed inner
            _ -> Nothing
          -- a row's points, from the first applied, and its constructor
          -- pattern without them.
          rowPoints pattern = case pattern of
            PPoint name inner -> rowPoints inner ++ [name]
            _ -> []
          stripPoints row =
            let (aliases, pattern) = unnamed (matchPatterns row !! index)
                strip = \case
                  PPoint _ inner -> strip inner
                  other -> other
             in row {matchPatterns = spliceAt index [foldr PNamed (strip pattern) aliases] (matchPatterns row)}
          -- the name of each point, as the rows that split it give it.
          pathRowPoints = do
            let written = [rowPoints pattern | row <- selected, let pattern = columnPattern index row, refutable pattern]
            forM_ written \given -> do
              when (null given) (E.failure ("a pattern of the path constructor " ++ symbolName constructor ++ " taketh its points, as `i " ++ symbolName constructor ++ "`"))
              unless (length given == dimension) (E.failure ("a pattern of " ++ symbolName constructor ++ " taketh " ++ show dimension ++ " points"))
            forM [0 .. dimension - 1] \position -> case nub [name | given <- written, Just name <- [given !! position]] of
              [] -> pure Nothing
              [name] -> pure (Just name)
              _ -> E.failure ("the rows of " ++ symbolName constructor ++ " must name each point alike")
          -- each point of a path, bound in turn; the body at each end must be
          -- the path's end there.
          bindPoints current ty [] continue = continue current [] ty
          bindPoints current ty (name : rest) continue =
            E.force ty >>= \case
              N.VPath family left right -> do
                let level = depth current
                    inner = extend current name N.VInterval
                next <- E.instantiate family (N.VNeutral (N.NLocal level))
                (body, used) <- bindPoints inner next rest \here levels goal -> continue here (level : levels) goal
                forM_ [(I.Zero, left), (I.One, right)] \(point, end) -> do
                  actual <- E.evaluate (K.atPoint (scopeContext current) point) body
                  E.unify (scopeContext current) actual end
                pure (PathLambda body, used)
              _ -> E.failure "a path constructor's method must be a path"
          -- the constructor applied at each point.
          atPoints here value ty = \case
            [] -> pure value
            level : rest ->
              E.force ty >>= \case
                N.VPath family left right -> do
                  term <- quoteFolded here value
                  left' <- quoteFolded here left
                  right' <- quoteFolded here right
                  applied <- eval here (PathApply term (localTerm here level) left' right')
                  next <- E.instantiate family (N.VNeutral (N.NLocal level))
                  atPoints here applied next rest
                _ -> E.failure "a path constructor applied beyond its paths"
      forced <- case unified of
        Nothing -> pure Map.empty
        Just indexPatterns -> do
          constructorFit environment Split {..} indexPatterns constructor (fieldValues scope fields) >>= \case
            IndexFits forced -> pure forced
            IndexImpossible forced -> pure forced
            IndexUndecidable -> E.failure ("matching cannot decide whether " ++ symbolName constructor ++ " fiteth the indices")
      let fieldPatterns = [Map.lookup (depth scope + position) forced | position <- [0 .. length fields - 1]]
      bindFields environment scope methodType fields fieldPatterns [] [] \current fieldLevels hypotheses branchType -> do
        let boundFields = map (columnValue current) fieldLevels
            recursiveFields = [field | field@(_, _, Just _) <- fields]
            childHypotheses = [(target, field, hypothesis) | ((_, _, Just target), (field, hypothesis)) <- zip recursiveFields hypotheses]
            memoBody expected now = memoResult current expected [hypothesis | (_, _, hypothesis) <- childHypotheses] \_ _ -> pure now
        let proceed here goal constructed selectedRows = do
              -- the constructed value's own type carrieth its refined indices.
              constructedType <-
                if null indexLevels
                  then pure columnTy
                  else quoteFolded here constructed >>= typeCore here
              -- each index input named in scope seeth the constructor's index.
              refinedIndices <- case unified of
                Nothing
                  | not (null indexLevels) ->
                      familyOf environment constructedType <&> \case
                        Just Split {splitIndices = refined} -> zip indexLevels refined
                        Nothing -> []
                Just indexPatterns -> matchedIndexBindings environment Split {..} indexPatterns constructor boundFields
                _ -> pure []
              -- a later index's type may itself depend on an earlier index.
              -- infer the refined value's type rather than retain its old domain.
              refinements <- forM [(name, value) | (indexLevel, value) <- refinedIndices, Just name <- [scopeNames scope !! (depth scope - indexLevel - 1)]] \(name, value) ->
                (name,value,) <$> (typeCore here =<< quoteFolded here value)
              rows' <- map (\row -> row {matchBindings = matchBindings row ++ refinements}) <$> traverse (expandConstructorRow index fields constructed constructedType) selectedRows
              fieldColumns <- forM fieldLevels \fieldLevel -> do
                known <- constructorView environment (columnValue here fieldLevel)
                pure (Column fieldLevel (contextType here fieldLevel) known)
              let columns' = spliceAt index fieldColumns columns
              case recursive of
                Just (_, _, enter) -> do
                  -- peer hypotheses serve joint induction. a source function
                  -- can recurse only on children of its own structural family.
                  let ownHypotheses =
                        [ hypothesis
                        | ((_, _, target), hypothesis) <- zip recursiveFields hypotheses,
                          target == inducedFamily splitEliminator
                        ]
                  -- recursion rebindeth quantified inputs after the fields. their
                  -- columns move by the number of fields that replaced the split column.
                  let inner = enter here ownHypotheses
                      moved position = if position < index then position else position + length fields - 1
                      quantified = case scopeRecursions inner of
                        recursion : _ -> recursionQuantified recursion
                        [] -> []
                      rebind entered ty = bindQuantified checker entered ty [(moved position, plicity) | (position, plicity) <- quantified] columns' rows'
                  case scopeRecursions inner of
                    Recursion {recursionMemo = Just memo} : _ -> do
                      now <- memoNow goal
                      let entries = [(N.VNeutral (N.NLocal field), Evidence target hypothesis [] True) | (target, field, hypothesis) <- childHypotheses]
                      (body, used) <- rebind (remember memo entries inner) now
                      (,used) <$> memoBody goal body
                    _ -> rebind inner goal
                Nothing ->
                  revert scope here goal dependents columns' rows' ((columnLevel (columns !! index), constructed) : refinedIndices) \entered result moved refined replacements ->
                    let bindRecords inner ty [] = compileMatch checker inner moved refined ty
                        bindRecords inner ty ((memo, evidence@Evidence {evidenceTarget = target, evidenceProper}, _) : rest) = do
                          -- specialised metadata retaineth children beneath an
                          -- ordinary container whose eliminator hath no such IH.
                          info <- E.fromEither (inductiveInfo (globals environment) target)
                          specialised <- maybe (E.failure "missing memo constructor") pure (lookup constructor (inductiveConstructorInfo info))
                          let children = [(childTarget, field) | ((_, _, Just childTarget), field) <- zip specialised fieldLevels]
                          E.force ty >>= \case
                            N.VPi Explicit domain codomain -> do
                              recordTerm <- quoteFolded inner domain
                              let recordLevel = depth inner
                                  below = [0 | evidenceProper]
                                  known =
                                    (constructed, evidence {evidenceLevel = recordLevel, evidencePath = []})
                                      : [(columnValue here field, Evidence childTarget recordLevel (below ++ replicate child 1 ++ [0]) True) | (child, (childTarget, field)) <- zip [0 ..] children]
                              entries <- forM known \(value, place) -> (,place) <$> refineValue inner replacements value
                              (afterRecord, resultType) <- bindDomain inner Nothing domain codomain
                              (body, used) <- bindRecords (remember memo entries afterRecord) resultType rest
                              pure (Core.Lambda Explicit recordTerm body, used)
                            _ -> E.failure "invalid generalised motive"
                     in bindRecords entered result generalised
        possible <- case unified of
          Just indexPatterns -> constructorPossible environment Split {..} indexPatterns constructor boundFields
          Nothing -> pure True
        if not possible
          then do
            -- off-domain records retain their descendants; only `now` is
            -- trivial. a deeper descendant may re-enter the declared domain.
            now <- case recursive of
              Just (_, Just _, _) -> memoNow branchType
              _ -> pure branchType
            trivial <- trivialMethod current now []
            case recursive of
              Just (_, Just _, _) -> (,Set.empty) <$> memoBody branchType trivial
              _ -> pure (trivial, Set.empty)
          else do
            when (null selected) (E.failure ("the match is not exhaustive: missing " ++ displayName (checkerNames checker) constructor))
            let built = constructorValue constructor splitLevels splitParameters (zip (map fieldPlicity fields) boundFields)
            if dimension == 0
              then proceed current branchType built selected
              else do
                -- a path constructor's method is a path: its rows see the
                -- constructor at points that the method's paths bind, and
                -- an input whose type nameth the matched value is reverted
                -- beneath them. a record of every descendant is not built
                -- along a path.
                unless (null generalised && isNothing (recursive >>= \(_, memo, _) -> memo)) (E.failure "a match on a type with path constructors cannot carry records of its descendants")
                points <- pathRowPoints
                builtType <- quoteFolded current built >>= typeCore current
                bindPoints current branchType points \here levels goal -> do
                  value <- atPoints here built builtType levels
                  proceed here goal value (map stripPoints selected)

-- each tuple carrieth the direct child tuples in their field order. `result`
-- buildeth the goal beside them from its type and those tuples.
memoResult :: Scope -> N.Value -> [Int] -> (N.Value -> Term -> Elaboration Term) -> Elaboration Term
memoResult current expected hypotheses result = do
  (belowLevel, nowLevel, belowType, nowType) <- pairFields expected
  below <- belowTuple belowType hypotheses
  now <- result nowType below
  pairOf current belowLevel nowLevel belowType nowType below now
  where
    belowTuple ty [] =
      E.force ty >>= \case
        N.VConstant family [level] []
          | family == H.unitSymbol ->
              pure (Global H.onlySymbol [level])
        _ -> E.failure "invalid memoised motive"
    belowTuple ty (hypothesis : rest) = do
      (firstLevel, secondLevel, firstType, restType) <- pairFields ty
      tailTuple <- belowTuple restType rest
      pairOf current firstLevel secondLevel firstType restType (localTerm current hypothesis) tailTuple

-- `#pair`'s value at the universes and types of its components.
pairOf :: Scope -> Level -> Level -> N.Value -> N.Value -> Term -> Term -> Elaboration Term
pairOf current firstLevel secondLevel firstType secondType first second = do
  firstTerm <- quoteFolded current firstType
  secondTerm <- quoteFolded current secondType
  pure (Apply Explicit (Apply Explicit (Apply Implicit (Apply Implicit (Global H.pairConstructorSymbol [firstLevel, secondLevel]) firstTerm) secondTerm) first) second)

-- peer methods retain descendant tuples but compute no source result.
memoMethod :: Scope -> N.Value -> [(Plicity, Term, Maybe SymbolId)] -> [Int] -> Elaboration Term
memoMethod current ty [] hypotheses = memoResult current ty (reverse hypotheses) \_ _ -> pure (Global H.onlySymbol [LZero])
memoMethod current ty (field : rest) hypotheses = do
  (_, hypothesis, inner, next, wrap) <- methodField current ty field
  wrap <$> memoMethod inner next rest (maybeToList hypothesis ++ hypotheses)

-- each reverted input and its direct-child evidence move together. old
-- context slots stay captured; visible definitions are rebuilt with checked
-- lets after the new telescope is bound, so aliases see the refined fields.
-- the reverted inputs are levels of `outer`, the scope at the split.
revert :: Scope -> Scope -> N.Value -> [Int] -> [Column] -> [MatchRow] -> [(Int, N.Value)] -> (Scope -> N.Value -> [Column] -> [MatchRow] -> [(Int, N.Value)] -> Elaboration (Term, Set.Set Int)) -> Elaboration (Term, Set.Set Int)
revert outer current ty [] columns' rows' replacements continue = do
  refined <- forM rows' \row -> do
    bindings <- forM (matchBindings row) \(name, value, annotation) ->
      (name,,) <$> refineValue current replacements value <*> refineValue current replacements annotation
    pure row {matchBindings = bindings}
  recursions <- forM (scopeRecursions current) \recursion -> do
    memo <- traverse (refineMemo current replacements) (recursionMemo recursion)
    pure recursion {recursionMemo = memo}
  refineAliases outer current {scopeRecursions = recursions} replacements \inner -> continue inner ty columns' refined replacements
revert outer current ty (dependent : rest) columns' rows' replacements continue = do
  let name = scopeNames outer !! (depth outer - dependent - 1)
  (domainTerm, domain, inner, resultType) <- bindInput "invalid reverted motive" Explicit name current ty
  let level = depth current
      moved = [if columnLevel == dependent then Column level domain Nothing else column | column@(Column columnLevel _ _) <- columns']
      move old = if old == dependent then level else old
      entered = inner {scopeRecursions = [recursion {recursionHypotheses = [(move field, move hypothesis) | (field, hypothesis) <- recursionHypotheses recursion]} | recursion <- scopeRecursions inner]}
  first (Core.Lambda Explicit domainTerm) <$> revert outer entered resultType rest moved rows' ((dependent, N.VNeutral (N.NLocal level)) : replacements) continue

-- a reverted hidden record moveth with its descendant. quoted values are
-- substituted together, so aliases cannot retain stale index locals.
refineMemo :: Scope -> [(Int, N.Value)] -> Memo -> Elaboration Memo
refineMemo current replacements memo@Memo {memoEntries} = do
  entries <- forM memoEntries \(value, evidence@Evidence {evidenceLevel = level}) -> do
    refined <- refineValue current replacements value
    let moved = case lookup level replacements of
          Just (N.VNeutral (N.NLocal new)) -> new
          _ -> level
    pure (refined, evidence {evidenceLevel = moved})
  pure memo {memoEntries = entries}

-- each definition visible in `outer` that mentioneth a reverted input is
-- rebound by a checked let to its refined value.
refineAliases :: Scope -> Scope -> [(Int, N.Value)] -> (Scope -> Elaboration (Term, Set.Set Int)) -> Elaboration (Term, Set.Set Int)
refineAliases outer current replacements continue = bindAliases current aliases
  where
    aliases =
      [ (name, value)
      | (position, (Just name, value)) <- zip [0 ..] (zip (scopeNames outer) (K.contextValues (scopeContext outer))),
        name `notElem` catMaybes (take position (scopeNames outer)),
        case value of
          N.VNeutral (N.NLocal same) -> same /= depth outer - position - 1
          _ -> True
      ]
    bindAliases entered [] = continue entered
    -- folding keepeth every local the normal form mentioneth, and it
    -- doth not normalise a large dictionary only to read its locals.
    bindAliases entered ((name, value) : rest) = do
      original <- quoteFolded entered value
      let mentioned = mentionedLevels entered original
      if not (any (`elem` map fst replacements) mentioned)
        then bindAliases entered rest
        else do
          refined <- refineValue entered replacements value
          term <- quoteFolded entered refined
          ty <- typeCore entered term
          annotation <- quoteFolded entered ty
          first (Let annotation term) <$> bindAliases (define entered (Just name) refined ty) rest

-- a value with each reverted input replaced by its refinement. the value is
-- quoted folded: a definition's unfolding mentioneth no local its folded
-- application lacketh, and a let-bound proof's normal form is far larger.
refineValue :: Scope -> [(Int, N.Value)] -> N.Value -> Elaboration N.Value
refineValue current replacements value = do
  term <- quoteFolded current value
  let values = [fromMaybe (columnValue current old) (lookup old replacements) | old <- reverse [0 .. depth current - 1]]
  E.evaluate (K.Context values (K.contextTypes (scopeContext current))) term

-- recursion rebindeth its quantified inputs after a constructor's fields,
-- then compileth the rest of the match.
bindQuantified :: ExpressionChecker -> Scope -> N.Value -> [(Int, Plicity)] -> [Column] -> [MatchRow] -> Elaboration (Term, Set.Set Int)
bindQuantified checker current ty [] columns' rows' = compileMatch checker current columns' rows' ty
bindQuantified checker current ty ((column, plicity) : rest) columns' rows' = do
  (domainTerm, domain, inner, resultType) <- bindInput "invalid recursive motive" plicity Nothing current ty
  -- the column index shifteth when the split column became fields.
  let replaced = [if position == column then Column (depth current) domain Nothing else existing | (position, existing) <- zip [0 ..] columns']
  first (Core.Lambda plicity domainTerm) <$> bindQuantified checker inner resultType rest replaced rows'

fieldPlicity :: (Plicity, Term, Maybe SymbolId) -> Plicity
fieldPlicity (plicity, _, _) = plicity

-- a constrained field is split before its later fields and hypothesis,
-- so the remaining method type refineth their domains by ordinary beta
-- reduction. the rebuilt field is a transparent column for written rows.
bindFields :: K.Environment -> Scope -> N.Value -> [(Plicity, Term, Maybe SymbolId)] -> [Maybe IndexPattern] -> [Int] -> [(Int, Int)] -> (Scope -> [Int] -> [(Int, Int)] -> N.Value -> Elaboration (Term, Set.Set Int)) -> Elaboration (Term, Set.Set Int)
bindFields _ current ty [] _ levels hypotheses continue = continue current (reverse levels) (reverse hypotheses) ty
bindFields environment current ty (field@(plicity, _, recursive) : rest) patterns levels hypotheses continue =
  case patterns of
    Just pattern@IndexConstructor {} : remaining -> do
      (domainTerm, domain, afterField, next) <- bindInput "invalid eliminator method" plicity Nothing current ty
      (body, used) <- splitField environment afterField (depth current) next pattern \inner value resultType -> do
        annotation <- quoteFolded inner domain
        term <- quoteFolded inner value
        let fieldLevel = depth inner
            rebound = define inner Nothing value domain
        (entered, next', hypothesis, wrap) <-
          if isJust recursive
            then do
              (hypothesisTerm, _, entered, next') <- bindInput "invalid induction hypothesis" Explicit Nothing rebound resultType
              pure (entered, next', Just (depth rebound), Core.Lambda Explicit hypothesisTerm)
            else pure (rebound, resultType, Nothing, id)
        first (Let annotation term . wrap) <$> bindFields environment entered next' rest remaining (fieldLevel : levels) (maybe hypotheses (\level -> (fieldLevel, level) : hypotheses) hypothesis) continue
      pure (Core.Lambda plicity domainTerm body, used)
    _ -> do
      (fieldLevel, hypothesis, inner, next, wrap) <- methodField current ty field
      first wrap <$> bindFields environment inner next rest (drop 1 patterns) (fieldLevel : levels) (maybe hypotheses (\level -> (fieldLevel, level) : hypotheses) hypothesis) continue

-- a field whose index pattern nameth a constructor is split at once by its
-- own family's eliminator, before the later fields are bound.
splitField :: K.Environment -> Scope -> Int -> N.Value -> IndexPattern -> (Scope -> N.Value -> N.Value -> Elaboration (Term, Set.Set Int)) -> Elaboration (Term, Set.Set Int)
splitField environment current target result (IndexConstructor wanted subpatterns) continue = do
  let domain = contextType current target
  Split {..} <- columnFamily environment domain
  unless (null splitIndices) (E.failure "an index pattern cannot match a value of an indexed family")
  levels <- E.freshUniverses splitEliminator
  parameterTerms <- traverse (quoteFolded current) splitParameters
  annotation <- quoteFolded current domain
  resultTerm <- quoteFolded current result
  let motive = Core.Lambda Explicit annotation (abstractLevels (depth current) [target] resultTerm)
  (prefix, prefixType) <- eliminatorPrefix current Split {..} levels parameterTerms motive (columnValue current target) Nothing
  ((applied, _), used) <-
    applyMethods environment current splitInfo (prefix, prefixType) (own Split {..}) (trivialMethod current)
  pure (Apply Explicit applied (localTerm current target), used)
  where
    own Split {splitLevels, splitParameters} constructor fields methodType =
      let patterns = if constructor == wanted then map Just subpatterns else []
       in bindFields environment current methodType fields patterns [] [] \inner fieldLevels _ branchType ->
            continue inner (constructorValue constructor splitLevels splitParameters (zip (map fieldPlicity fields) (map (columnValue inner) fieldLevels))) branchType
splitField _ _ _ _ IndexVariable {} _ = E.failure "invalid forced index field"
