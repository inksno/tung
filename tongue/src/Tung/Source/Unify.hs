{-# LANGUAGE RankNTypes #-}

-- | typed contextual inference holes, in the elaboration monad. solutions
-- abstract a rigid telescope; the independent kernel never accepteth these
-- temporary terms. the monad liveth in the source layer, not the core, since
-- it carrieth source spans and failures. the kernel environment stayeth an
-- explicit argument, not monad state, because constructor recognition and
-- instance-pattern comparison are pure and run outside the monad.
--
-- resolved checking references are collected here before inference or
-- evaluation can erase them. `trial` snapshotteth holes, universes, and
-- resolved references, and a failed trial restoreth all three. `recover`
-- keepeth inference state so encountered holes show goals and contexts after
-- failure, while speculative attempts still restore theirs.
--
-- the module stayeth whole, as one mutually recursive group: creating metas,
-- unification, pruning, and solving call one another, and even registering an
-- instance goal or reading a meta's type may solve postponed equations. only
-- its state primitives could move out, and the group would remain.
module Tung.Source.Unify
  ( Elaboration,
    termHoles,
    metaSpine,
    blockedComputation,
    runElaboration,
    recover,
    failure,
    raise,
    fromEither,
    freshLevel,
    freshLevels,
    nameLevels,
    namedLevel,
    freshUniverses,
    provisional,
    recordLevelOrigin,
    newMeta,
    newMetaWithout,
    evaluate,
    evaluateGlued,
    instantiate,
    quote,
    quoteFolded,
    quoteSignature,
    normalised,
    resolver,
    force,
    ensurePi,
    unify,
    fillChecked,
    approximate,
    approximateFlexible,
    zonk,
    unsolved,
    mentionsHole,
    findInstance,
    recordInstance,
    infer,
    typeOf,
    operations,
    attempt,
    located,
    speculate,
    trial,
    orElse,
    repeatProgress,
    InstanceGoal (..),
    addInstanceGoal,
    markCarriers,
    takeInstanceGoals,
    HoleSite (..),
    recordHole,
    takeHoles,
    takeReferences,
    recordResolved,
    recordName,
    takeNames,
  )
where

import Control.Applicative ((<|>))
import Control.Monad (filterM, foldM, forM, mfilter, replicateM, unless, when, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT, catchE, runExceptT, throwE, withExceptT)
import Control.Monad.Trans.State.Strict (State, StateT, runState, runStateT)
import Control.Monad.Trans.State.Strict qualified as State
import Data.Containers.ListUtils (nubOrd)
import Data.Foldable (toList)
import Data.Functor ((<&>))
import Data.Functor.Const (Const (..))
import Data.List (find, isPrefixOf, partition, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing, listToMaybe)
import Data.Set qualified as Set
import Data.Traversable (mapAccumM)
import Tung.Core.Check qualified as K
import Tung.Core.Interval qualified as I
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (SymbolId)
import Tung.Primitive (HostBinding (..), HostSignature (..), pureOperation)
import Tung.Source.Error qualified as Error
import Tung.Source.Level (conflict)
import Tung.Source.Render (renderMismatchWith)
import Tung.Source.Value qualified as V
import Tung.Token (SourceFailure (..), SourceSpan)

data MetaEntry = MetaEntry
  { metaDomains :: [Term],
    metaTarget :: Term,
    metaSolution :: Maybe Term
  }

-- the captured telescope is stored once; arity and the closed type cannot drift.
metaArity :: MetaEntry -> Int
metaArity = length . metaDomains

metaType :: MetaEntry -> Term
metaType MetaEntry {..} = foldr (Pi Explicit) metaTarget metaDomains

data Equation = Equation Int K.Context N.Value N.Value

data Inference = Inference
  { displaySymbol :: SymbolId -> String,
    -- the definitions in scope.
    inferenceGlobals :: Globals,
    nextLevel :: Int,
    nextMeta :: Int,
    nextEquation :: Int,
    metaEntries :: Map.Map Int MetaEntry,
    pendingEquations :: [Equation],
    checkingSolutions :: Set.Set Int,
    solutionVersion :: Int,
    -- every pending equation was attempted after this solution version.
    retriedVersion :: Int,
    -- a candidate that could not settle, and the unsolved holes it waiteth on.
    unsettled :: Map.Map Int (Term, Set.Set Int),
    retryingEquations :: Bool,
    instanceGoals :: [InstanceGoal],
    -- holes that an instance goal mentioned, such as a class carrier `?F`.
    -- instance search and approximation solve them, not abstraction.
    carriers :: Set.Set Int,
    -- each `sorry` checked so far, newest first, for goal display.
    holeSites :: [HoleSite],
    -- checked input references survive normalisation of annotations and
    -- local bindings. speculative trials roll them back with their solutions.
    checkedReferences :: Set.Set SymbolId,
    -- each written name resolved to a global, by its span, and whether that
    -- global nameth a type, newest first. speculative trials roll them back
    -- with their solutions.
    resolvedNames :: [(SourceSpan, SymbolId, Bool)],
    -- the written `*` or global that each universe hole came from, by the
    -- hole's index, for an inconsistency to name.
    levelOrigins :: Map.Map Int (SourceSpan, String),
    -- what is known of an equation's parts, while it is unified.
    comparison :: Maybe Comparison,
    -- the declaration's written level names, each a rigid universe parameter.
    levelNames :: Map.Map String Int,
    -- the dictionaries that instance search found for goals without holes.
    foundInstances :: Map.Map InstanceKey Term
  }

-- a goal without holes and the requirements in its context, each with its
-- place, all without the universe levels of globals. locals are counted from
-- the outermost, so that a goal is known again beneath more binders. the
-- places keep a remembered dictionary from naming a local that is not there.
type InstanceKey = (Term, [(Int, Term)])

-- pairs of an equation's parts, each at its context's depth.
data Comparison = Comparison
  { -- the depth of the equation's own context.
    comparisonDepth :: Int,
    -- the hole-free sides found unequal, with their failure.
    unequal :: Map.Map (Int, Term, Term) SourceFailure,
    -- by solution version, the applications of one definition whose inputs
    -- did not settle them.
    unsettledSpines :: Map.Map Int (Set.Set (Int, Term, Term))
  }

-- a `sorry` with its source span, context, local names (innermost first),
-- and expected type.
data HoleSite = HoleSite
  { holeSpan :: Maybe SourceSpan,
    holeContext :: K.Context,
    holeNames :: [Maybe String],
    holeGoal :: N.Value
  }

-- an implicit input whose type is a class is solved by instance search. the
-- hole stayeth open until the caller's search assigneth it.
data InstanceGoal = InstanceGoal
  { goalHole :: N.Value,
    goalContext :: K.Context,
    goalType :: N.Value
  }

-- a failed declaration retaineth its goal sites for diagnostics. speculative
-- checking still restoreth both states explicitly in `trial`.
type Elaboration = ExceptT SourceFailure (StateT Inference (State U.Universes))

runElaboration :: (SymbolId -> String) -> Globals -> Elaboration a -> Either SourceFailure (a, [Constraint])
runElaboration display globals action =
  let ((result, _), constraints) = runState (runStateT (runExceptT action) initial) (U.universes [])
   in (,U.universeConstraints constraints) <$> result
  where
    initial = Inference display globals 0 0 0 Map.empty [] Set.empty 0 0 Map.empty False [] Set.empty [] Set.empty [] Map.empty Nothing Map.empty Map.empty

-- recover a diagnostic within the same inference state, without producing a
-- checked term. callers may render the goals already encountered.
recover :: Elaboration a -> Elaboration (Either SourceFailure a)
recover action = catchE (Right <$> action) (pure . Left)

get :: Elaboration Inference
get = lift State.get

put :: Inference -> Elaboration ()
put = lift . State.put

modify' :: (Inference -> Inference) -> Elaboration ()
modify' = lift . State.modify'

recordResolved :: SourceSpan -> SymbolId -> Bool -> Elaboration ()
recordResolved span symbol namesType =
  modify' (\state -> state {resolvedNames = (span, symbol, namesType) : resolvedNames state})

-- a global nameth a type when its type, after its inputs, is a sort; the
-- editor coloureth a name by it, which syntax alone cannot tell.
recordName :: SourceSpan -> SymbolId -> Elaboration ()
recordName span symbol = do
  globals <- currentGlobals
  let namesType = maybe False (returnsSort . definitionType) (Map.lookup symbol globals)
  recordResolved span symbol namesType

-- the names resolved so far, oldest first.
takeNames :: Elaboration [(SourceSpan, SymbolId, Bool)]
takeNames = reverse . resolvedNames <$> get

takeReferences :: Elaboration (Set.Set SymbolId)
takeReferences = checkedReferences <$> get

recordReferences :: Term -> Elaboration ()
recordReferences term = modify' (\state -> state {checkedReferences = Set.union (checkedReferences state) (Set.fromList (termReferences term))})

addInstanceGoal :: InstanceGoal -> Elaboration ()
addInstanceGoal goal = modify' (\state -> state {instanceGoals = goal : instanceGoals state})

findInstance :: InstanceKey -> Elaboration (Maybe Term)
findInstance key = Map.lookup key . foundInstances <$> get

recordInstance :: InstanceKey -> Term -> Elaboration ()
recordInstance key term = modify' (\state -> state {foundInstances = Map.insert key term (foundInstances state)})

-- the unsolved holes in a new instance goal's type are carriers.
markCarriers :: K.Context -> N.Value -> Elaboration ()
markCarriers context ty = do
  term <- quoteFolded (K.contextDepth context) ty
  modify' (\state -> state {carriers = Set.union (Set.fromList (termHoles term)) (carriers state)})

recordHole :: HoleSite -> Elaboration ()
recordHole site = modify' (\state -> state {holeSites = site : holeSites state})

-- the holes recorded so far, oldest first. both lists are stored in
-- reverse, so adding one taketh constant time.
takeHoles :: Elaboration [HoleSite]
takeHoles = lift (State.state \state -> (reverse (holeSites state), state {holeSites = []}))

takeInstanceGoals :: Elaboration [InstanceGoal]
takeInstanceGoals = lift (State.state \state -> (reverse (instanceGoals state), state {instanceGoals = []}))

-- retain the innermost failing expression's location through source context
-- and speculative checking. the kernel needeth no source-location dependency.
located :: SourceSpan -> Elaboration a -> Elaboration a
located span = withExceptT (\message -> message {failureSpan = failureSpan message <|> Just span})

-- run an action and keep its effects only if it succeedeth. instance search
-- useth this to try candidates without leaking a failed unification.
attempt :: Elaboration a -> Elaboration (Maybe a)
attempt action = speculate action >>= traverse (uncurry (<$))

-- run an action without keeping its effects. a success returneth the result and
-- an action that keepeth them, so a search runneth each candidate once.
speculate :: Elaboration a -> Elaboration (Maybe (a, Elaboration ()))
speculate = fmap (either (const Nothing) Just) . trial

-- retain a rejected candidate's reason for source diagnostics, without
-- committing its metavariable or universe state. pairs found unequal stay
-- known, since their sides have no hole for the trial to have solved, and so
-- do spines found unsettled before the trial solved a hole and dictionaries
-- found, which hold no hole either.
trial :: Elaboration a -> Elaboration (Either SourceFailure (a, Elaboration ()))
trial action = do
  inference <- get
  constraints <- lift (lift State.get)
  let ((result, inference'), constraints') = runState (runStateT (runExceptT action) inference) constraints
  put inference {comparison = earlier (solutionVersion inference) <$> comparison inference', foundInstances = foundInstances inference'}
  pure ((,put inference' >> lift (lift (State.put constraints'))) <$> result)
  where
    earlier version known = known {unsettledSpines = Map.takeWhileAntitone (<= version) (unsettledSpines known)}

-- shared fixed-point scheduling. each phase retaineth its own queue and
-- progress rule; no last-resort search is moved before ordinary constraints.
repeatProgress :: (Monad m) => m Bool -> m ()
repeatProgress step = step >>= \progressed -> when progressed (repeatProgress step)

failure :: String -> Elaboration a
failure = either raise pure . Error.failure

-- rethrow a speculative failure without losing its source location.
raise :: SourceFailure -> Elaboration a
raise = throwE

fromEither :: Either String a -> Elaboration a
fromEither = either raise pure . Error.fromString

freshLevel :: Elaboration Level
freshLevel = do
  index <- nextLevel <$> get
  modify' (\state -> state {nextLevel = index + 1})
  pure (LMeta index)

freshLevels :: Int -> Elaboration [Level]
freshLevels count = replicateM count freshLevel

nameLevels :: Map.Map String Int -> Elaboration ()
nameLevels names = modify' (\state -> state {levelNames = names})

-- a written level name is the universe parameter its declaration gave it.
namedLevel :: String -> Elaboration (Maybe Level)
namedLevel name = fmap LParam . Map.lookup name . levelNames <$> get

recordLevelOrigin :: SourceSpan -> String -> Level -> Elaboration ()
recordLevelOrigin span what = \case
  LMeta index -> modify' (\state -> state {levelOrigins = Map.insertWith (\_ older -> older) index (span, what) (levelOrigins state)})
  _ -> pure ()

-- a universe constraint of the source. when no assignment meeteth it, the
-- failure nameth where the holes of a least conflicting set were written.
oblige :: Constraint -> Elaboration ()
oblige constraint = do
  current <- lift (lift State.get)
  unless (U.hasConstraint constraint current || U.trivial constraint) case U.constrain constraint current of
    Just constrained -> lift (lift (State.put constrained))
    Nothing -> do
      origins <- levelOrigins <$> get
      let holes = [index | held <- constraint : conflict constraint current, level <- constraintLevels held, LMeta index <- Set.toList (levelAtoms level)]
          related = sortOn fst (nubOrd [origin | index <- holes, Just origin <- [Map.lookup index origins]])
          message
            | null related = "inconsistent universe constraints"
            | otherwise = "inconsistent universe constraints: a universe would contain itself through these universes:"
      raise (SourceFailure Nothing message related)

-- fresh universe levels for each of a global's universe parameters.
freshUniverses :: SymbolId -> Elaboration [Level]
freshUniverses symbol =
  currentGlobals >>= maybe (failure "missing global definition") (freshLevels . definitionUniverses) . Map.lookup symbol

entry :: Int -> Elaboration MetaEntry
entry identity = get >>= maybe (failure "unknown term inference hole") pure . Map.lookup identity . metaEntries

-- a hole applied to as many inputs as its telescope holdeth.
entryApplied :: Int -> [a] -> Elaboration MetaEntry
entryApplied identity arguments = do
  meta <- entry identity
  unless (length arguments == metaArity meta) (failure "wrong term inference telescope arity")
  pure meta

resolver :: Elaboration N.MetaResolver
resolver = do
  entries <- metaEntries <$> get
  pure (\identity -> maybe (N.broken "unknown term inference hole") metaSolution (Map.lookup identity entries))

currentGlobals :: Elaboration Globals
currentGlobals = inferenceGlobals <$> get

-- a definition known only while its declaration group is elaborated, as an
-- earlier constructor that a later one's path nameth.
provisional :: SymbolId -> Definition -> Elaboration ()
provisional name definition = modify' \state -> state {inferenceGlobals = Map.insert name definition (inferenceGlobals state)}

-- the hole solutions and definitions that normalisation readeth.
normaliser :: Elaboration N.Normaliser
normaliser = N.openNormaliser <$> resolver <*> currentGlobals

-- run a normalisation with the current hole solutions and definitions.
normalised :: (N.Normaliser -> a) -> Elaboration a
normalised use = use <$> normaliser

evaluate :: K.Context -> Term -> Elaboration N.Value
evaluate context term = recordReferences term >> evaluateRecorded context term

evaluateRecorded :: K.Context -> Term -> Elaboration N.Value
evaluateRecorded K.Context {contextValues} term = normalised \normal -> N.evaluateWith normal contextValues term

-- a value whose definitions stay folded until forced, for an argument that
-- only instantiateth a codomain.
evaluateGlued :: K.Context -> Term -> Elaboration N.Value
evaluateGlued context term = recordReferences term >> evaluateGluedRecorded context term

evaluateGluedRecorded :: K.Context -> Term -> Elaboration N.Value
evaluateGluedRecorded K.Context {contextValues} term = normalised \normal -> N.evaluateGlued normal contextValues term

instantiate :: N.Closure -> N.Value -> Elaboration N.Value
instantiate closure argument = normalised \normal -> N.instantiateWith normal closure argument

quote :: Int -> N.Value -> Elaboration Term
quote depth value = normalised \normal -> N.quoteWith normal depth value

-- the same value with definitions kept by name, for terms that are evaluated
-- again, such as motives.
quoteFolded :: Int -> N.Value -> Elaboration Term
quoteFolded depth value = normalised \normal -> N.quoteFoldedWith normal depth value

-- a value whose head is a solved hole, as the solution applied glued.
glued :: N.Value -> Elaboration N.Value
glued value = normalised (`N.solvedGluedWith` value) >>= maybe (pure value) glued

quoteSignature :: Int -> N.Value -> Elaboration Term
quoteSignature depth value = normalised \normal -> N.quoteSignatureWith normal depth value

-- whether two values quote alike with definitions kept by name.
foldedEqual :: Int -> N.Value -> N.Value -> Elaboration Bool
foldedEqual depth left right = normalised \normal -> V.foldedEqualWith normal depth left right

force :: N.Value -> Elaboration N.Value
force value = normalised (`N.forceWith` value)

-- a term's references are recorded once, before it is walked.
operations :: K.Checking Elaboration
operations =
  K.Checking
    { K.trustCheck = False,
      K.failCheck = failure,
      K.liftCheck = fromEither,
      K.evaluateCheck = evaluateRecorded,
      K.argumentCheck = evaluateGluedRecorded,
      -- an inferred codomain keepeth its definitions folded.
      K.quoteCheck = quoteFolded,
      K.instantiateCheck = instantiate,
      K.forceCheck = force,
      K.convertCheck = unify,
      K.constrainCheck = oblige,
      K.inferMetaCheck = inferMeta,
      K.definitionCheck = \name -> Map.lookup name <$> currentGlobals
    }

infer :: K.Context -> Term -> Elaboration N.Value
infer context term = recordReferences term >> K.inferTermWith operations context term

-- a built term's type, read without checking its parts again. the kernel
-- checketh the finished definition. a term whose universes are still to be
-- solved from its parts, as an eliminator's prefix, needeth 'infer'.
typeOf :: K.Context -> Term -> Elaboration N.Value
typeOf context term = recordReferences term >> K.inferTermWith operations {K.trustCheck = True} context term

-- definitions are already substituted in semantic contexts. only distinct
-- rigid levels are captured, so aliases neither duplicate nor invent binders.
newMeta :: K.Context -> N.Value -> Elaboration (Term, N.Value)
newMeta context = newMetaWithout context []

-- a hole that cannot depend on the given locals, such as a match's result
-- type, which must not mention the values it matcheth.
newMetaWithout :: K.Context -> [Int] -> N.Value -> Elaboration (Term, N.Value)
newMetaWithout K.Context {..} excluded expected = do
  captures <- forM (zip contextValues contextTypes) \(value, ty) -> do
    forced <- force value
    pure case forced of
      N.VNeutral (N.NLocal level) | level `notElem` excluded -> Just (level, (forced, ty))
      _ -> Nothing
  let telescope = Map.toAscList (Map.fromList (catMaybes captures))
      originalDepth = length contextTypes
      values = map (fst . snd) telescope
      mapping = Map.fromList (zip (map fst telescope) [0 ..])
  domains <- forM (zip [0 ..] telescope) \(position, (_, (_, ty))) ->
    quoteFolded originalDepth ty >>= fromEither . rename originalDepth position (Map.filter (< position) mapping)
  annotation <- quoteFolded originalDepth expected >>= fromEither . rename originalDepth (length telescope) mapping
  -- the domains are the context's own types, so only the target is checked;
  -- inferring the whole telescope would recheck every captured type.
  inner <- foldM (\current domain -> K.bind current <$> evaluate current domain) K.emptyContext domains
  kind <- infer inner annotation >>= force
  case kind of
    N.VSort _ -> pure ()
    _ -> failure "term inference hole requireth a type"
  identity <- allocate domains annotation
  arguments <- traverse (quote originalDepth) values
  pure (Meta identity arguments, N.VNeutral (N.NMeta identity values))

-- a fresh unsolved hole over a telescope.
allocate :: [Term] -> Term -> Elaboration Int
allocate domains target = do
  identity <- nextMeta <$> get
  modify' (\state -> state {nextMeta = identity + 1, metaEntries = Map.insert identity (MetaEntry domains target Nothing) (metaEntries state)})
  pure identity

inferMeta :: K.Context -> Int -> [Term] -> Elaboration N.Value
inferMeta context identity arguments = do
  meta <- entryApplied identity arguments
  ty <- evaluate K.emptyContext (metaType meta)
  foldM apply ty arguments
  where
    apply ty argument =
      force ty >>= \case
        N.VPi Explicit domain codomain -> do
          actual <- infer context argument
          unify context actual domain
          value <- evaluate context argument
          instantiate codomain value
        _ -> failure "invalid term inference telescope"

-- unknown function types are expanded in their own creation telescope. newer
-- caller binders must not enter the domains of these fresh component holes.
ensurePi :: Plicity -> N.Value -> Elaboration (N.Value, N.Closure)
ensurePi plicity value =
  force value >>= \case
    N.VPi expected domain codomain
      | plicity == expected -> pure (domain, codomain)
      | otherwise -> failure "implicit and explicit arguments do not match"
    N.VNeutral (N.NMeta identity arguments) -> do
      MetaEntry {..} <- entryApplied identity arguments
      pattern <- rigidLevels arguments
      when (isNothing pattern) (failure "nonpattern function type inference requireth an annotation")
      (context, domains) <- mapAccumM telescope K.emptyContext metaDomains
      kind <- evaluate context metaTarget
      force kind >>= \case
        N.VSort _ -> pure ()
        _ -> failure "unknown function type is not a type"
      domainLevel <- freshLevel
      (domain, domainValue) <- newMeta context (N.VSort domainLevel)
      codomainLevel <- freshLevel
      (codomain, _) <- newMeta (K.bind context domainValue) (N.VSort codomainLevel)
      commit identity (foldr (Lambda Explicit) (Pi plicity domain codomain) domains)
      retry
      force value >>= \case
        N.VPi _ actualDomain actualCodomain -> pure (actualDomain, actualCodomain)
        _ -> failure "function inference did not produce a product"
    _ -> failure "application requireth a function"
  where
    telescope context annotation = do
      domain <- evaluate context annotation
      domainTerm <- quote (K.contextDepth context) domain
      pure (K.bind context domain, domainTerm)

unify :: K.Context -> N.Value -> N.Value -> Elaboration ()
unify context left right = unifyOrPostpone context left right >> retry

-- an equation that cannot be decided now waiteth for a hole's solution.
unifyOrPostpone :: K.Context -> N.Value -> N.Value -> Elaboration ()
unifyOrPostpone context left right = do
  solved <- unifyNow context left right
  unless solved (modify' \state -> state {nextEquation = nextEquation state + 1, pendingEquations = Equation (nextEquation state) context left right : pendingEquations state})

-- an equation's first call remembereth, until it returneth, which pairs of
-- its parts were unequal: unfolding `(a -) + (a + e)` against
-- `(a -) + (a + c)` copieth `a + e` and `a + c` into every field of the
-- rational, integer, and natural models, and each copy would be compared
-- again, as lean's definitional-equality cache avoideth.
unifyNow :: K.Context -> N.Value -> N.Value -> Elaboration Bool
unifyNow context waitingLeft waitingRight = do
  outer <- comparison <$> get
  let base = maybe depth comparisonDepth outer
      close = when (isNothing outer) (modify' \state -> state {comparison = Nothing})
  when (isNothing outer) (modify' \state -> state {comparison = Just (Comparison depth Map.empty Map.empty)})
  -- a side that waited on a hole is read as the hole's solution applied
  -- glued: forced, `(u + u) + a` from a solved motive would unfold `+` into
  -- the rational implementation, and both sides be compared there.
  left <- glued waitingLeft
  right <- glued waitingRight
  -- the sides are quoted only to look up a pair while some are remembered,
  -- or to remember one that failed: a correct proof rarely faileth, and
  -- quoting every equation's sides took most of `real.tung`'s check.
  let unfolding = isJust (constantHead left) || isJust (constantHead right)
      quoted = (depth,,) <$> quoteFolded depth left <*> quoteFolded depth right
  known <- maybe Map.empty unequal . comparison <$> get
  key <- if unfolding && not (Map.null known) then Just <$> quoted else pure Nothing
  result <- case key >>= (`Map.lookup` known) of
    Just problem -> close >> raise problem
    Nothing -> catchE (unifyUnremembered context left right) \problem -> do
      -- only a mismatch is a fact about the sides; a universe conflict
      -- dependeth on the constraints so far.
      when (unfolding && "cannot unify" `isPrefixOf` failureMessage problem) do
        pair@(_, one, other) <- maybe quoted pure key
        when (remembered base [one, other]) $
          learn \facts -> facts {unequal = Map.insert pair problem (unequal facts)}
      close
      raise problem
  close
  pure result
  where
    depth = K.contextDepth context
    -- a pair is remembered when a side may unfold, neither side hath a hole,
    -- and neither nameth a local bound inside the equation: two binders at
    -- one depth may have different types, and a fieldless type's values are
    -- all equal. a pair never remembered is never found.
    remembered base sides = all (null . termHoles) sides && all (all (>= depth - base) . freeIndices) sides

learn :: (Comparison -> Comparison) -> Elaboration ()
learn fact = modify' \state -> state {comparison = fact <$> comparison state}

unifyUnremembered :: K.Context -> N.Value -> N.Value -> Elaboration Bool
unifyUnremembered context left right = do
  -- two applications of one constant with the same folded arguments are
  -- equal without unfolding either, which mattereth for a host operation
  -- whose model unfoldeth deeply.
  same <- case (constantHead left, constantHead right) of
    (Just one, Just other) | one == other -> foldedEqual (K.contextDepth context) left right
    _ -> pure False
  pure same `orElse` sameSpines left right `orElse` sameField left right `orElse` do
    meeting left right >>= \case
      Just (one, other) -> unifyNow context one other
      Nothing -> unifyForced context left right
  where
    -- two projections of one field of folded values are equal when the
    -- values are, as two applications of one definition are; forced, each
    -- is a field of the eliminator its value is stuck in.
    sameField one other = case (one, other) of
      (N.VGluedField index record _, N.VGluedField otherIndex otherRecord _)
        | index == otherIndex ->
            speculate (unifyNow context record otherRecord) >>= \case
              Just (True, keep) -> True <$ keep
              _ -> pure False
      _ -> pure False
    -- a folded side that unfoldeth, one definition at a time, to the other
    -- side's head meeteth it there, as lean's lazy delta reduction doth: two
    -- routes to one bizen are then equal without either dictionary, and the
    -- proofs of its laws, being taken apart. a folded field is a head too:
    -- an accessor `reciprocal.main` unfoldeth to one, and a parent
    -- `p.0` of a bizen's dictionary unfoldeth to the parent's bizen.
    meeting left right = case (headOf left, headOf right) of
      (Just one, Just other)
        | one /= other ->
            reach one right >>= \case
              Just unfolded -> pure (Just (left, unfolded))
              Nothing -> reach other left >>= maybe (third left right) (pure . Just . (,right))
        -- one field of two unlike values, as the `order` that a type's bizens
        -- of two classes each hold: both unfold to the bizen that each
        -- nameth, though one may take more steps, where forcing would open its
        -- proofs. where nothing is shared, each side taketh one step.
        | Right _ <- one -> shared left right >>= maybe steps (pure . Just)
      _ -> pure Nothing
      where
        steps = do
          unfolded <- normalised (`N.unfoldOnceWith` left)
          otherUnfolded <- normalised (`N.unfoldOnceWith` right)
          pure if isJust unfolded || isJust otherUnfolded then Just (fromMaybe left unfolded, fromMaybe right otherUnfolded) else Nothing
    -- two routes may also meet at a third definition, as a bizen and a
    -- dictionary's parent that one function giveth. the inputs there may
    -- still differ, by a requirement's unfilled dictionary.
    third left right = do
      values <- unfoldings left
      others <- unfoldings right
      pure $ listToMaybe [(value, other) | (Just name, value) <- values, Just other <- [lookup (Just name) others]]
    -- the first forms that the unfoldings of two folded values share but for
    -- universe levels, which the equation between the two then fixeth.
    shared left right = do
      forms <- unfoldings left >>= traverse formed
      others <- unfoldings right >>= traverse formed
      pure $ listToMaybe [(value, other) | (form, value) <- forms, Just other <- [lookup form others]]
    formed (_, value) = (,value) . mapLevels (const LZero) <$> quoteFolded (K.contextDepth context) value
    -- a value and what it unfoldeth to, one definition at a time, by heads.
    unfoldings value = case headOf value of
      Nothing -> pure []
      name -> ((name, value) :) <$> (normalised (`N.unfoldOnceWith` value) >>= maybe (pure []) unfoldings)
    reach name value = case headOf value of
      Just head | head == name -> pure (Just value)
      _ -> normalised (`N.unfoldOnceWith` value) >>= maybe (pure Nothing) (reach name)
    headOf = \case
      N.VGluedField index _ _ -> Just (Right index)
      value -> Left . fst <$> constantHead value
    -- two applications of one definition are equal when their levels and
    -- inputs are, as lean trieth first; only when those differ is either
    -- unfolded. the attempt is kept when every equation it leaveth waiting
    -- hath a bizen requirement's unfilled dictionary as one side: instance
    -- search fixeth it once the types beside it are known, and dictionaries
    -- are coherent, so no guess is made. a side computing on a hole is
    -- unified by its inputs only against a computation stuck on a local, as
    -- `?m twice = b twice`, which unfolding never decideth; against anything
    -- else the equation waiteth, as `?y erase = right erase` doth until later
    -- inputs fix `?y`, for `right erase` computeth and equating the inputs
    -- would be a guess.
    -- when the inputs settle nothing, the unfolded sides are compared, whose
    -- parts are often the same inputs. tried again there, each level would
    -- double the work of the next, so a vain attempt is remembered until a
    -- hole is solved.
    sameSpines left right =
      currentGlobals >>= \globals -> case (constantSpine globals left, constantSpine globals right) of
        (Just (name, levels, spine), Just (other, otherLevels, otherSpine))
          | name == other,
            length levels == length otherLevels,
            map fst spine == map fst otherSpine -> do
              before <- solutionVersion <$> get
              tried <- maybe Set.empty (Map.findWithDefault Set.empty before . unsettledSpines) . comparison <$> get
              let pair = (K.contextDepth context,,) <$> quoteFolded (K.contextDepth context) left <*> quoteFolded (K.contextDepth context) right
                  vain = pair >>= \sides -> False <$ learn \facts -> facts {unsettledSpines = Map.insertWith Set.union before (Set.singleton sides) (unsettledSpines facts)}
              known <- if Set.null tried then pure False else (`Set.member` tried) <$> pair
              if known
                then pure False
                else do
                  firstNew <- nextEquation <$> get
                  outcome <- speculate do
                    mapM_ oblige (zipWith LevelEqual levels otherLevels)
                    zipWithM_ (\(_, one) (_, another) -> unifyOrPostpone context one another) spine otherSpine
                    -- an earlier input may wait on a hole that a later one solved.
                    waiting <- pendingEquations <$> get
                    let (fresh, older) = partition (\(Equation number _ _ _) -> number >= firstNew) waiting
                    modify' \state -> state {pendingEquations = older}
                    mapM_ (\(Equation _ current one another) -> unifyOrPostpone current one another) (reverse fresh)
                    Inference {pendingEquations, instanceGoals, solutionVersion} <- get
                    let dictionaries = [identity | InstanceGoal {goalHole = N.VNeutral (N.NMeta identity _)} <- instanceGoals]
                        onDictionary value =
                          force value <&> \case
                            N.VNeutral neutral -> maybe False (`elem` dictionaries) (dictionaryHole neutral)
                            _ -> False
                    settled <- and <$> sequence [(||) <$> onDictionary one <*> onDictionary another | Equation number _ one another <- pendingEquations, number >= firstNew]
                    pure (settled, solutionVersion /= before)
                  case outcome of
                    Just ((True, solved), keep) -> do
                      guess <- if solved then guessing globals left right else pure False
                      if guess then vain else True <$ keep
                    _ -> vain
        _ -> pure False
    -- only an attempt that solved a hole can have guessed.
    guessing globals left right =
      (,) <$> stuckOn globals left <*> stuckOn globals right <&> \case
        (Just True, Just False) -> False
        (Just False, Just True) -> False
        (Just True, _) -> True
        (_, Just True) -> True
        _ -> False
    -- whether a side is a computation stuck on a hole, other than a
    -- requirement's dictionary, or stuck on a local.
    stuckOn globals value =
      force value >>= \case
        forced@(N.VNeutral neutral)
          | (headValue, _) <- N.neutralSpine neutral,
            isNothing (dictionaryHole headValue) ->
              blockedComputation context forced <&> \case
                True -> Just True
                False
                  | N.NGlobal name _ <- headValue, Just Definition {definitionBody} <- Map.lookup name globals, computes definitionBody -> Just False
                  | otherwise -> Nothing
        _ -> pure Nothing

-- a definition that computeth on its inputs: an eliminator or a host operation.
computes :: DefinitionBody -> Bool
computes = \case
  Eliminator {} -> True
  Host {} -> True
  _ -> False

-- a constant applied to its inputs, folded or neutral. a stuck eliminator
-- or host computation is no constant spine: it may wait on a hole, and its
-- inputs are not determined by its result.
constantSpine :: Globals -> N.Value -> Maybe (SymbolId, [Level], [(Plicity, N.Value)])
constantSpine globals = \case
  N.VGlued name levels spine _ -> Just (name, levels, spine)
  N.VConstant name levels spine
    | not (maybe False (computes . definitionBody) (Map.lookup name globals)) ->
        Just (name, levels, spine)
  _ -> Nothing

-- the hole a dictionary is, itself or through parent projections. an
-- application stuck on a hole is a computation, not a dictionary.
dictionaryHole :: N.Neutral -> Maybe Int
dictionaryHole = \case
  N.NMeta identity _ -> Just identity
  N.NField _ inner -> dictionaryHole inner
  _ -> Nothing

-- the constant at the head of a folded definition or a neutral application.
constantHead :: N.Value -> Maybe (SymbolId, [Level])
constantHead = \case
  N.VGlued name levels _ _ -> Just (name, levels)
  N.VConstant name levels _ -> Just (name, levels)
  _ -> Nothing

unifyForced :: K.Context -> N.Value -> N.Value -> Elaboration Bool
unifyForced context left right = do
  actual <- force left
  expected <- force right
  case (actual, expected) of
    (N.VSort u, N.VSort v) -> do
      unless (u == v) (oblige (LevelEqual u v))
      pure True
    (N.VInterval, N.VInterval) -> pure True
    (N.VIntervalValue point, N.VIntervalValue other) | point == other -> pure True
    (N.VPath family left right, N.VPath otherFamily otherLeft otherRight) -> do
      scoped unifyOrPostpone line family otherFamily
      unifyOrPostpone context left otherLeft
      True <$ unifyOrPostpone context right otherRight
    (N.VPathLambda body, N.VPathLambda otherBody) -> True <$ scoped unifyOrPostpone line body otherBody
    -- η: a path lambda equaleth a rigid path at the same variable.
    (N.VPathLambda body, other) | rigid other -> pathEta body other False
    (other, N.VPathLambda body) | rigid other -> pathEta body other True
    (N.VPi p domain body, N.VPi q otherDomain otherBody) | p == q -> binders domain body otherDomain otherBody
    (N.VLambda p domain body, N.VLambda q otherDomain otherBody) | p == q -> binders domain body otherDomain otherBody
    -- η: a lambda equaleth a rigid function applied to the same input.
    (N.VLambda p domain body, other) | rigid other -> eta p domain body other False
    (other, N.VLambda p domain body) | rigid other -> eta p domain body other True
    -- rigid neutrals are compared by congruence, which recurseth once per
    -- node; quoting both sides at every level would be quadratic. only
    -- applications of one hole are compared whole.
    (N.VNeutral _, N.VNeutral _)
      | Just (left, _) <- metaSpine actual,
        Just (right, _) <- metaSpine expected,
        left == right ->
          quotedEqual actual expected `orElse` flexible actual expected
      | otherwise -> do
          pairs <- alikeStuck actual expected
          case pairs of
            Just levels ->
              speculate (mapM_ (oblige . uncurry LevelEqual) levels) >>= \case
                Just ((), keep) -> True <$ keep
                Nothing -> flexible actual expected
            Nothing -> flexible actual expected
    _ -> flexible actual expected
  where
    depth = K.contextDepth context
    variable = N.VNeutral (N.NLocal depth)
    line = K.bindInterval context
    -- two closures' bodies at the next variable, equated under its binder.
    scoped equate inner body otherBody = do
      a <- instantiate body variable
      b <- instantiate otherBody variable
      equate inner a b
    -- a side found from one value and a side from the other, in their order.
    oriented flipped inner one other = True <$ if flipped then unify inner other one else unify inner one other
    sameNeutral one other = True <$ unify context (N.VNeutral one) (N.VNeutral other)
    -- equal folded forms have equal normal forms, which are far larger.
    quotedEqual one other = foldedEqual depth one other `orElse` ((==) <$> quote depth one <*> quote depth other)
    rigid value = case value of
      N.VNeutral _ -> isNothing (metaSpine value)
      _ -> False
    -- two computations stuck alike, each a field of a value or an eliminator,
    -- whose folded forms differ only in universe levels, as two occurrences
    -- of one relation lifted out of a quotient whose types are universe
    -- polymorphic. congruence would open their methods' closures node by
    -- node, each global's levels in a trial of its own.
    alikeStuck one other = do
      globals <- currentGlobals
      let stuck = \case
            N.VNeutral (N.NField _ _) -> True
            N.VConstant name _ _
              | Just Definition {definitionBody = Eliminator {}} <- Map.lookup name globals ->
                  True
            _ -> False
      if rigid one && rigid other && stuck one && stuck other
        then normalised \normal -> V.foldedAlikeWith normal depth one other
        else pure Nothing
    eta plicity domain body other flipped = do
      blocked <- blockedComputation context other
      if blocked
        then pure False
        else do
          lambdaSide <- instantiate body variable
          otherSide <- normalised \normal -> N.applyValueWith normal plicity other variable
          oriented flipped (K.bind context domain) lambdaSide otherSide
    -- the expansion taketh its endpoints from the lambda.
    pathEta body other flipped = do
      lambdaSide <- instantiate body variable
      left <- instantiate body (N.VIntervalValue I.Zero)
      right <- instantiate body (N.VIntervalValue I.One)
      otherSide <- normalised \normal -> N.pathApplyWith normal other (I.Variable depth) left right
      oriented flipped line lambdaSide otherSide
    binders domain body otherDomain otherBody = do
      unifyOrPostpone context domain otherDomain
      True <$ scoped unifyOrPostpone (K.bind context domain) body otherBody
    -- a hole is solved by the unforced other side, so the solution keepeth
    -- its definitions folded.
    flexible actual expected = case (metaSpine actual, metaSpine expected) of
      (Just (leftId, _), Just (rightId, _)) | leftId == rightId -> pure False
      (Just (identity, arguments), other) ->
        solvePattern context identity arguments right `orElse` case other of
          Just (otherIdentity, otherArguments) -> solvePattern context otherIdentity otherArguments left
          Nothing -> abstracted identity arguments expected actual expected
      (Nothing, Just (identity, arguments)) ->
        solvePattern context identity arguments left `orElse` abstracted identity arguments actual actual expected
      _ -> do
        blocked <- (||) <$> blockedComputation context actual <*> blockedComputation context expected
        if blocked
          then fieldOfHole actual expected `orElse` blockedEqual actual expected
          else structure actual expected
    -- a field of a hole, applied, equaleth the same field of a known value by
    -- that value and its inputs, as lean's first-order approximation of
    -- `@hom ?c ?i a b =?= @hom c i x y` or `?f.obj a =?= f.obj a` doth. a bizen
    -- requirement's dictionary meeteth any value without holes, since
    -- dictionaries are coherent; another hole meeteth only a value stuck on a
    -- local whose type is its own, as `?m twice = b twice` doth in
    -- `sameSpines`, which no unfolding decideth. the types are equated first,
    -- as two bundles' fields of one index need not agree. so `f →· g` with two
    -- categories in scope fixeth its dictionary by `f`'s morphism type, and a
    -- family `[@a: A; (a F.main) → (a G.main)]` fixeth the functors it
    -- nameth. it is a guess as lean's is: `(a ?F.main) → a` against
    -- `((b G.main) F.main) → b` taketh `F`, where `G ⟶· F` was meant.
    fieldOfHole one other = do
      goals <- instanceGoals <$> get
      let dictionaries = [identity | InstanceGoal {goalHole = N.VNeutral (N.NMeta identity _)} <- goals]
          member = \case
            N.VNeutral neutral | (N.NField index inner, spine) <- N.neutralSpine neutral -> Just (index, inner, map fst spine)
            _ -> Nothing
          meeting inner otherInner = case (dictionaryHole inner, dictionaryHole otherInner) of
            (Just hole, Nothing)
              | hole `elem` dictionaries -> Just (pure ())
              | N.NMeta identity arguments <- inner -> Just (sameType identity arguments otherInner)
            _ -> Nothing
          sameType identity arguments otherInner = do
            holeType <- traverse (quote depth) arguments >>= inferMeta context identity
            spineType context (N.VNeutral otherInner) >>= maybe (failure "a field not stuck on a local") (unify context holeType)
      case (member one, member other) of
        (Just (index, inner, plicities), Just (otherIndex, otherInner, otherPlicities))
          | index == otherIndex,
            plicities == otherPlicities,
            Just typed <- meeting inner otherInner <|> meeting otherInner inner ->
              speculate (typed >> congruent one other) >>= \case
                Just (True, keep) -> True <$ keep
                _ -> pure False
        _ -> pure False
    -- a blocked side's normal form keepeth the hole it waiteth on. a side
    -- whose folded form hath no hole cannot gain one by unfolding, so the
    -- equation waiteth without normalising either side, which for rational
    -- arithmetic on variables is huge.
    blockedEqual actual expected = do
      holes <- traverse (fmap (not . null . termHoles) . quoteFolded depth) [actual, expected]
      if and holes then quotedEqual actual expected else pure False
    -- η for a family with one constructor and no indices: its constructor
    -- applied to fields equaleth a rigid value by those fields; two
    -- applications of the constructor are compared by congruence.
    structure actual expected = do
      globals <- currentGlobals
      let fields = \case
            N.VNeutral neutral -> N.etaFields globals neutral
            _ -> Nothing
          byFields constructed other flipped = do
            let project index value = force (N.VNeutral (N.NField index other)) >>= oriented flipped context value
            zipWithM_ project [0 ..] constructed
            pure True
      case (fields actual, fields expected) of
        (Just constructed, Nothing) | rigid expected, N.VNeutral other <- expected -> byFields constructed other False
        (Nothing, Just constructed) | rigid actual, N.VNeutral other <- actual -> byFields constructed other True
        _ -> congruent actual expected
    -- occurrences are abstracted up to universe levels, so the solved sides
    -- are equated again.
    abstracted identity arguments rigidSide actual expected = do
      solved <- solveAbstraction context identity arguments rigidSide
      when solved (unify context actual expected)
      pure solved
    congruent (N.VNeutral (N.NLocal left)) (N.VNeutral (N.NLocal right)) | left == right = pure True
    -- applications of different values may still be equal by their type.
    congruent left@(N.VNeutral (N.NApply p function argument)) right@(N.VNeutral (N.NApply q otherFunction otherArgument)) | p == q = do
      trial (unify context (N.VNeutral function) (N.VNeutral otherFunction) >> unify context argument otherArgument) >>= \case
        Right ((), keep) -> True <$ keep
        Left problem -> orUnit left right (raise problem)
    congruent (N.VNeutral (N.NGlobal name levels)) (N.VNeutral (N.NGlobal otherName otherLevels))
      | name == otherName,
        length levels == length otherLevels = do
          mapM_ oblige (zipWith LevelEqual levels otherLevels)
          pure True
    congruent (N.VNeutral (N.NField index value)) (N.VNeutral (N.NField otherIndex otherValue)) | index == otherIndex = sameNeutral value otherValue
    congruent (N.VNeutral (N.NCoerce family from to value)) (N.VNeutral (N.NCoerce otherFamily otherFrom otherTo otherValue))
      | (from, to) == (otherFrom, otherTo) = alongLine family value otherFamily otherValue
    congruent (N.VNeutral (N.NCarry family from to value)) (N.VNeutral (N.NCarry otherFamily otherFrom otherTo otherValue))
      | (from, to) == (otherFrom, otherTo) = alongLine family value otherFamily otherValue
    congruent (N.VNeutral (N.NCompose ty from to cases base)) (N.VNeutral (N.NCompose otherTy otherFrom otherTo otherCases otherBase))
      | from == otherFrom,
        to == otherTo,
        map fst cases == map fst otherCases = do
          unify context ty otherTy
          zipWithM_ (\(_, side) (_, other) -> scoped unify line side other) cases otherCases
          True <$ unify context base otherBase
    congruent (N.VNeutral (N.NPathApply path point _ _)) (N.VNeutral (N.NPathApply otherPath otherPoint _ _)) | point == otherPoint = sameNeutral path otherPath
    congruent (N.VGlue base cases) (N.VGlue otherBase otherCases)
      | map caseFace cases == map caseFace otherCases = do
          unify context base otherBase
          True <$ zipWithM_ (\glued other -> zipWithM_ (unify context) (toList glued) (toList other)) cases otherCases
    congruent (N.VGlueIn base cases value) (N.VGlueIn otherBase otherCases otherValue)
      | map (caseFace . fst) cases == map (caseFace . fst) otherCases = do
          unify context base otherBase
          zipWithM_ (unify context) (map snd cases) (map snd otherCases)
          True <$ unify context value otherValue
    congruent (N.VNeutral (N.NUnglue _ cases value)) (N.VNeutral (N.NUnglue _ otherCases otherValue))
      | map caseFace cases == map caseFace otherCases = sameNeutral value otherValue
    congruent (N.VLiteral name value) (N.VLiteral otherName otherValue)
      | name == otherName,
        value == otherValue =
          pure True
    -- constructor-headed numeric indices expose holes in their fields;
    -- literal comparisons still take the constant-time case above.
    congruent literal@N.VLiteral {} neutral@N.VNeutral {}
      | N.VNeutral constructor <- N.constructorForm literal =
          congruent (N.VNeutral constructor) neutral
    congruent neutral@N.VNeutral {} literal@N.VLiteral {}
      | N.VNeutral constructor <- N.constructorForm literal =
          congruent neutral (N.VNeutral constructor)
    -- when a family with one constructor hath no fields, any two of its
    -- values are equal, which only their types can tell.
    congruent left right = orUnit left right do
      display <- displaySymbol <$> get
      -- both sides are forced at the head and keep their parts folded: normal
      -- forms of rational arithmetic on variables run to millions of nodes.
      failure =<< renderMismatchWith display depth <$> quoteFolded depth left <*> quoteFolded depth right
    alongLine family value otherFamily otherValue = do
      scoped unify line family otherFamily
      True <$ unify context value otherValue
    -- a value of a fieldless family is its constructor or stuck, so another
    -- shape answereth without inference; a local's type is read first.
    orUnit left right fallback = do
      globals <- currentGlobals
      let (first', second') = case right of
            N.VNeutral (N.NLocal _) -> (right, left)
            _ -> (left, right)
      unit <-
        if all (mayBeUnit globals) [left, right]
          then unitTyped first' >>= \known -> if known then unitTyped second' else pure False
          else pure False
      pure unit `orElse` fallback
    mayBeUnit globals = \case
      N.VNeutral neutral -> case N.neutralSpine neutral of
        (N.NGlobal name _, _)
          | Just Definition {definitionBody = DataConstructor owner _} <- Map.lookup name globals ->
              maybe False (\(_, _, count) -> count == 0) (N.etaFamily globals owner)
        _ -> True
      N.VGlued {} -> True
      N.VGluedField {} -> True
      _ -> False
    -- a neutral side's type is its head's type instantiated by the inputs
    -- it holdeth. otherwise inference decideth, keeping no effect; the folded
    -- term hath the same type and is far smaller than the normal form.
    unitTyped value =
      spineType context value >>= \case
        Just ty -> force ty >>= fieldless
        Nothing ->
          quoteFolded depth value >>= \term ->
            speculate (infer context term >>= force) >>= \case
              Just (ty, _) -> fieldless ty
              Nothing -> pure False
    fieldless = \case
      N.VConstant family _ _ ->
        currentGlobals <&> \globals -> maybe False (\(_, _, count) -> count == 0) (N.etaFamily globals family)
      _ -> pure False

-- the type of a neutral application whose head is a local or a global, read
-- from the head's type instantiated by the inputs the value holdeth, so no
-- input is quoted or inferred again.
spineType :: K.Context -> N.Value -> Elaboration (Maybe N.Value)
spineType context value = do
  globals <- currentGlobals
  let depth = K.contextDepth context
      headed = case value of
        N.VGlued name levels spine _ -> Just (Left (name, levels), spine)
        N.VNeutral neutral -> case N.neutralSpine neutral of
          (N.NGlobal name levels, spine) -> Just (Left (name, levels), spine)
          (N.NLocal level, spine) | level < depth -> Just (Right level, spine)
          _ -> Nothing
        _ -> Nothing
  headType <- case headed of
    Just (Left (name, levels), spine)
      | Just Definition {definitionType} <- Map.lookup name globals ->
          Just . (,spine) <$> normalised \normal -> N.gluedAt normal levels [] definitionType
    Just (Right level, spine) -> pure (Just (K.contextTypes context !! (depth - level - 1), spine))
    _ -> pure Nothing
  case headType of
    Just (ty, spine) -> foldM apply (Just ty) spine
    Nothing -> pure Nothing
  where
    apply (Just ty) (plicity, argument) =
      force ty >>= \case
        N.VPi expected _ codomain | expected == plicity -> Just <$> instantiate codomain argument
        _ -> pure Nothing
    apply Nothing _ = pure Nothing

-- whether a value still nameth an unsolved hole.
mentionsHole :: K.Context -> N.Value -> Elaboration Bool
mentionsHole context = fmap (not . null . termHoles) . quoteFolded (K.contextDepth context)

metaSpine :: N.Value -> Maybe (Int, [(Plicity, N.Value)])
metaSpine (N.VNeutral neutral)
  | (N.NMeta identity arguments, rest) <- N.neutralSpine neutral =
      Just (identity, map (Explicit,) arguments ++ rest)
metaSpine _ = Nothing

-- eliminators, projections, and native computations are not injective. a
-- meta in their inspected input may change the whole head after solving;
-- postpone its equation instead of equating the computation's arguments.
-- the value is forced already, and each inspected input is forced once on
-- the way down: forcing a stuck computation again re-reduceth its spine.
blockedComputation :: K.Context -> N.Value -> Elaboration Bool
blockedComputation context value = do
  globals <- currentGlobals
  case value of
    N.VNeutral neutral -> case N.neutralSpine neutral of
      (N.NField _ value, _) -> changing (N.VNeutral value)
      (N.NGlobal name _, arguments) -> case definitionBody <$> Map.lookup name globals of
        Just (Eliminator family)
          | Right (_, _, arity) <- eliminatorCounts globals family,
            (_, scrutinee) : _ <- drop (arity - 1) arguments ->
              changing scrutinee
        Just (Host "literal_case" _) | length arguments >= 6 -> anyM containsMeta (map snd (take 2 (drop 2 arguments)))
        Just (Host key _)
          | Just (HostBinding {hostSignature = HostSignature {..}}, _) <- pureOperation key,
            length arguments >= length hostVariables + length hostArguments ->
              anyM containsMeta (map snd (drop (length hostVariables) arguments))
        _ -> pure False
      _ -> pure False
    _ -> pure False
  where
    changing input = do
      actual <- force input
      case metaSpine actual of
        Just _ -> pure True
        _ -> blockedComputation context actual
    containsMeta = mentionsHole context

-- a pattern solution abstracts every distinct rigid argument, including extra
-- applications after the captured telescope. it is checked before committing.
solvePattern :: K.Context -> Int -> [(Plicity, N.Value)] -> N.Value -> Elaboration Bool
solvePattern context identity arguments right = do
  meta <- unassigned identity
  -- a folded solution nameth its definitions, so it stayeth small.
  patternSolution context identity meta arguments (quoteFolded (K.contextDepth context) right)
    >>= maybe (pure False) (settle identity)

-- the closed solution that giveth the hole applied to these arguments the
-- body, quoted in the context. there is none when the arguments are not
-- distinct locals, or when the body or a domain mentioneth another local.
patternSolution :: K.Context -> Int -> MetaEntry -> [(Plicity, N.Value)] -> Elaboration Term -> Elaboration (Maybe Term)
patternSolution context identity meta arguments quoted =
  rigidLevels (map snd arguments) >>= \case
    Nothing -> pure Nothing
    Just levels -> do
      let depth = K.contextDepth context
          mapping = Map.fromList (zip levels [0 ..])
      body <- quoted >>= prune depth mapping
      acyclic identity body
      case rename depth (length levels) mapping body of
        Left _ -> pure Nothing
        Right renamed -> do
          ty <- evaluate K.emptyContext (metaType meta)
          fmap (foldr (uncurry Lambda) renamed) <$> patternDomains depth mapping ty arguments

-- a hole that stood for an input checked later is filled by that input's
-- term, which was checked against the hole's own type, so it is not checked
-- again: inferring it anew would unfold a relation in its type, as `≈`, into
-- real arithmetic. the kernel rechecketh the final term. a hole solved
-- meanwhile, or no longer over distinct locals, is unified with the value,
-- which is evaluated only then: evaluating a proof runneth it.
fillChecked :: K.Context -> N.Value -> Term -> Elaboration N.Value -> Elaboration ()
fillChecked context hole term value = do
  forced <- force hole
  filled <- case metaSpine forced of
    Just (identity, arguments) -> do
      meta <- entry identity
      if isNothing (metaSolution meta) && length arguments == metaArity meta
        then
          patternSolution context identity meta arguments (pure term) >>= \case
            Nothing -> pure False
            Just solution -> do
              recordSolution identity meta solution
              True <$ retry
        else pure False
    Nothing -> pure False
  unless filled (value >>= unify context hole)

-- a hole of function type applied to inputs that are not all distinct
-- locals, as a predicate `?p b` meeting the goal of `rewrite`, is solved by
-- abstracting those inputs from the other side, as lean's `▸` doth. the side
-- is searched as written first and as a normal form second, so `first p`
-- is found inside `(first ‥ rest) sift p`. every abstracted input must
-- occur, neither side may hold an unsolved hole, and a carrier is left to
-- instance search. a candidate that the kernel rejecteth is no solution.
solveAbstraction :: K.Context -> Int -> [(Plicity, N.Value)] -> N.Value -> Elaboration Bool
solveAbstraction context identity arguments right = do
  meta@MetaEntry {..} <- entry identity
  carrier <- Set.member identity . carriers <$> get
  let (captured, extra) = splitAt (metaArity meta) arguments
  variables <- rigidLevels (map snd captured)
  forced <- traverse (force . snd) extra
  case variables of
    Just levels
      | not carrier,
        isNothing metaSolution,
        not (null extra) -> do
          -- a local not seen before is a pattern variable; any other input is
          -- abstracted.
          let classify (seen, targets) (position, value) = case value of
                N.VNeutral (N.NLocal level) | Map.notMember level seen -> (Map.insert level position seen, targets)
                _ -> (seen, targets ++ [(position, value)])
              (mapping, targets) = foldl classify (Map.fromList (zip levels [0 ..]), []) (zip [metaArity meta ..] forced)
          ty <- evaluate K.emptyContext (metaType meta)
          domains <- telescopeDomains (metaArity meta + length extra) ty
          case domains of
            Just binders
              | not (null targets),
                map fst (drop (metaArity meta) binders) == map fst extra ->
                  anyM (candidate mapping targets binders) [quoteFolded, quote]
            _ -> pure False
    _ -> pure False
  where
    depth = K.contextDepth context
    candidate mapping targets binders quoting = do
      body <- quoting depth right
      abstracted <- traverse (quoting depth . snd) targets
      let (abstraction, found) = abstractTerms abstracted body
          extended = Map.union mapping (Map.fromList [(depth + offset, position) | (offset, (position, _)) <- zip [0 ..] targets])
      case rename (depth + length targets) (length binders) extended abstraction of
        Right renamed
          | and found,
            all (null . termHoles) (body : abstracted) ->
              speculate (settle identity (foldr (uncurry Lambda) renamed binders)) >>= \case
                Just (True, keep) -> True <$ keep
                _ -> pure False
        _ -> pure False

-- the first domains of a closed type, each over the binders before it.
telescopeDomains :: Int -> N.Value -> Elaboration (Maybe [(Plicity, Term)])
telescopeDomains count = go 0
  where
    go position ty
      | position == count = pure (Just [])
      | otherwise =
          force ty >>= \case
            N.VPi plicity domain codomain -> do
              domainTerm <- quoteFolded position domain
              rest <- instantiate codomain (N.VNeutral (N.NLocal position)) >>= go (position + 1)
              pure (((plicity, domainTerm) :) <$> rest)
            _ -> pure Nothing

-- a hole in a solution may capture a local that the solved hole cannot see,
-- as `?f x` in `?t := ?f x` when `?t` hath no `x`. if the hole's type doth
-- not need that input, it is replaced by a fresh hole without it, and the
-- solution is quoted again. the body is quoted at `depth`; `mapping` holdeth
-- the levels the solution may mention.
prune :: Int -> Map.Map Int Int -> Term -> Elaboration Term
prune depth mapping body = case find (not . and . snd) (candidates body) of
  Nothing -> pure body
  Just (target, keeps) ->
    narrow target keeps >>= \case
      True -> requote
      False -> pure body
  where
    -- holes applied only to locals, each with which of its inputs may stay.
    candidates = getConst . traverseScoped collect
    collect bound (Meta target arguments) _
      | Just keeps <- traverse (allowed bound) arguments = Const [(target, keeps)]
    collect _ _ descend = descend
    allowed bound = \case
      Local index
        | index < bound -> Just True
        | otherwise -> Just (Map.member (depth - 1 - (index - bound)) mapping)
      _ -> Nothing
    requote = normalised (\normal -> N.evaluateWith normal (N.openEnvironment depth) body) >>= quote depth >>= prune depth mapping
    narrow target keeps = do
      MetaEntry {metaDomains = domains, metaTarget = result, metaSolution} <- entry target
      case metaSolution of
        Nothing
          | Just (keptDomains, keptResult) <- strengthened keeps domains result -> do
              fresh <- allocate keptDomains keptResult
              let arguments = [Local (length domains - 1 - position) | (position, True) <- zip [0 ..] keeps]
              commit target (foldr (Lambda Explicit) (Meta fresh arguments) domains)
              pure True
        _ -> pure False

-- a telescope without the inputs not kept, if nothing kept mentioneth them.
strengthened :: [Bool] -> [Term] -> Term -> Maybe ([Term], Term)
strengthened keeps domains result = do
  kept <- sequence [dropInputs (reverse (take position keeps)) domain | (position, (True, domain)) <- zip [0 ..] (zip keeps domains)]
  (kept,) <$> dropInputs (reverse keeps) result
  where
    -- `flags` mark the enclosing inputs, innermost first.
    dropInputs flags = traverseScoped dropLocal
      where
        dropLocal bound (Local index) _
          | index < bound = Just (Local index)
          | otherwise =
              let outer = index - bound
               in if flags !! outer then Just (Local (bound + length (filter id (take outer flags)))) else Nothing
        dropLocal _ _ descend = descend

rigidLevels :: [N.Value] -> Elaboration (Maybe [Int])
rigidLevels arguments = do
  levels <- traverse (fmap rigid . force) arguments
  pure (mfilter (\variables -> length variables == Set.size (Set.fromList variables)) (sequence levels))
  where
    rigid (N.VNeutral (N.NLocal level)) = Just level
    rigid _ = Nothing

commit :: Int -> Term -> Elaboration ()
commit identity candidate =
  assign identity candidate >>= \case
    Right () -> pure ()
    Left (_, Just problem) -> raise problem
    Left (_, Nothing) -> failure "inference solution typing requireth an annotation"

-- a candidate whose typing waiteth on another hole, such as a dictionary
-- projection before instance search, is not assigned. its check is undone
-- and the caller keepeth the equation postponed until that hole is solved.
-- the same candidate is not checked again until one of those holes is solved.
settle :: Int -> Term -> Elaboration Bool
settle identity candidate = do
  waiting <- Map.lookup identity . unsettled <$> get
  stuck <- case waiting of
    Just (previous, blockers) | previous == candidate -> all (isNothing . metaSolution) <$> traverse entry (Set.toList blockers)
    _ -> pure False
  if stuck
    then pure False
    else
      trial (assign identity candidate) >>= \case
        Left problem -> raise problem
        Right (Right (), keep) -> True <$ keep
        Right (Left (blockers, _), _) -> do
          modify' (\state -> state {unsettled = Map.insert identity (candidate, blockers) (unsettled state)})
          pure False

-- assigneth the candidate if checking it leaveth no new postponed equation.
-- otherwise it returneth the unsolved holes in those equations. a kernel failure
-- is returned with the candidate's unsolved holes, since solving them may
-- give an application its function type; without any, it is raised.
assign :: Int -> Term -> Elaboration (Either (Set.Set Int, Maybe SourceFailure) ())
assign identity candidate = do
  meta <- unassigned identity
  acyclic identity candidate
  firstNewEquation <- nextEquation <$> get
  modify' (\state -> state {checkingSolutions = Set.insert identity (checkingSolutions state)})
  trial (evaluate K.emptyContext (metaType meta) >>= checkSolution K.emptyContext candidate) >>= \case
    Left problem -> do
      blockers <- (<>) <$> openHoles candidate <*> openHoles (metaType meta)
      if Set.null blockers then raise problem else pure (Left (blockers, Just problem))
    Right ((), keep) -> do
      keep
      pending <- pendingEquations <$> get
      case [equation | equation@(Equation number _ _ _) <- pending, number >= firstNewEquation] of
        new@(_ : _) -> Left . (,Nothing) . Set.unions <$> traverse equationHoles new
        [] -> do
          latest <- entry identity
          when (isJust (metaSolution latest)) (failure "term inference solution changed during checking")
          recordSolution identity latest candidate
          modify' (\state -> state {checkingSolutions = Set.delete identity (checkingSolutions state)})
          pure (Right ())
  where
    -- a definition's body hath no hole, so the folded sides name every hole.
    equationHoles (Equation _ context left right) = do
      let depth = K.contextDepth context
      (<>) <$> (quoteFolded depth left >>= openHoles) <*> (quoteFolded depth right >>= openHoles)

-- recordeth a hole's solution.
recordSolution :: Int -> MetaEntry -> Term -> Elaboration ()
recordSolution identity meta solution =
  modify' \state -> state {metaEntries = Map.insert identity (meta {metaSolution = Just solution}) (metaEntries state), solutionVersion = solutionVersion state + 1}

-- a solution's lambdas are checked against the hole's own telescope: each
-- domain is equated with the hole's domain, and the body is checked under it.
-- inferring the lambdas' type instead would quote the rest of the telescope at
-- every binder, quadratic in a context that a deep match hath grown. every
-- solution's domains come from that telescope, which was checked when the hole
-- was made, and the kernel rechecketh the final term.
checkSolution :: K.Context -> Term -> N.Value -> Elaboration ()
checkSolution context candidate expected = case candidate of
  Lambda plicity domain body ->
    force expected >>= \case
      N.VPi expectedPlicity expectedDomain codomain | plicity == expectedPlicity -> do
        domainValue <- evaluate context domain
        unify context domainValue expectedDomain
        bodyType <- instantiate codomain (N.VNeutral (N.NLocal (K.contextDepth context)))
        checkSolution (K.bind context expectedDomain) body bodyType
      _ -> inferred
  _ -> inferred
  where
    inferred = do
      read' <- evaluateGlued context candidate >>= spineType context
      actual <- maybe (infer context candidate) pure read'
      unify context actual expected

-- a hole is solved once, and not while its solution is being checked.
unassigned :: Int -> Elaboration MetaEntry
unassigned identity = do
  meta <- entry identity
  active <- checkingSolutions <$> get
  when (Set.member identity active) (failure "cyclic term inference solution")
  when (isJust (metaSolution meta)) (failure "term inference solution was already assigned")
  pure meta

-- the holes in a term that are still unsolved.
openHoles :: Term -> Elaboration (Set.Set Int)
openHoles term = Set.fromList <$> filterM (fmap (isNothing . metaSolution) . entry) (termHoles term)

patternDomains :: Int -> Map.Map Int Int -> N.Value -> [(Plicity, N.Value)] -> Elaboration (Maybe [(Plicity, Term)])
patternDomains depth mapping = go 0
  where
    go _ _ [] = pure (Just [])
    go position ty ((plicity, argument) : rest) =
      force ty >>= \case
        N.VPi expected domain codomain | plicity == expected -> do
          domainTerm <- quoteFolded depth domain
          case rename depth position (Map.filter (< position) mapping) domainTerm of
            Left _ -> pure Nothing
            Right renamed -> do
              result <- instantiate codomain argument
              remaining <- go (position + 1) result rest
              pure (((plicity, renamed) :) <$> remaining)
        _ -> failure "term inference pattern differeth from its type"

-- a hole's solution may not mention the hole itself.
acyclic :: Int -> Term -> Elaboration ()
acyclic identity term = do
  cyclic <- occurs identity Set.empty term
  when cyclic (failure "occurs check failed for term inference hole")

-- indirect solutions are followed as well; an inference hole cannot conceal
-- a cycle behind another assigned hole or one of its contextual arguments.
occurs :: Int -> Set.Set Int -> Term -> Elaboration Bool
occurs target visited = \case
  Meta identity arguments
    | identity == target -> pure True
    | otherwise -> do
        inArguments <- anyM (occurs target visited) arguments
        if inArguments || Set.member identity visited
          then pure inArguments
          else entry identity >>= maybe (pure False) (occurs target (Set.insert identity visited)) . metaSolution
  term -> anyM (occurs target visited . snd) (children term)

anyM :: (a -> Elaboration Bool) -> [a] -> Elaboration Bool
anyM predicate = foldr (\value rest -> predicate value `orElse` rest) (pure False)

infixr 2 `orElse`

-- the second question is asked only when the first is answered no.
orElse :: Elaboration Bool -> Elaboration Bool -> Elaboration Bool
orElse first second = first >>= \found -> if found then pure True else second

-- quoted terms use indices, but inversion maps their original rigid levels.
-- binders introduced inside the term retain their local indices unchanged.
rename :: Int -> Int -> Map.Map Int Int -> Term -> Either String Term
rename sourceDepth targetDepth mapping = traverseScoped renameLocal
  where
    renameLocal bound (Local index) _
      | index < 0 = Left "negative inference variable index"
      | index < bound = pure (Local index)
      | otherwise =
          let level = sourceDepth - 1 - (index - bound)
           in case Map.lookup level mapping of
                Just target -> pure (Local (bound + targetDepth - 1 - target))
                Nothing -> Left "term inference solution would escape its scope"
    renameLocal _ _ descend = descend

-- an equation is postponed only after an attempt, and its outcome changeth
-- only when a hole is solved. so a retry without a new solution is skipped.
retry :: Elaboration ()
retry = do
  Inference {..} <- get
  unless (retryingEquations || not (Set.null checkingSolutions) || retriedVersion == solutionVersion) do
    -- a waiting equation hath its own context, whose locals the current
    -- equation's remembered pairs do not name.
    modify' (\state -> state {retryingEquations = True, comparison = Nothing})
    loop
    modify' (\state -> state {retryingEquations = False, comparison})
  where
    loop = repeatProgress do
      Inference {pendingEquations, solutionVersion = before} <- get
      modify' (\state -> state {pendingEquations = []})
      mapM_ (\(Equation _ context left right) -> unifyOrPostpone context left right) pendingEquations
      after <- solutionVersion <$> get
      when (after == before) (modify' (\state -> state {retriedVersion = after}))
      pure (after /= before)

-- a last resort for a stuck equation between an applied hole and a rigid
-- application: `?f a = g b` becometh `?f = g` and `a = b`, as in agda and
-- lean. it may miss a non-first-order solution, so it runs only when
-- nothing else can progress. the result reporteth whether an equation was split.
approximate :: Elaboration Bool
approximate = approximateWith False

-- like 'approximate', and also between two applied holes. let
-- generalisation useth it last, as hindley-milner unification of type
-- applications doth.
approximateFlexible :: Elaboration Bool
approximateFlexible = approximateWith True

approximateWith :: Bool -> Elaboration Bool
approximateWith both = do
  Inference {pendingEquations} <- get
  split pendingEquations []
  where
    split [] _ = pure False
    split (equation@(Equation _ context left right) : rest) kept = do
      actual <- force left
      expected <- force right
      blocked <- (||) <$> blockedComputation context actual <*> blockedComputation context expected
      case (blocked, applied actual, applied expected) of
        (False, Just (p, function, argument), Just (q, otherFunction, otherArgument))
          | p == q,
            both || flexible actual /= flexible expected -> do
              Inference {solutionVersion = before, pendingEquations = waiting} <- get
              -- the postponed parts are split at once, as `?F ?a x = ∧ A x`
              -- needeth two splits to reach `?F = ∧`; each split shorteneth
              -- a spine, so this endeth. a split that only postponeth its parts
              -- is no progress, so a caller that retrieth on progress stopeth.
              -- a split whose parts contradict, as `?f x = g (h y)` with `x`
              -- and `h y` of different types, is no solution: the equation is
              -- kept for a later one, such as a fallback bizen fixing a hole
              -- in `g`.
              let parts = do
                    modify' (\state -> state {pendingEquations = reverse kept ++ rest})
                    unify context function otherFunction
                    unify context argument otherArgument
                    approximateWith both
              speculate parts >>= \case
                Just (deeper, keep) -> do
                  keep
                  Inference {solutionVersion = after, pendingEquations = now} <- get
                  pure (deeper || after > before || length now < length waiting)
                Nothing -> split rest (equation : kept)
        _ -> split rest (equation : kept)
    applied = \case
      N.VNeutral (N.NApply plicity function argument) -> Just (plicity, N.VNeutral function, argument)
      _ -> Nothing
    flexible = isJust . metaSpine

-- holes still open after every postponed equation is retried, oldest first,
-- with the type each hole hath beneath its telescope.
unsolved :: Elaboration [(Int, Term)]
unsolved = do
  retry
  Inference {metaEntries} <- get
  pure [(identity, metaTarget) | (identity, MetaEntry {..}) <- Map.toAscList metaEntries, isNothing metaSolution]

-- the boundary rejecteth unresolved holes even when a discarded result no
-- longer mentioneth them. no arbitrary inhabitants or defaults are inserted.
zonk :: Term -> Elaboration Term
zonk term = do
  retry
  Inference {..} <- get
  unless (null pendingEquations) (failure "unsolved inference equation")
  when (any (isNothing . metaSolution) (Map.elems metaEntries)) (failure "unsolved implicit argument or lambda domain")
  traverseScoped expand term
  where
    -- a folded solution keepeth definitions by name; normalising it would
    -- inline every dictionary and proof it reacheth.
    expand depth meta@Meta {} _ = normalised (\normal -> N.evaluateGlued normal (N.openEnvironment depth) meta) >>= quoteFolded depth
    expand _ _ descend = descend
