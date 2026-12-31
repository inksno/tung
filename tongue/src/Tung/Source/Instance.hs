-- | class dictionary goals and instance selection. candidates run in isolated
-- elaboration trials; only the chosen dictionary committeth its inference state.
-- search useth core types and class metadata, never source syntax.
module Tung.Source.Instance
  ( implicitArgument,
    classFamily,
    solveInstances,
    solveDeterminedInstances,
    settleAnnotation,
    resolveInstance,
    sameInstance,
  )
where

import Control.Monad (filterM, foldM, forM_, when)
import Data.Functor ((<&>))
import Data.Functor.Identity (runIdentity)
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, isJust, isNothing, maybeToList)
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (SymbolId)
import Tung.Source.Environment
import Tung.Source.Render (renderTermWith)
import Tung.Source.Unify qualified as E
import Tung.Token (SourceFailure (..))

type Elaboration = E.Elaboration

-- which candidates a search trieth: with `localOnly`, only local requirements
-- and the parent dictionaries they project. `followParents` letteth a
-- requirement with unknown inputs be a parent of a local one, as `R module M`
-- is of `R normed M` when `R ring` is sought.
data SearchMode = SearchMode {localOnly, followParents :: Bool}

allInstances, localRequirements :: SearchMode
allInstances = SearchMode False False
localRequirements = SearchMode True False

-- equivalent patterns are rejected before a dictionary is registered.
sameInstance :: K.Environment -> SymbolId -> SymbolId -> Bool
sameInstance environment left right = case (instancePattern environment left, instancePattern environment right) of
  (Just first, Just second) -> instanceOf first second && instanceOf second first
  _ -> False

-- a dictionary's class arguments, under the count of its own binders.
instancePattern :: K.Environment -> SymbolId -> Maybe (Int, [Term])
instancePattern environment symbol = do
  Definition {definitionType} <- Map.lookup symbol (globals environment)
  let (binders, result) = termTelescope definitionType
  pure (length binders, map snd (snd (termSpine result)))

-- `broad` matcheth `narrow` when its own binders can stand for subterms.
instanceOf :: (Int, [Term]) -> (Int, [Term]) -> Bool
instanceOf (broadBound, broad) (narrowBound, narrow) = isJust (foldM go Map.empty (zip broad narrow))
  where
    go solution (Local index, term)
      | index < broadBound = case Map.lookup index solution of
          Nothing -> Just (Map.insert index term solution)
          Just existing -> if existing == term then Just solution else Nothing
    go solution (Local index, Local other)
      | index - broadBound == other - narrowBound = Just solution
    go solution (Apply plicity function argument, Apply plicity' function' argument')
      | plicity == plicity' = foldM go solution [(function, function'), (argument, argument')]
    go solution (Global symbol _, Global symbol' _)
      | symbol == symbol' = Just solution
    go solution (left, right)
      | left == right = Just solution
    go _ _ = Nothing

-- an implicit input whose type applieth a class becometh an instance goal.
implicitArgument :: Names -> K.Context -> N.Value -> Elaboration (Term, N.Value)
implicitArgument names context domain = do
  hole@(_, holeValue) <- E.newMeta context domain
  family <- classFamily names domain
  when (isJust family) do
    E.markCarriers context domain
    E.addInstanceGoal (E.InstanceGoal holeValue context domain)
  pure hole

classFamily :: Names -> N.Value -> Elaboration (Maybe SymbolId)
classFamily names ty =
  E.force ty >>= \case
    N.VConstant family _ _
      | Map.member family (nameClasses names) ->
          pure (Just family)
    _ -> pure Nothing

-- a goal whose class argument is known is solved as soon as its application
-- is elaborated (see 'solveDeterminedInstances'); the goals left here wait for
-- the declaration's ordinary unification, so their types are as specific as
-- the program maketh them.
-- a goal waiteth while the head of an input parameter of its class is still
-- unknown, as rocq's `!` mode doth; output parameters (`* out`) are found by
-- the search. a waiting goal may still be fixed by a local requirement or by
-- splitting a stuck equation; no candidate bizen fixeth an unknown input.
solveInstances :: K.Environment -> Names -> Elaboration ()
solveInstances environment names = E.repeatProgress do
  (ready, waiting) <- takeReadyGoals names
  mapM_ (searchGoal environment names allInstances) ready
  still <- solveLocally environment names waiting
  progressed <- if null ready && length still == length waiting then E.approximate else pure True
  if progressed then True <$ mapM_ E.addInstanceGoal still else solveFallback environment names still

-- the goals that no local requirement fixeth.
solveLocally :: K.Environment -> Names -> [E.InstanceGoal] -> Elaboration [E.InstanceGoal]
solveLocally environment names = filterM \goal ->
  E.speculate (searchGoal environment names localRequirements goal) >>= maybe (pure True) (\(_, commit) -> False <$ commit)

-- a goal still stuck on an unknown input trieth its class's fallback bizens;
-- the first that fitteth fixeth the input, and the goals after it wait for
-- what that teacheth.
solveFallback :: K.Environment -> Names -> [E.InstanceGoal] -> Elaboration Bool
solveFallback environment names = \case
  [] -> pure False
  goal : rest ->
    E.speculate (searchFallback environment names goal) >>= \case
      Just (_, commit) -> commit >> mapM_ E.addInstanceGoal rest >> pure True
      Nothing -> do
        more <- solveFallback environment names rest
        E.addInstanceGoal goal
        pure more

-- goals whose class argument is known are solved now, as lean solveth an
-- application's instances when the application is elaborated: an equation
-- that meeteth a dictionary then seeth its fields rather than a hole, and a
-- computed match scrutinee can be compared with its goal. other goals keep
-- waiting.
solveDeterminedInstances :: K.Environment -> Names -> Elaboration ()
solveDeterminedInstances environment names = E.repeatProgress do
  (ready, waiting) <- takeReadyGoals names
  mapM_ E.addInstanceGoal waiting
  mapM_ (searchGoal environment names allInstances) ready
  pure (not (null ready))

-- a declaration's annotation is closed, as lean's declaration header is, so
-- its dictionaries are chosen before its body is checked. known goals are
-- solved, and a stuck equation is split by first-order approximation, first
-- against a rigid application and then between two applied holes, as nested
-- class calls such as `(l sift p) sift p` need. last, the goals the
-- annotation made try local requirements and then fallback bizens, so
-- `f mono` for a function `f` nameth the category on functions while the
-- body is checked. a class with a fallback goeth before the others: in
-- `(f →· g) continuous` the category of `→·` telleth the type whose topology is
-- sought, where the only local topology would be a guess. goals that waited before the annotation wait on for the
-- enclosing declaration.
settleAnnotation :: K.Environment -> Names -> Elaboration a -> Elaboration a
settleAnnotation environment names annotation = do
  outer <- E.takeInstanceGoals
  mapM_ E.addInstanceGoal outer
  result <- annotation
  let earlier goal = isJust (E.metaSpine (E.goalHole goal)) && fmap fst (E.metaSpine (E.goalHole goal)) `elem` map (fmap fst . E.metaSpine . E.goalHole) outer
  E.repeatProgress do
    solveDeterminedInstances environment names
    E.approximate `E.orElse` E.approximateFlexible `E.orElse` do
      (others, own) <- partition earlier <$> E.takeInstanceGoals
      mapM_ E.addInstanceGoal others
      (hinted, plain) <- partitionM (fallible names) own
      still <- solveLocally environment names hinted
      if length still < length hinted
        then True <$ mapM_ E.addInstanceGoal (still ++ plain)
        else do
          chosen <- solveFallback environment names still
          rest <- if chosen then pure plain else solveLocally environment names plain
          mapM_ E.addInstanceGoal rest
          pure (chosen || length rest < length plain)
  pure result

-- whether a goal's class hath a fallback bizen.
fallible :: Names -> E.InstanceGoal -> Elaboration Bool
fallible names goal = do
  family <- classFamily names (E.goalType goal)
  pure (maybe False (not . null . classFallbacks) (family >>= (`Map.lookup` nameClasses names)))

-- the same ordered partition serveth body and annotation phases.
takeReadyGoals :: Names -> Elaboration ([E.InstanceGoal], [E.InstanceGoal])
takeReadyGoals names = E.takeInstanceGoals >>= partitionM (\goal -> determined names (K.contextDepth (E.goalContext goal)) (E.goalType goal))

searchGoal :: K.Environment -> Names -> SearchMode -> E.InstanceGoal -> Elaboration ()
searchGoal environment names mode E.InstanceGoal {..} = do
  hole <- E.force goalHole
  when (isJust (E.metaSpine hole)) do
    searchInstance environment names mode [] goalContext goalType >>= fill goalContext goalHole

-- a found dictionary stayeth folded, so the hole nameth its bizen; forced, it
-- would be the bizen's whole record, laws and all, rechecked in full.
fill :: K.Context -> N.Value -> Term -> Elaboration ()
fill context hole term = E.evaluateGlued context term >>= E.unify context hole

-- the class's fallback bizens, latest first, for a goal with unknown inputs.
searchFallback :: K.Environment -> Names -> E.InstanceGoal -> Elaboration ()
searchFallback environment names E.InstanceGoal {..} = do
  family <- classFamily names goalType >>= maybe (E.failure "instance goal is not a class") pure
  let fallbacks = maybe [] classFallbacks (Map.lookup family (nameClasses names))
  when (null fallbacks) (E.failure "no fallback bizen")
  searchInstanceAmong (Just fallbacks) environment names allInstances [] goalContext goalType >>= fill goalContext goalHole

partitionM :: (Monad m) => (a -> m Bool) -> [a] -> m ([a], [a])
partitionM predicate = foldr (\goal rest -> do (yes, no) <- rest; keep <- predicate goal; pure (if keep then (goal : yes, no) else (yes, goal : no))) (pure ([], []))

-- a goal is ready when every input parameter of its class hath a known head,
-- including beneath η-expanded lambdas of a higher-kinded hole.
determined :: Names -> Int -> N.Value -> Elaboration Bool
determined names depth goal =
  E.force goal >>= \case
    N.VConstant family _ arguments -> do
      let outputs = maybe [] classOutputs (Map.lookup family (nameClasses names))
          inputs = [argument | ((_, argument), output) <- zip arguments (outputs ++ repeat False), not output]
      and <$> traverse (known depth) inputs
    _ -> pure True
  where
    known current argument =
      E.force argument >>= \case
        N.VLambda _ _ body -> E.instantiate body (N.VNeutral (N.NLocal current)) >>= known (current + 1)
        forced -> pure (isNothing (E.metaSpine forced))

-- the first local requirement of the goal's class that unifieth with it. when
-- `unique`, only the one that fitteth; none, or several, leaveth the goal waiting.
localInstance :: Bool -> Names -> K.Context -> N.Value -> Elaboration (Maybe Term)
localInstance unique names context goal =
  classFamily names goal >>= \case
    Nothing -> pure Nothing
    Just family -> do
      locals <- filterM (\(_, ty) -> (== Just family) <$> classFamily names ty) (zip [0 ..] (K.contextTypes context))
      if unique
        then
          filterM (\(_, ty) -> isJust <$> E.speculate (E.unify context ty goal)) locals >>= \case
            [(index, ty)] -> Just (Local index) <$ E.unify context ty goal
            _ -> pure Nothing
        else firstJust [E.attempt (E.unify context ty goal >> pure (Local index)) | (index, ty) <- locals]

-- local requirements are tried first, then registered instances, then inherited
-- instances. one registered match that refineth every other winneth; the first matching
-- inherited instance is used. a candidate's own requirements are solved
-- recursively.
-- a goal that repeateth one of its own ancestors cannot be solved by that path.
-- a local search useth only local requirements and the parents they project, as
-- for a goal whose type is still unknown.
resolveInstance :: K.Environment -> Names -> K.Context -> N.Value -> Elaboration Term
resolveInstance environment names = searchInstance environment names allInstances []

searchInstance :: K.Environment -> Names -> SearchMode -> [Term] -> K.Context -> N.Value -> Elaboration Term
searchInstance = searchInstanceAmong Nothing

-- a search restricted to the given bizens, such as a class's fallbacks.
searchInstanceAmong :: Maybe [SymbolId] -> K.Environment -> Names -> SearchMode -> [Term] -> K.Context -> N.Value -> Elaboration Term
searchInstanceAmong restriction environment names mode ancestors context goal = do
  when (length ancestors > 16) (E.failure "instance search is too deep")
  -- the goal is keyed folded: its normal form may unfold a relation in it,
  -- as `ℝ quotient ≈`, into rational arithmetic on variables, which is huge.
  -- a repetition that only the normal forms show is stopped by the depth.
  current <- E.quoteFolded depth goal
  -- global universe instantiations do not distinguish repeated goals;
  -- sort arguments remain significant to the kernel's constraints.
  let key = eraseGlobalLevels current
  when (key `elem` ancestors) (E.failure "cyclic instance search")
  requirements <- filterM (fmap isJust . classFamily names . snd) (zip [depth - 1, depth - 2 ..] (K.contextTypes context)) >>= traverse (traverse (E.quoteFolded depth))
  let search = searchNew restriction environment names mode ancestors context goal current
      remembered = (outward key, map (fmap (outward . eraseGlobalLevels)) requirements)
  if isJust restriction || localOnly mode || any (not . null . termHoles) (current : map snd requirements)
    then search
    else
      E.findInstance remembered >>= maybe (pure Nothing) (E.attempt . again) >>= \case
        Just term -> pure term
        Nothing -> do
          term <- search
          found <- eraseGlobalLevels <$> (E.evaluateGlued context term >>= E.quoteFolded depth)
          term <$ when (null (termHoles found) && null (termLevels found)) (E.recordInstance remembered (outward found))
  where
    depth = K.contextDepth context
    -- a dictionary found before is given fresh levels and checked against
    -- the goal; one that doth not fit is sought anew.
    again found = do
      term <- traverseScoped fresh (outward found)
      ty <- E.infer context term
      term <$ E.unify context ty goal
    fresh _ (Global name _) _ = Global name <$> E.freshUniverses name
    fresh _ _ descend = descend
    -- free locals counted from the outermost instead of the innermost, or
    -- back again.
    outward =
      runIdentity . traverseScoped \bound term descend -> case term of
        Local index | index >= bound -> pure (Local (bound + depth - 1 - (index - bound)))
        _ -> descend

-- a search that no remembered dictionary answereth.
searchNew :: Maybe [SymbolId] -> K.Environment -> Names -> SearchMode -> [Term] -> K.Context -> N.Value -> Term -> Elaboration Term
searchNew restriction environment names mode ancestors context goal current = do
  let key = eraseGlobalLevels current
  family <- classFamily names goal >>= maybe (E.failure "instance goal is not a class") pure
  -- a goal with an unknown input taketh a local only when one alone fitteth:
  -- the first of two categories would fix the input at random.
  localInstance (localOnly mode) names context goal >>= \case
    Just term -> pure term
    Nothing -> do
      let classInfo = Map.lookup family (nameClasses names)
      wanted <- goalHeads goal
      let path = key : ancestors
      -- the latest candidate is tried first, as in lean; the first that succeedeth is chosen, with its requirements.
      (direct, failures) <-
        if localOnly mode
          then pure ([], [])
          else firstSuccess path (filter (\symbol -> fits wanted symbol && maybe True (symbol `elem`) restriction) (maybe [] ordered classInfo))
      -- instances are unique per type, so every parent projection reacheth the
      -- same dictionary; a diamond of parents is not ambiguous.
      inherited <-
        if null direct && isNothing restriction
          then do
            localFamilies <- catMaybes <$> traverse (classFamily names) (K.contextTypes context)
            let viables = filter (viable localFamilies [family] wanted . Just) (maybe [] classInherited classInfo)
            met <- firstMatching False path viables
            -- only the outermost goal may follow parents, and then defer, as
            -- a nested search tried again would repeat itself at every depth.
            -- a plain search cometh first, so that a written requirement is
            -- preferred to a parent's copy of it.
            if not (null met && null ancestors)
              then pure met
              else do
                followed <-
                  if localOnly mode || followParents mode
                    then pure Nothing
                    else E.speculate (searchInstance environment names mode {followParents = True} [] context goal)
                if isNothing followed && not (followParents mode) then firstMatching True path viables else pure (maybeToList followed)
          else pure []
      case direct ++ inherited of
        (term, commit) : _ -> commit >> pure term
        [] -> do
          requirements <- filterM (fmap isJust . classFamily names) (K.contextTypes context)
          available <- traverse (E.quote (K.contextDepth context)) requirements
          let rendered = renderTermWith (displayName names) []
              detail = ["available requirement '" ++ rendered requirement ++ "'" | requirement <- available] ++ take 1 failures
          E.failure ("no bizen of class '" ++ displayName names family ++ "' matcheth goal '" ++ rendered current ++ "'" ++ concatMap ("; " ++) detail)
  where
    ordered ClassInfo {classInstances} = reverse classInstances
    firstSuccess path = \case
      [] -> pure ([], [])
      symbol : rest ->
        E.trial (candidate True path symbol) >>= \case
          Right found -> pure ([found], [])
          Left failure -> fmap (failureMessage failure :) <$> firstSuccess path rest
    -- a parent projection whose child requirement is met now is preferred:
    -- deferred, a child with two parents of one class, as a functor's two
    -- categories, would keep its first projection whether it fitteth or not.
    firstMatching defer path = fmap maybeToList . firstJust . map (E.speculate . candidate defer path)
    -- a cheap filter: an instance whose class arguments start with a different
    -- family can never match. any other argument is compared by unification.
    rigid symbol = case definitionBody <$> Map.lookup symbol (globals environment) of
      Just (TypeConstructor _) -> True
      Just (Host _ _) -> True
      _ -> False
    goalHeads value =
      E.force value >>= \case
        N.VNeutral neutral -> traverse (argumentHead . snd) (snd (N.neutralSpine neutral))
        _ -> pure []
    argumentHead value =
      E.force value <&> \case
        N.VConstant symbol _ _ | rigid symbol -> Just symbol
        _ -> Nothing
    fits wanted symbol = case Map.lookup symbol (globals environment) of
      Just Definition {definitionType} -> and (zipWith agree wanted (resultHeads definitionType))
      Nothing -> True
    agree (Just left) (Just right) = left == right
    agree _ _ = True
    -- an inherited instance projecteth from a child class's dictionary. when
    -- the child passeth its own parameters unchanged, the child needeth a local
    -- requirement or an instance with the same heads, direct or inherited in turn;
    -- otherwise it may match.
    viable localFamilies visited wanted = \case
      Nothing -> True
      Just symbol -> case childClass symbol of
        Nothing -> True
        Just child
          | child `elem` localFamilies -> True
          | child `elem` visited -> False
          | otherwise -> case Map.lookup child (nameClasses names) of
              Nothing -> False
              Just ClassInfo {classInstances, classInherited} ->
                (not (localOnly mode) && any (fits wanted) classInstances) || any (viable localFamilies (child : visited) wanted . Just) classInherited
    childClass symbol = do
      Definition {definitionType} <- Map.lookup symbol (globals environment)
      (dictionary, result) <- lastBinder definitionType
      (Global child _, childArguments) <- pure (termSpine dictionary)
      (_, parentArguments) <- pure (termSpine result)
      if map (shift . snd) childArguments == map snd parentArguments then Just child else Nothing
    lastBinder = \case
      Pi Implicit _ result@(Pi {}) -> lastBinder result
      Pi Implicit domain result -> Just (domain, result)
      _ -> Nothing
    shift = \case
      Local index -> Local (index + 1)
      term -> term
    resultHeads = map (termHead . snd) . snd . termSpine . snd . termTelescope
    termHead term = case fst (termSpine term) of
      Global symbol _ | rigid symbol -> Just symbol
      _ -> Nothing
    candidate defer path symbol = do
      levels <- E.freshUniverses symbol
      let headTerm = Global symbol levels
      headType <- E.infer context headTerm
      (term, ty, pending) <- instantiate headTerm headType []
      E.unify context ty goal
      -- a known goal's one requirement hath no input that later unification
      -- could fix, so it doth not wait, and a refusal nameth the goal.
      lone <- case pending of
        [_] -> not <$> E.mentionsHole context goal
        _ -> pure False
      forM_ pending \(holeValue, domain) ->
        determined names (K.contextDepth context) domain >>= \case
          True -> searchInstance environment names mode path context domain >>= fill context holeValue
          -- a requirement whose inputs are still unknown is fixed by the one
          -- local requirement that fitteth, as `module`'s parent `M group_+`
          -- findeth its ring. otherwise only the outermost goal's requirements
          -- may wait for later unification: a nested search would commit to
          -- a path it can never check, so that candidate faileth.
          -- a parent projection of a known goal may take any fitting local.
          -- through bizens each reacheth the same parent, and a class's own
          -- parents share what they have in common. a goal with unknown inputs taketh only a lone fit, lest
          -- the first local fix those inputs.
          False ->
            localInstance (defer || localOnly mode) names context domain >>= \case
              Just sub -> fill context holeValue sub
              Nothing
                | defer && null ancestors && not lone -> E.addInstanceGoal (E.InstanceGoal holeValue context domain)
                | followParents mode -> searchInstance environment names mode {localOnly = True} path context domain >>= fill context holeValue
                | otherwise -> E.failure "a nested requirement's inputs are unknown"
      pure term
    instantiate term ty pending =
      E.force ty >>= \case
        N.VPi Implicit domain codomain -> do
          (argument, value) <- E.newMeta context domain
          isClass <- classFamily names domain
          next <- E.instantiate codomain value
          instantiate (Apply Implicit term argument) next ([(value, domain) | isJust isClass] ++ pending)
        other -> pure (term, other, reverse pending)

firstJust :: [Elaboration (Maybe a)] -> Elaboration (Maybe a)
firstJust = foldr (\action rest -> action >>= maybe rest (pure . Just)) (pure Nothing)
