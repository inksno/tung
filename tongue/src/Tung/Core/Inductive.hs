{-# LANGUAGE ViewPatterns #-}

-- | checked inductive families and their generated induction principles.
-- nested fields are certified as specialised mutual families. public container
-- types and every generated computation rule are independently rechecked.
module Tung.Core.Inductive
  ( InductiveDeclaration (..),
    defineInductive,
    defineInductives,
    inferInductive,
    inferInductives,
  )
where

import Control.Monad (foldM, forM, forM_, unless, when, zipWithM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (get, modify, runStateT)
import Data.Foldable (traverse_)
import Data.Functor.Identity (Identity (..))
import Data.List (elemIndex, find, nub)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Traversable (mapAccumM)
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (SymbolId (..), inductionSymbol)

data InductiveDeclaration = InductiveDeclaration
  { inductiveName :: SymbolId,
    inductiveEliminator :: SymbolId,
    inductiveParameters :: Int,
    inductiveUniverses :: Int,
    inductiveConstraints :: [Constraint],
    inductiveType :: Term,
    inductiveConstructors :: [(SymbolId, Term)]
  }
  deriving stock (Eq, Show)

type Telescope = [(Plicity, Term)]

data Constructor = Constructor
  { constructorName :: SymbolId,
    constructorFamily :: SymbolId,
    constructorType :: Term,
    constructorFields :: [(Plicity, Term, Maybe SymbolId)],
    constructorIndices :: [(Plicity, Term)]
  }

data Family = Family
  { familyDeclaration :: InductiveDeclaration,
    familyParameters :: Telescope,
    familyIndices :: Telescope,
    familySort :: Level
  }

-- rigid declarations must prove every obligation from their exported universe
-- constraints. insertion is atomic: no partly checked family is returned.
defineInductive :: K.Environment -> InductiveDeclaration -> Either String K.Environment
defineInductive environment declaration = defineInductives environment [declaration]

defineInductives :: K.Environment -> [InductiveDeclaration] -> Either String K.Environment
defineInductives environment [] = Right environment
defineInductives environment declarations = do
  traverse_ (\declaration -> validateSyntax (Just (inductiveUniverses declaration)) False declaration) declarations
  let constraints = nub (concatMap inductiveConstraints declarations)
  universes <- maybe (Left "inconsistent universe constraints") Right (U.satisfy constraints)
  (result, U.universeConstraints -> obligations) <- runStateT (build environment declarations) universes
  unless (U.entailsAll constraints (K.openObligations constraints obligations)) (Left "unproved universe constraint in inductive declaration")
  pure result

-- source staging useth one fixed vector of distinct universe placeholders for
-- self references. explicit universe arguments belong to 'defineInductive'.
-- joint generalisation can introduce constructor-only parameters, so each
-- placeholder vector is then widened to the group's complete canonical vector.
inferInductive :: K.Environment -> SymbolId -> SymbolId -> Int -> Term -> [(SymbolId, Term)] -> [Constraint] -> Either String K.Environment
inferInductive environment name eliminator parameters annotation constructors constraints =
  inferInductives environment [InductiveDeclaration name eliminator parameters 0 constraints annotation constructors]

inferInductives :: K.Environment -> [InductiveDeclaration] -> Either String K.Environment
inferInductives environment [] = Right environment
inferInductives environment raw@(first : _) = do
  traverse_ (validateSyntax Nothing True) raw
  let terms = concatMap signatures raw
      families = map inductiveName raw
  traverse_
    ( \family -> do
        let arguments = nub (concatMap (selfUniverses family) terms)
        unless (length arguments <= 1) (Left "recursive family universe arguments must remain uniform")
        traverse_ checkPlaceholders arguments
    )
    families
  -- every hole first becometh a parameter, so building the group findeth the
  -- levels its fields need of each sort.
  (opened, openedAssumptions, openedTerms) <- K.generaliseKeeping terms terms (nub (concatMap inductiveConstraints raw))
  opening <- assemble opened openedAssumptions families raw openedTerms
  (_, U.universeConstraints -> bounds) <- runStateT (build environment opening) (U.universes openedAssumptions)
  -- then a family's sort taketh the least level its fields allow, as in lean,
  -- so `𝟚` or `ℝ` hath no level and `list` only its parameter's. a level is
  -- kept when a parameter, index, or field nameth it; a reference to the group
  -- itself nameth only its sort.
  -- a level written as a parameter stayeth one.
  let group = families ++ concatMap (map fst . inductiveConstructors) raw
      written = maximum (0 : [index + 1 | level <- concatMap termLevels terms ++ concatMap (concatMap constraintLevels . inductiveConstraints) raw, LParam index <- Set.toList (levelAtoms level)])
      reopen = mapLevelAtoms \case
        LParam index | index >= written -> LMeta index
        atom -> atom
      reopened = [declaration {inductiveType = mapLevels reopen inductiveType, inductiveConstructors = map (fmap (mapLevels reopen)) inductiveConstructors} | declaration@InductiveDeclaration {..} <- opening]
      own = [constraint | constraint <- openedAssumptions ++ bounds, all (\case LParam index -> index < opened; _ -> True) (concatMap (Set.toList . levelAtoms) (constraintLevels constraint))]
      kept InductiveDeclaration {..} =
        ( case termTelescope inductiveType of
            (binders, Sort _) -> map snd binders
            _ -> [inductiveType]
        )
          ++ map (replaceFamilyUniverses group [] . snd) inductiveConstructors
  (universes, assumptions, generalised) <- K.generaliseKeeping (concatMap kept reopened) (concatMap signatures reopened) (nub (map (mapConstraint reopen) own))
  declarations <- assemble universes assumptions families reopened generalised
  (K.Environment built, U.universeConstraints -> obligations) <- runStateT (build environment declarations) (U.universes assumptions)
  info <- inductiveInfo built (inductiveName first)
  let constraints = nub obligations
      auxiliary = drop (length declarations) (inductiveFamilies info)
      names = concatMap declaredNames declarations ++ concat [[target, inductionSymbol target] | target <- auxiliary]
      final = foldr (Map.adjust (\definition -> definition {definitionConstraints = constraints})) built names
  traverse_ (validateSyntax (Just universes) False . (\declaration -> declaration {inductiveConstraints = constraints})) declarations
  -- adding inferred assumptions cannot alter positivity or the generated
  -- eliminators. recheck final signatures rigidly, without rebuilding them.
  (_, U.universeConstraints -> rigid) <- runStateT (traverse_ (K.checkType final K.emptyContext . definitionType . (final Map.!)) names) (U.universes constraints)
  unless (U.entailsAll constraints (K.openObligations constraints rigid)) (Left "unproved universe constraint in inductive declaration")
  pure (K.Environment final)
  where
    signatures declaration = inductiveType declaration : map snd (inductiveConstructors declaration)
    assemble _ _ _ [] [] = Right []
    assemble universes assumptions families (declaration : rest) (family : remaining) = do
      let count = length (inductiveConstructors declaration)
          (constructors, following) = splitAt count remaining
          canonical = map LParam [0 .. universes - 1]
          -- a path constructor's ends name earlier constructors, which share
          -- the group's universes.
          replace = replaceFamilyUniverses (families ++ concatMap (map fst . inductiveConstructors) raw) canonical
          updated = declaration {inductiveUniverses = universes, inductiveConstraints = assumptions, inductiveType = replace family, inductiveConstructors = zip (map fst (inductiveConstructors declaration)) (map replace constructors)}
      unless (length constructors == count) (Left "missing inductive constructor signature")
      (updated :) <$> assemble universes assumptions families rest following
    assemble _ _ _ _ _ = Left "missing inductive family signature"
    -- a self reference passeth on each of the group's levels: a hole, or a
    -- level the source wrote, which is a parameter.
    checkPlaceholders levels = do
      let placeholder = \case
            LMeta _ -> True
            LParam _ -> True
            _ -> False
      unless (all placeholder levels && length levels == length (nub levels)) (Left "inductive self references requireth distinct inference placeholders or written levels")

declaredNames :: InductiveDeclaration -> [SymbolId]
declaredNames InductiveDeclaration {..} = inductiveName : inductiveEliminator : map fst inductiveConstructors

validateSyntax :: Maybe Int -> Bool -> InductiveDeclaration -> Either String ()
validateSyntax bound holes InductiveDeclaration {..} = do
  when (inductiveParameters < 0) (Left "negative inductive parameter count")
  when (inductiveUniverses < 0) (Left "negative inductive universe count")
  let signatures = inductiveType : map snd inductiveConstructors
  traverse_ K.rejectMetas signatures
  traverse_ (K.validLevel bound holes) (concatMap termLevels signatures ++ concatMap constraintLevels inductiveConstraints)
  unless (U.satisfiable inductiveConstraints) (Left "inconsistent universe constraints")

build :: K.Environment -> [InductiveDeclaration] -> K.Typing K.Environment
build = buildWithNested True

buildWithNested :: Bool -> K.Environment -> [InductiveDeclaration] -> K.Typing K.Environment
buildWithNested _ environment [] = pure environment
buildWithNested allowNested environment@(K.Environment globals) declarations@(first : _) = do
  let names = concatMap declaredNames declarations
      families = map inductiveName declarations
      universes = inductiveUniverses first
      constraints = nub (concatMap inductiveConstraints declarations)
  unless (length names == length (nub names) && all (`Map.notMember` globals) names) (K.failure "duplicate inductive declaration name")
  unless (all ((== universes) . inductiveUniverses) declarations) (K.failure "mutual inductive declarations require shared universe parameters")
  when (length declarations > 1) $
    unless (all (\declaration -> inductiveEliminator declaration == inductionSymbol (inductiveName declaration)) declarations) (K.failure "mutual inductive eliminators require canonical identities")
  headers <- forM declarations \declaration@InductiveDeclaration {..} -> do
    -- signatures are checked before any peer family entereth the environment;
    -- inductive-recursive kinds are outside this strictly positive fragment.
    when (containsFamilies families inductiveType) (K.failure "inductive family signatures cannot depend on their group")
    K.checkType globals K.emptyContext inductiveType
    -- the signature nameth no family of the group, so its domains stay folded:
    -- `type reciprocate_of: [s: ℝ quotient ≈, *]` would otherwise unfold `≈`
    -- into the whole computation of real equivalence.
    normal <- lift (N.normaliseSignature globals inductiveType)
    let (binders, result) = termTelescope normal
        (parameters, indices) = splitAt inductiveParameters binders
    unless (length parameters == inductiveParameters) (K.failure "inductive parameter count exceedeth family signature")
    target <- case result of
      Sort level -> pure level
      _ -> K.failure "inductive family signature must end in a universe"
    pure (Family (declaration {inductiveType = normal, inductiveConstraints = constraints}) parameters indices target)
  case headers of
    header : rest -> traverse_ (sharedParameters globals header) rest
    [] -> pure ()
  let staged = foldl (\environment family -> Map.insert (inductiveName (familyDeclaration family)) (familyDefinition families family [] []) environment) globals headers
      peers = Map.fromList [(inductiveName (familyDeclaration family), family) | family <- headers]
  if allowNested && any (potentialNested families . snd) (concatMap inductiveConstructors declarations)
    then do
      (translated, targets) <- specialiseNested staged peers headers
      if null targets
        then finishInductives globals headers staged peers
        else do
          -- a nested container's private family hath no path constructors,
          -- so a higher inductive type is not nested.
          when (any (isPathResult . snd . termTelescope . snd) (concatMap inductiveConstructors translated)) (K.failure "a path constructor's type cannot recur through a container")
          buildWithNested False environment (translated ++ map nestedDeclaration targets) >>= restoreNested globals headers targets
    else finishInductives globals headers staged peers

finishInductives :: Globals -> [Family] -> Globals -> Map.Map SymbolId Family -> K.Typing K.Environment
finishInductives _ headers@(header : _) staged peers = do
  let first = familyDeclaration header
      families = map (inductiveName . familyDeclaration) headers
      universes = inductiveUniverses first
      constraints = nub (concatMap (inductiveConstraints . familyDeclaration) headers)
      entry = Definition universes constraints
      insertConstructor environment (index, Constructor {..}) = Map.insert constructorName (entry constructorType (DataConstructor constructorFamily index)) environment
  -- each constructor is checked with the earlier ones known, so a path
  -- constructor's ends may name them.
  (_, checked) <-
    mapAccumM
      ( \current family@Family {familyDeclaration = InductiveDeclaration {inductiveConstructors}} ->
          mapAccumM
            (\inner (index, declared) -> (\constructor -> (insertConstructor inner (index, constructor), constructor)) <$> checkConstructor inner peers family declared)
            current
            (zip [0 ..] inductiveConstructors)
      )
      staged
      headers
  let familyGlobals = foldl (\environment (family, own) -> Map.insert (inductiveName (familyDeclaration family)) (familyDefinition families family own []) environment) staged (zip headers checked)
      constructorGlobals = foldl insertConstructor familyGlobals (concatMap (zip [0 ..]) checked)
      constructors = concat checked
  recursors <- forM headers \family@Family {familyDeclaration = InductiveDeclaration {..}} -> do
    annotation <- lift (generateRecursor headers constructors family)
    K.checkType constructorGlobals K.emptyContext annotation
    pure (inductiveEliminator, Definition (universes + length families) constraints annotation (Eliminator inductiveName))
  rules <- lift (traverse (generateRule headers constructors) constructors)
  let withRules =
        foldl
          ( \environment (family, own) ->
              let name = inductiveName (familyDeclaration family)
                  ownRules = [rule | (constructor, rule) <- zip constructors rules, constructorFamily constructor == name]
               in Map.insert name (familyDefinition families family own ownRules) environment
          )
          constructorGlobals
          (zip headers checked)
  let final = foldr (uncurry Map.insert) withRules recursors
  checkRules final [(inductiveName (familyDeclaration family), inductiveEliminator (familyDeclaration family)) | family <- headers]
  pure (K.Environment final)
finishInductives globals [] _ _ = pure (K.Environment globals)

familyDefinition :: [SymbolId] -> Family -> [Constructor] -> [Term] -> Definition
familyDefinition families Family {familyDeclaration = InductiveDeclaration {..}, familyIndices} constructors rules =
  Definition
    inductiveUniverses
    inductiveConstraints
    inductiveType
    ( TypeConstructor
        ( InductiveInfo
            families
            inductiveParameters
            inductiveParameters
            (map fst familyIndices)
            [(constructorName constructor, constructorFields constructor) | constructor <- constructors]
            rules
        )
    )

-- an auxiliary target is a checked alias for an ordinary container application,
-- never a new public nominal type. its temporary constructors exist only while
-- the ordinary mutual checker certifieth positivity and termination.
data NestedTarget = NestedTarget
  { nestedDeclaration :: InductiveDeclaration,
    nestedCarrier :: Term,
    nestedParameterCount :: Int,
    nestedConstructors :: [(SymbolId, SymbolId, Term)]
  }

potentialNested :: [SymbolId] -> Term -> Bool
potentialNested families term =
  ( case termSpine term of
      (Global family _, arguments) | family `elem` families -> any (potentialNested families . snd) arguments
      (_, arguments@(_ : _)) -> any (containsFamilies families . snd) arguments
      _ -> False
  )
    || any (potentialNested families . snd) (children term)

specialiseNested :: Globals -> Map.Map SymbolId Family -> [Family] -> K.Typing ([InductiveDeclaration], [NestedTarget])
specialiseNested _ _ [] = pure ([], [])
specialiseNested globals peers families@(first : _) = do
  runStateT (traverse rewriteDeclaration families <* close 0) []
  where
    declaration = familyDeclaration first
    parameters = familyParameters first
    parameterCount = length parameters
    levels = map LParam [0 .. inductiveUniverses declaration - 1]
    rootNames = Map.keys peers
    wrap constructor body = foldr (\(_, domain) result -> constructor Implicit domain result) body parameters
    parameterContext = bindTelescope globals K.emptyContext parameters
    rewriteDeclaration family = do
      let InductiveDeclaration {inductiveName = owner, inductiveConstructors = declared} = familyDeclaration family
      -- each signature is checked with the earlier constructors known, as
      -- a path constructor's ends may name them.
      (_, constructors) <-
        mapAccumM
          ( \current (index, (name, annotation)) -> do
              -- check the original signature before any parameter is specialised:
              -- an erased or phantom container parameter must not hide ill typing.
              lift (K.checkType current K.emptyContext annotation)
              normal <- lift (lift (N.normalise current 0 annotation))
              rewritten <- rewrite 0 normal
              pure (Map.insert name (Definition (inductiveUniverses declaration) (inductiveConstraints declaration) annotation (DataConstructor owner index)) current, (name, rewritten))
          )
          globals
          (zip [0 ..] declared)
      pure (familyDeclaration family) {inductiveConstructors = constructors}
    rewrite depth term = case termSpine term of
      (Global name _, _) | Just family <- Map.lookup name peers -> do
        -- every source-family application is saturated and uniform, even
        -- when hidden inside a fixed container argument.
        lift (validateOccurrence depth family term)
        pure term
      (Global container universeArguments, arguments)
        | any (containsFamilies rootNames . snd) arguments,
          Just Definition {definitionBody = TypeConstructor info} <- Map.lookup container globals -> do
            unless (null (inductiveIndexPlicities info)) (lift (K.failure "nested recursion in indexed containers is not supported"))
            unless (length arguments == inductiveParameterCount info) (lift (K.failure "nested container application must be saturated"))
            traverse_ (lift . validateRootArguments depth . snd) arguments
            carrier <- lift (lift (projectParameters depth term))
            targets <- get
            target <- case find ((== carrier) . nestedCarrier) targets of
              Just target -> pure (nestedDeclaration target)
              Nothing -> do
                -- specialise every peer with the same fixed parameter vector.
                forM_ [peer | peer <- inductiveFamilies info, Just Definition {definitionBody = TypeConstructor _} <- [Map.lookup peer globals]] \peer -> do
                  let candidate = applyArguments (Global peer universeArguments) (snd (termSpine carrier))
                  existing <- get
                  unless (any ((== candidate) . nestedCarrier) existing) (addTarget peer universeArguments candidate)
                created <- get
                maybe (lift (K.failure "missing nested target")) (pure . nestedDeclaration) (find ((== carrier) . nestedCarrier) created)
            pure (applyArguments (Global (inductiveName target) levels) [(plicity, Local (depth - position - 1)) | (position, (plicity, _)) <- zip [0 ..] parameters])
      _ -> mapChildren (\binders -> rewrite (depth + binders)) term
    validateRootArguments depth term = case termSpine term of
      (Global name _, _) | Just family <- Map.lookup name peers -> validateOccurrence depth family term
      _ -> traverse_ (\(binders, child) -> validateRootArguments (depth + binders) child) (children term)
    validateOccurrence depth family term = do
      let (headTerm, args) = termSpine term
          expected = map fst (familyParameters family ++ familyIndices family)
      unless (map fst args == expected) (K.failure "inductive result requireth every parameter and index")
      when (any (containsFamilies rootNames . snd) args) (K.failure "inductive family cannot occur inside its arguments")
      unless (map snd (take parameterCount args) == [Local (depth - position - 1) | position <- [0 .. parameterCount - 1]]) (K.failure "nested recursive parameters must remain uniform")
      case headTerm of
        Global _ actual -> do
          unless (length actual == length levels) (K.failure "wrong number of inductive universe arguments")
          traverse_ K.oblige (zipWith LevelEqual actual levels)
        _ -> K.failure "invalid nested family application"
    -- only the shared parameter telescope may appear in a specialisation key.
    -- constructor fields and function inputs cannot grow an infinite worklist.
    projectParameters depth = traverseScoped \bound term descend -> case term of
      Local index
        | index >= bound ->
            let level = depth - (index - bound) - 1
             in if level >= 0 && level < parameterCount
                  then pure (Local (parameterCount - level - 1 + bound))
                  else Left "nested container arguments cannot depend on constructor-local variables"
      _ -> descend
    addTarget container universeArguments carrier = do
      existing <- get
      let SymbolId owner root = inductiveName declaration
          label = SymbolId owner ("#nested_" ++ root ++ "_" ++ show (length existing))
          kind = foldr (uncurry Pi) (Sort (familySort first)) parameters
          args = snd (termSpine carrier)
      when (Map.member label globals) (lift (K.failure "duplicate nested target identity"))
      context <- lift parameterContext
      lift (K.inferTerm globals context carrier) >>= \case
        N.VSort sort -> lift (K.oblige (LevelEqual sort (familySort first)))
        _ -> lift (K.failure "nested container application must be a type")
      info <- lift (lift (inductiveInfo globals container))
      constructors <- forM (zip [0 :: Int ..] (inductiveConstructorInfo info)) \(index, (original, _)) -> do
        let temporary = SymbolId owner ("#nested_constructor_" ++ root ++ "_" ++ show (length existing) ++ "_" ++ show index)
            applied = applyArguments (Global original universeArguments) [(Implicit, argument) | (_, argument) <- args]
        fieldType <- lift (K.inferTerm globals context applied)
        annotation <- lift (lift (N.quote globals parameterCount fieldType))
        pure (temporary, original, wrap Lambda applied, wrap Pi annotation)
      let temporary = declaration {inductiveName = label, inductiveEliminator = inductionSymbol label, inductiveType = kind, inductiveConstructors = [(name, annotation) | (name, _, _, annotation) <- constructors]}
      modify (++ [NestedTarget temporary carrier (inductiveParameterCount info) [(name, original, body) | (name, original, body, _) <- constructors]])
    close position = do
      targets <- get
      case drop position targets of
        target : _ -> do
          constructors <- traverse (traverse (rewrite 0)) (inductiveConstructors (nestedDeclaration target))
          modify (zipWith (\index current -> if index == position then current {nestedDeclaration = (nestedDeclaration current) {inductiveConstructors = constructors}} else current) [0 ..])
          close (position + 1)
        [] -> pure ()

restoreNested :: Globals -> [Family] -> [NestedTarget] -> K.Environment -> K.Typing K.Environment
restoreNested _ [] _ certified = pure certified
restoreNested original families@(first : _) targets (K.Environment certified) = do
  let targetTable = Map.fromList [(inductiveName (nestedDeclaration target), target) | target <- targets]
      wrappers =
        Map.fromList
          ( [(inductiveName (nestedDeclaration target), foldr (uncurry Lambda) (nestedCarrier target) (familyParameters first)) | target <- targets]
              ++ [(temporary, body) | target <- targets, (temporary, _, body) <- nestedConstructors target]
          )
      constructorNames = Map.fromList [(temporary, actual) | target <- targets, (temporary, actual, _) <- nestedConstructors target]
      restore =
        runIdentity
          . traverseScoped
            ( \_ term descend -> case term of
                Global name _ | Just body <- Map.lookup name wrappers -> pure body
                _ -> descend
            )
      metadata info =
        info
          { inductiveConstructorInfo = [(Map.findWithDefault name name constructorNames, [(plicity, restore ty, recursive) | (plicity, ty, recursive) <- fields]) | (name, fields) <- inductiveConstructorInfo info],
            inductiveRules = map restore (inductiveRules info)
          }
      rewrite name definition@Definition {definitionBody} =
        definition
          { definitionType = restore (definitionType definition),
            definitionBody = case definitionBody of
              TypeConstructor info | Just target <- Map.lookup name targetTable -> EliminationTarget ((metadata info) {inductiveConstructorParameterCount = nestedParameterCount target}) (wrappers Map.! name)
              TypeConstructor info -> TypeConstructor (metadata info)
              body -> body
          }
      own = Map.mapWithKey rewrite (Map.difference certified original)
      public = foldr Map.delete own (Map.keys constructorNames)
      final = Map.union public original
      -- recursors are opaque during the independent rule check. the clone
      -- certificate justifieth recursion; typing alone doth not prove it.
      members = [(inductiveName declaration, inductiveEliminator declaration) | declaration <- map familyDeclaration families ++ map nestedDeclaration targets]
      opaque = opaqueRecursors final (map snd members)
  forM_ (Map.elems public) \definition@Definition {definitionType, definitionBody} -> do
    K.checkType opaque K.emptyContext definitionType
    case definitionBody of
      EliminationTarget _ body -> K.checkTerm opaque K.emptyContext body definitionType
      _ -> pure ()
    lift (traverse_ (K.validLevel (Just (definitionUniverses definition)) False) (termLevels definitionType))
  checkRules final members
  pure (K.Environment final)

opaqueRecursors :: Globals -> [SymbolId] -> Globals
opaqueRecursors = foldr (Map.adjust (\definition -> definition {definitionBody = Assumption}))

-- the native and restored rules use one check. motives and methods have the
-- common prefix; actual fields follow without hypothesis binders. a private
-- target's alias supplieth the original constructor parameters and universes.
checkRules :: Globals -> [(SymbolId, SymbolId)] -> K.Typing ()
checkRules _ [] = pure ()
checkRules globals members@((first, firstRecursor) : _) = do
  (firstInfo, count, _) <- lift (eliminatorCounts globals first)
  recursor <- maybe (K.failure "missing inductive recursor") pure (Map.lookup firstRecursor globals)
  let parameters = inductiveParameterCount firstInfo
      prefix = take count (fst (termTelescope (definitionType recursor)))
      opaque = opaqueRecursors globals (map snd members)
  context <- bindTelescope opaque K.emptyContext prefix
  forM_ (zip [parameters ..] members) \(motive, (family, eliminator)) -> do
    info <- lift (inductiveInfo globals family)
    definition <- maybe (K.failure "missing inductive target") pure (Map.lookup family globals)
    own <- maybe (K.failure "missing inductive recursor") pure (Map.lookup eliminator globals)
    let levels = map LParam [0 .. definitionUniverses definition - 1]
        recursorLevels = map LParam [0 .. definitionUniverses own - 1]
    unless (length (inductiveConstructorInfo info) == length (inductiveRules info)) (K.failure "missing inductive computation rule")
    forM_ (zip (inductiveConstructorInfo info) (inductiveRules info)) \((constructor, fields), rule) -> do
      fieldContext <-
        foldM
          ( \current (_, annotation, _) -> do
              let preceding = K.contextDepth current - count
              moved <- lift (renameTerm ([0 .. parameters - 1] ++ [count .. count + preceding - 1]) (count + preceding) annotation)
              K.bind current <$> K.evaluate opaque current moved
          )
          context
          fields
      let depth = K.contextDepth fieldContext
          shared = [(Implicit, localAt depth index) | index <- [0 .. parameters - 1]]
          values = [(plicity, localAt depth (count + position)) | (position, (plicity, _, _)) <- zip [0 ..] fields]
      value <- case definitionBody definition of
        EliminationTarget _ _ -> do
          let visibility = map fst (take parameters (fst (termTelescope (definitionType definition))))
              application = applyArguments (Global family levels) (zip visibility (map snd shared))
          carrier <- K.evaluate opaque fieldContext application >>= lift . N.quote opaque depth
          case termSpine carrier of
            (Global _ actualLevels, arguments) -> pure (applyArguments (Global constructor actualLevels) ([(Implicit, argument) | (_, argument) <- arguments] ++ values))
            _ -> K.failure "invalid nested target carrier"
        _ -> pure (applyArguments (Global constructor levels) (shared ++ values))
      resultType <- K.inferTerm opaque fieldContext value >>= lift . N.quote opaque depth
      case resultType of
        -- a path constructor's rule is a path over the motive along it,
        -- between the recursor at its ends, at each point of an end that
        -- is a path. the recursor computeth there by the other rules, so
        -- they must give the methods' ends.
        Path {} -> do
          let indicesOf ty = drop (inductiveConstructorParameterCount info) (snd (termSpine ty))
              prefixAt at = [(if level < parameters then Implicit else Explicit, localAt at level) | level <- [0 .. count - 1]]
              under term left right = PathApply (shiftTerm 1 term) (Local 0) (shiftTerm 1 left) (shiftTerm 1 right)
              expected at term = \case
                Path line left right -> Path (expected (at + 1) (under term left right) line) (lifted at left (substituteTerm IntervalZero line)) (lifted at right (substituteTerm IntervalOne line))
                ty -> applyArguments (localAt at motive) (indicesOf ty ++ [(Explicit, term)])
              lifted at term = \case
                Path line left right -> PathLambda (lifted (at + 1) (under term left right) line)
                ty -> applyArguments (Global eliminator recursorLevels) (prefixAt at ++ indicesOf ty ++ [(Explicit, term)])
          K.checkTerm globals fieldContext rule (expected depth value resultType)
        _ -> do
          let indices = drop (inductiveConstructorParameterCount info) (snd (termSpine resultType))
              expected = applyArguments (localAt depth motive) (indices ++ [(Explicit, value)])
          K.checkTerm opaque fieldContext rule expected

bindTelescope :: Globals -> K.Context -> Telescope -> K.Typing K.Context
bindTelescope globals = foldM (\current (_, domain) -> K.bind current <$> K.evaluate globals current domain)

checkMatchingTelescope :: Globals -> (Plicity -> Plicity -> K.Typing ()) -> String -> Telescope -> Telescope -> K.Typing K.Context
checkMatchingTelescope globals checkPlicity mismatch = go K.emptyContext
  where
    go context [] [] = pure context
    go context ((expectedPlicity, expected) : rest) ((actualPlicity, actual) : remaining) = do
      checkPlicity expectedPlicity actualPlicity
      expectedValue <- K.evaluate globals context expected
      actualValue <- K.evaluate globals context actual
      K.convert globals context actualValue expectedValue
      go (K.bind context actualValue) rest remaining
    go _ _ _ = K.failure mismatch

sharedParameters :: Globals -> Family -> Family -> K.Typing ()
sharedParameters globals left right = do
  _ <-
    checkMatchingTelescope
      globals
      (\expected actual -> unless (expected == actual) (K.failure "mutual inductive parameter visibility must agree"))
      "mutual inductive families require shared parameters"
      (familyParameters left)
      (familyParameters right)
  K.oblige (LevelEqual (familySort left) (familySort right))

checkConstructor :: Globals -> Map.Map SymbolId Family -> Family -> (SymbolId, Term) -> K.Typing Constructor
checkConstructor globals peers family@Family {familyDeclaration = InductiveDeclaration {..}, familyParameters = parameters, familySort = targetLevel} (name, annotation) = do
  K.checkType globals K.emptyContext annotation
  normal <- lift (constructorShape globals (Map.keys peers) annotation)
  let (binders, result) = termTelescope normal
      (inherited, fields) = splitAt inductiveParameters binders
  unless (length inherited == inductiveParameters) (K.failure "constructor is missing uniform parameters")
  parameterContext <-
    checkMatchingTelescope
      globals
      (\_ actual -> unless (actual == Implicit) (K.failure "constructor uniform parameters must be implicit"))
      "constructor uniform parameters do not match family"
      parameters
      inherited
  (fieldContext, classified) <- mapAccumM checkField parameterContext fields
  resultIndices <- case result of
    -- a path constructor's result is a path in its own family, constant
    -- along the path; its ends are checked as the recursor's methods take
    -- them.
    Path {} -> do
      let (dimension, innermost) = pathDepth result
      when (any (< dimension) (freeIndices innermost)) (K.failure "a path constructor's path must stay in its own type")
      familyApplication globals peers family fieldContext (shiftTerm (negate dimension) innermost)
    _ -> familyApplication globals peers family fieldContext result
  pure (Constructor name inductiveName normal classified resultIndices)
  where
    checkField context (plicity, domain) = do
      level <- K.checkType globals context domain
      K.oblige (LevelBelow level targetLevel)
      -- a recursive field endeth in one group family, directly or after
      -- function inputs that mention no group family: strictly positive.
      recursive <-
        if containsFamilies (Map.keys peers) domain
          then do
            let (inputs, result) = termTelescope domain
                -- a path field is a path, or a path of paths, in a group
                -- family, constant along each path.
                (dimension, innermost) = pathDepth result
            when (any (containsFamilies (Map.keys peers) . snd) inputs) (K.failure "inductive occurrence must be strictly positive")
            when (dimension > 0 && not (null inputs)) (K.failure "a path field cannot take inputs")
            when (any (< dimension) (freeIndices innermost)) (K.failure "a path field must stay in its own type")
            inputContext <- bindTelescope globals context inputs
            peer <- case fst (termSpine innermost) of
              Global name _ | Just member <- Map.lookup name peers -> pure member
              _ -> K.failure "inductive occurrence must be a direct saturated family application"
            familyApplication globals peers peer inputContext (shiftTerm (negate dimension) innermost)
            let Family {familyDeclaration = InductiveDeclaration {inductiveName = target}} = peer
            pure (Just target)
          else pure Nothing
      value <- K.evaluate globals context domain
      pure (K.bind context value, (plicity, domain, recursive))

-- a constructor's signature is stored as a declared type is: a field that
-- nameth no family of the group keepeth its definitions folded, so a field
-- `valid: at regular_holdeth` is not unfolded into the rational computation
-- it nameth, nor a uniform parameter `s: ℝ quotient ≈` into real
-- equivalence: parameters are matched by conversion. the result and every
-- field that nameth a group family are normalised, since positivity readeth
-- their structure. a folded field hideth no family, for every definition it
-- nameth was checked before the group.
constructorShape :: Globals -> [SymbolId] -> Term -> Either String Term
constructorShape globals families annotation = do
  let normaliser = N.closed globals
  signature <- N.evaluateGlued normaliser [] annotation >>= N.quoteSignatureWith normaliser 0
  let go depth (Pi plicity domain codomain)
        | not (containsFamilies families domain) = Pi plicity domain <$> go (depth + 1) codomain
        | otherwise = Pi plicity <$> N.normalise globals depth domain <*> go (depth + 1) codomain
      go depth result = N.normalise globals depth result
  go 0 signature

-- a family occurrence is a saturated application of the family, never inside
-- its own parameters or indices.
familyApplication :: Globals -> Map.Map SymbolId Family -> Family -> K.Context -> Term -> K.Typing [(Plicity, Term)]
familyApplication globals peers Family {familyDeclaration = InductiveDeclaration {..}, familyParameters = parameters, familyIndices = indices} context term = do
  let (headTerm, arguments) = termSpine term
      expectedPlicities = map fst (parameters ++ indices)
  levels <- case headTerm of
    Global name universeArguments | name == inductiveName -> pure universeArguments
    _ -> K.failure "inductive occurrence must be a direct saturated family application"
  unless (length levels == inductiveUniverses) (K.failure "wrong number of inductive universe arguments")
  traverse_ K.oblige (zipWith LevelEqual levels (map LParam [0 .. inductiveUniverses - 1]))
  unless (length arguments == length expectedPlicities && map fst arguments == expectedPlicities) (K.failure "inductive result requireth every parameter and index")
  when (any (containsFamilies (Map.keys peers) . snd) arguments) (K.failure "inductive family cannot occur inside its arguments")
  let (actualParameters, resultIndices) = splitAt inductiveParameters arguments
  forM_ (zip [0 ..] actualParameters) \(position, (_, argument)) -> do
    actual <- K.evaluate globals context argument
    expected <- K.evaluate globals context (Local (K.contextDepth context - position - 1))
    K.convert globals context actual expected
  pure resultIndices

-- generated signatures use stable binder levels while construction proceeds.
-- original constructor levels map to field levels; induction hypotheses add
-- extra binders without appearing in that map. quotation back to indices is
-- explicit below, so later dependent fields retain their original references.
generateRecursor :: [Family] -> [Constructor] -> Family -> Either String Term
generateRecursor families constructors target@Family {familyDeclaration = InductiveDeclaration {inductiveUniverses}, familyParameters = parameters, familyIndices = indices} = do
  motiveTypes <- zipWithM (\depth family -> motiveType family depth parameterLevels (familyIndices family)) [parameterCount ..] families
  let methodDepth = parameterCount + length families
  methods <- zipWithM methodType [methodDepth ..] constructors
  inner <- indexBinders (methodDepth + length constructors) parameterLevels indices
  pure (foldr (Pi Implicit . snd) (foldr (Pi Explicit) inner (motiveTypes ++ methods)) parameters)
  where
    parameterCount = length parameters
    levels = map LParam [0 .. inductiveUniverses - 1]
    motives = Map.fromList [(inductiveName (familyDeclaration family), (parameterCount + index, LParam (inductiveUniverses + index))) | (index, family) <- zip [0 ..] families]
    parameterLevels = [0 .. parameterCount - 1]
    overIndices family finish = go
      where
        go depth mapping [] = Pi Explicit (familyTerm family depth mapping) <$> finish depth mapping
        go depth mapping ((plicity, domain) : rest) = do
          moved <- renameTerm mapping depth domain
          Pi plicity moved <$> go (depth + 1) (mapping ++ [depth]) rest
    motiveType family depth mapping = overIndices family (\_ _ -> Sort . snd <$> motiveOf (inductiveName (familyDeclaration family))) depth mapping
    methodType depth Constructor {..} = fields depth parameterLevels [] constructorFields
      where
        -- `hypotheses` giveth the binder level of each recursive field's
        -- hypothesis, by the field's position in the constructor's type.
        -- a point constructor's method giveth the motive at the
        -- constructor; a path constructor's is a path over the motive along
        -- it, between its ends as the methods take them.
        fields current mapping hypotheses [] =
          let self =
                applyArguments
                  (Global constructorName levels)
                  ([(Implicit, localAt current level) | level <- parameterLevels] ++ zipWith (\(plicity, _, _) level -> (plicity, localAt current level)) constructorFields (drop parameterCount mapping))
           in over current mapping [] hypotheses self (snd (termTelescope constructorType))
        fields current mapping hypotheses ((plicity, domain, recursive) : remaining) = do
          moved <- renameTerm mapping current domain
          let extended = mapping ++ [current]
          remainder <- case recursive of
            -- a path field's hypothesis is a path over the motive along it.
            Just _ | ([], Path {}) <- termTelescope domain -> do
              hypothesis <- over (current + 1) mapping [] hypotheses (Local 0) domain
              Pi Explicit hypothesis <$> fields (current + 2) extended (hypotheses ++ [(length mapping, current + 1)]) remaining
            Just family -> do
              -- the hypothesis for a function field `k` is `[inputs, motive (inputs k)]`.
              movedField <- renameTerm mapping (current + 1) domain
              let (inputs, result) = termTelescope movedField
                  inputCount = length inputs
                  familyArguments = snd (termSpine result)
                  applied = applyArguments (Local inputCount) [(plicity, Local (inputCount - position - 1)) | (position, (plicity, _)) <- zip [0 ..] inputs]
              (motiveLevel, _) <- motiveOf family
              let conclusion = applyArguments (localAt (current + 1 + inputCount) motiveLevel) (drop parameterCount familyArguments ++ [(Explicit, applied)])
                  hypothesis = foldr (uncurry Pi) conclusion inputs
                  direct = [(length mapping, current + 1) | null inputs]
              Pi Explicit hypothesis <$> fields (current + 2) extended (hypotheses ++ direct) remaining
            Nothing -> fields (current + 1) extended hypotheses remaining
          pure (Pi plicity moved remainder)
    -- the motive at a value of a group family, or along a path of one, at
    -- each point, a path over the motive between the path's ends as the
    -- methods take them. `intervals` holdeth the constructor levels bound
    -- by the paths passed so far.
    over current mapping intervals hypotheses term ty = case ty of
      Path line left right -> do
        let inner = current + 1
        applied <- PathApply (shiftTerm 1 term) (Local 0) <$> renameTerm mapping inner left <*> renameTerm mapping inner right
        Path
          <$> over inner (mapping ++ [current]) (intervals ++ [length mapping]) hypotheses applied line
          <*> boundary current mapping intervals hypotheses left
          <*> boundary current mapping intervals hypotheses right
      _ -> do
        family <- case fst (termSpine ty) of
          Global name _ -> pure name
          _ -> Left "missing inductive family"
        (motiveLevel, _) <- motiveOf family
        resultIndices <- traverse (moveArgument mapping current) (drop parameterCount (snd (termSpine ty)))
        pure (applyArguments (localAt current motiveLevel) (resultIndices ++ [(Explicit, term)]))
    -- a path's end, over the parameters and fields, as the recursor taketh
    -- it: a recursive or path field is its hypothesis, a constructor is its
    -- method applied to its fields, each recursive one followed by its own
    -- end so taken, and a path or a path's application is taken at each
    -- point.
    boundary current mapping intervals hypotheses term = case term of
      PathLambda body -> PathLambda <$> boundary (current + 1) (mapping ++ [current]) (intervals ++ [length mapping]) hypotheses body
      PathApply path at left right ->
        PathApply
          <$> boundary current mapping intervals hypotheses path
          <*> renameTerm mapping current at
          <*> boundary current mapping intervals hypotheses left
          <*> boundary current mapping intervals hypotheses right
      _ -> case termSpine term of
        (Local index, [])
          | Just level <- lookup (length mapping - index - 1) hypotheses -> pure (localAt current level)
          | (length mapping - index - 1) `elem` intervals -> renameTerm mapping current term
        (Global name _, arguments)
          | Just methodIndex <- elemIndex name (map constructorNameOf constructors),
            Constructor {constructorFields = known} <- constructors !! methodIndex,
            length arguments == parameterCount + length known -> do
              values <- zipWithM (end current mapping intervals hypotheses) known (drop parameterCount arguments)
              pure (applyArguments (localAt current (parameterCount + length families + methodIndex)) (concat values))
        _ -> Left "a path constructor's ends must be built from constructors, recursive fields, and their paths"
    end current mapping intervals hypotheses (plicity, _, recursive) (_, argument) = do
      moved <- renameTerm mapping current argument
      case recursive of
        Nothing -> pure [(plicity, moved)]
        Just _ -> (\taken -> [(plicity, moved), (Explicit, taken)]) <$> boundary current mapping intervals hypotheses argument
    constructorNameOf Constructor {constructorName = name} = name
    indexBinders =
      overIndices target \depth mapping -> do
        (motiveLevel, _) <- motiveOf (inductiveName (familyDeclaration target))
        let indexValues = zipWith (\(plicity, _) level -> (plicity, localAt (depth + 1) level)) indices (drop parameterCount mapping)
        pure (applyArguments (localAt (depth + 1) motiveLevel) (indexValues ++ [(Explicit, Local 0)]))
    familyTerm family depth mapping =
      applyArguments (Global (inductiveName (familyDeclaration family)) levels) (zipWith (\(plicity, _) level -> (plicity, localAt depth level)) (familyParameters family ++ familyIndices family) mapping)
    motiveOf family = maybe (Left "missing inductive family motive") Right (Map.lookup family motives)
    moveArgument mapping depth = traverse (renameTerm mapping depth)

-- a rule is scoped over the shared prefix and the actual constructor fields.
-- its recursive calls are ordinary checked core terms, reused by both evaluators.
generateRule :: [Family] -> [Constructor] -> Constructor -> Either String Term
generateRule [] _ _ = Left "missing inductive group"
generateRule families@(firstFamily : _) constructors Constructor {..} = do
  methodIndex <- maybe (Left "missing inductive method") pure (elemIndex constructorName (map constructorNameOf constructors))
  arguments <- fmap concat $ forM (zip [0 ..] constructorFields) \(position, (plicity, domain, recursive)) -> do
    let field = localAt depth (prefixCount + position)
        mapping = parameterLevels ++ [prefixCount .. prefixCount + position - 1]
    case recursive of
      Nothing -> pure [(plicity, field)]
      -- a path field's hypothesis is the recursor at each point of it.
      Just _ | ([], Path {}) <- termTelescope domain -> do
        moved <- renameTerm mapping depth domain
        hypothesis <- lifted depth field moved
        pure [(plicity, field), (Explicit, hypothesis)]
      Just target -> do
        family <- maybe (Left "missing recursive target") pure (Map.lookup target peers)
        moved <- renameTerm mapping depth domain
        let (inputs, result) = termTelescope moved
            inputCount = length inputs
            current = depth + inputCount
            child = applyArguments (localAt current (prefixCount + position)) [(visibility, Local (inputCount - index - 1)) | (index, (visibility, _)) <- zip [0 ..] inputs]
            indices = drop parameterCount (snd (termSpine result))
            common = [(if level < parameterCount then Implicit else Explicit, localAt current level) | level <- [0 .. prefixCount - 1]]
            call = applyArguments (Global (inductiveEliminator (familyDeclaration family)) recursorLevels) (common ++ indices ++ [(Explicit, child)])
            hypothesis = foldr (uncurry Lambda) call inputs
        pure [(plicity, field), (Explicit, hypothesis)]
  pure (applyArguments (localAt depth (parameterCount + length families + methodIndex)) arguments)
  where
    lifted current term = \case
      Path line left right -> PathLambda <$> lifted (current + 1) (PathApply (shiftTerm 1 term) (Local 0) (shiftTerm 1 left) (shiftTerm 1 right)) line
      ty -> do
        family <- case fst (termSpine ty) of
          Global name _ | Just family <- Map.lookup name peers -> pure family
          _ -> Left "missing recursive target"
        let common = [(if level < parameterCount then Implicit else Explicit, localAt current level) | level <- [0 .. prefixCount - 1]]
        pure (applyArguments (Global (inductiveEliminator (familyDeclaration family)) recursorLevels) (common ++ drop parameterCount (snd (termSpine ty)) ++ [(Explicit, term)]))
    first = familyDeclaration firstFamily
    parameterCount = inductiveParameters first
    prefixCount = parameterCount + length families + length constructors
    depth = prefixCount + length constructorFields
    parameterLevels = [0 .. parameterCount - 1]
    recursorLevels = map LParam [0 .. inductiveUniverses first + length families - 1]
    peers = Map.fromList [(inductiveName (familyDeclaration family), family) | family <- families]
    constructorNameOf Constructor {constructorName = name} = name

localAt :: Int -> Int -> Term
localAt depth level = Local (depth - level - 1)

renameTerm :: [Int] -> Int -> Term -> Either String Term
renameTerm mapping depth = traverseScoped renameLocal
  where
    renameLocal bound (Local index) _
      | index < 0 = Left "negative inductive local index"
      | index < bound = pure (Local index)
      | otherwise = case drop (length mapping - (index - bound) - 1) mapping of
          level : _ | index - bound < length mapping -> pure (Local (depth - level - 1 + bound))
          _ -> Left "inductive term outside its telescope"
    renameLocal _ Meta {} _ = Left "unresolved term inference hole in inductive declaration"
    renameLocal _ _ descend = descend

containsFamilies :: [SymbolId] -> Term -> Bool
containsFamilies names term = not (null [() | Global name _ <- subterms term, name `elem` names])

selfUniverses :: SymbolId -> Term -> [[Level]]
selfUniverses name term = [levels | Global identity levels <- subterms term, identity == name]

replaceFamilyUniverses :: [SymbolId] -> [Level] -> Term -> Term
replaceFamilyUniverses families levels = runIdentity . traverseScoped replace
  where
    replace _ (Global identity _) _ | identity `elem` families = pure (Global identity levels)
    replace _ _ descend = descend

isPathResult :: Term -> Bool
isPathResult Path {} = True
isPathResult _ = False

-- how many paths a type nesteth, and the type within them, scoped under
-- each path's point.
pathDepth :: Term -> (Int, Term)
pathDepth (Path line _ _) = let (depth, innermost) = pathDepth line in (depth + 1, innermost)
pathDepth term = (0, term)
