-- | how a class's dictionary holdeth its parents. a parent is one field, a
-- whole dictionary, unless it overlappeth an earlier parent: two parents that
-- apply one ancestor class to the same arguments share one dictionary of it.
-- the later parent is then merged, as in lean's `extends`: the class holdeth
-- only the later parent's own pieces, and the parent's accessor rebuildeth
-- its dictionary from them and the shared ancestor. conversion on one-
-- constructor types maketh both ways to the ancestor equal, so the kernel
-- needeth no rule for it.
--
-- a merged parent's pieces are given as paths: the constructor fields to read
-- in turn from that parent's dictionary.
module Tung.Source.Parent
  ( Binding (..),
    bindParents,
    closeBindings,
    mergedParents,
    foldMerged,
    parentType,
    parentAccessor,
    accessorApplied,
    accessorPlicity,
    projected,
    classApplication,
    dictionaryConstructor,
    reachable,
  )
where

import Control.Monad (foldM, foldM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, gets, modify)
import Data.Functor.Identity (Identity (..))
import Data.List (stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, listToMaybe)
import Data.Set qualified as Set
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (SymbolId (..))
import Tung.Source.Environment
import Tung.Source.Expression (inferAnnotation)
import Tung.Source.Instance (solveDeterminedInstances)
import Tung.Source.Scope
import Tung.Source.Syntax (Expression)
import Tung.Source.Unify qualified as E

type Elaboration = E.Elaboration

-- one local of a class constructor's scope, after the class's parameters: a
-- field, with the number of the parent it wholly holdeth, or a merged parent's
-- type, value, and pieces. parents are counted as their accessors are, from 1.
data Binding
  = Held (Maybe Int) Plicity Term
  | Merged Int Term Term [[Int]]

-- a dictionary's type and value.
type Dictionary = (N.Value, N.Value)

data Building = Building
  { buildingScope :: Scope,
    buildingKnown :: [Dictionary],
    buildingBindings :: [Binding]
  }

-- bindeth a class's parents in order, each under the ones before it.
bindParents :: K.Environment -> Names -> Scope -> [Expression] -> Elaboration (Scope, [Binding])
bindParents environment names outer parents =
  evalStateT (mapM_ bind (zip [1 ..] parents) >> gets (\Building {..} -> (buildingScope, buildingBindings))) (Building outer [] [])
  where
    bind (index, parent) = do
      scope <- gets buildingScope
      ty <- lift do
        (annotation, _) <- inferAnnotation environment names scope parent
        solveDeterminedInstances environment names
        evalArgument scope annotation
      let name = Just ("#parent_" ++ show index)
      merging <- available environment names scope ty >>= maybe (overlappeth environment names ty) (const (pure True))
      if merging
        then do
          (value, pieces) <- obtain environment names ty
          Building {buildingScope = current} <- get
          annotation <- lift (quoteFolded current ty)
          term <- lift (quoteFolded current value)
          know ty value
          modify \building -> building {buildingScope = define current name value ty, buildingBindings = buildingBindings building ++ [Merged index annotation term pieces]}
        else hold (Just index) name Implicit ty >>= know ty

know :: N.Value -> N.Value -> StateT Building Elaboration ()
know ty value = modify \building -> building {buildingKnown = buildingKnown building ++ [(ty, value)]}

-- a new field of the class being declared.
hold :: Maybe Int -> Maybe String -> Plicity -> N.Value -> StateT Building Elaboration N.Value
hold parent name plicity ty = do
  scope <- gets buildingScope
  annotation <- lift (quoteFolded scope ty)
  modify \building -> building {buildingScope = extend scope name ty, buildingBindings = buildingBindings building ++ [Held parent plicity annotation]}
  pure (N.VNeutral (N.NLocal (depth scope)))

-- a dictionary of the given class: a known one, one rebuilt around the parts
-- it shareth with the known ones, or a new field. the paths lead from it to
-- each field made for it, in order.
obtain :: K.Environment -> Names -> N.Value -> StateT Building Elaboration (N.Value, [[Int]])
obtain environment names ty = do
  scope <- gets buildingScope
  available environment names scope ty >>= \case
    Just value -> pure (value, [])
    Nothing -> do
      merging <- overlappeth environment names ty
      if merging then rebuild environment names ty else (,[[]]) <$> hold Nothing Nothing Implicit ty

rebuild :: K.Environment -> Names -> N.Value -> StateT Building Elaboration (N.Value, [[Int]])
rebuild environment names ty = do
  (family, levels, arguments, ClassInfo {classPieces}) <- lift (classApplication names ty >>= maybe (E.failure "a parent must apply a class") pure)
  constructor <- lift (dictionaryConstructor environment family)
  signature <- lift (inferCore emptyScope (Global constructor levels) >>= \start -> foldM (flip instantiated) start (map snd arguments))
  let parents (fields, dictionaries, paths, current) (index, held) = case held of
        Nothing -> do
          domain <- lift (domainOf current)
          (value, made) <- remember domain
          next <- lift (instantiated value current)
          pure (fields ++ [value], dictionaries ++ [value], paths ++ map (length fields :) made, next)
        Just pieces -> do
          domain <- lift (parentType environment family levels (map snd arguments) fields dictionaries index)
          (value, made) <- remember domain
          values <- lift (traverse (projection value) pieces)
          next <- lift (foldM (flip instantiated) current values)
          moved <- lift (traverse (relocated (length fields) pieces) made)
          pure (fields ++ values, dictionaries ++ [value], paths ++ moved, next)
      members fields paths current =
        lift (E.force current) >>= \case
          N.VPi plicity domain _ -> do
            value <- hold Nothing Nothing plicity domain
            next <- lift (instantiated value current)
            members (fields ++ [value]) (paths ++ [[length fields]]) next
          _ -> pure (fields, paths)
  (parentFields, _, parentPaths, rest) <- foldM parents ([], [], [], signature) (zip [1 ..] classPieces)
  (fields, paths) <- members parentFields parentPaths rest
  scope <- gets buildingScope
  value <- lift do
    let Definition {definitionType} = globals environment Map.! constructor
        plicities = map fst (fst (termTelescope definitionType))
    inputs <- traverse (quoteFolded scope) (map snd arguments ++ fields)
    evalArgument scope (applyArguments (Global constructor levels) (zip plicities inputs))
  pure (value, paths)
  where
    remember domain = do
      result@(value, _) <- obtain environment names domain
      result <$ know domain value
    projection value path = E.evaluateGlued (K.Context [value] []) (projected path (Local 0))
    domainOf current =
      E.force current >>= \case
        N.VPi _ domain _ -> pure domain
        _ -> E.failure "invalid class constructor"
    instantiated value current =
      E.force current >>= \case
        N.VPi _ _ codomain -> E.instantiate codomain value
        _ -> E.failure "invalid class constructor"
    -- a path from a merged parent, read from the class that holdeth its pieces.
    relocated base pieces path =
      maybe (E.failure "a merged parent lacketh a piece") pure (listToMaybe [base + index : rest | (index, piece) <- zip [0 ..] pieces, Just rest <- [stripPrefix piece path]])

-- a known dictionary of the same class at the same arguments. a type with an
-- unknown input is never taken for another.
available :: K.Environment -> Names -> Scope -> N.Value -> StateT Building Elaboration (Maybe N.Value)
available environment names scope ty = do
  known <- gets buildingKnown
  lift do
    classApplication names ty >>= \case
      Just (family, _, _, _) | not (null known) -> do
        found <- concat <$> traverse (ancestors environment names (Set.singleton family)) known
        open <- if null found then pure True else E.mentionsHole (scopeContext scope) ty
        if open then pure Nothing else firstMatch found
      _ -> pure Nothing
  where
    firstMatch = \case
      [] -> pure Nothing
      (other, value) : rest ->
        E.mentionsHole (scopeContext scope) other >>= \case
          False -> E.attempt (E.unify (scopeContext scope) other ty) >>= maybe (firstMatch rest) (const (pure (Just value)))
          True -> firstMatch rest

-- whether a dictionary of this class would hold an ancestor already known.
overlappeth :: K.Environment -> Names -> N.Value -> StateT Building Elaboration Bool
overlappeth environment names ty = do
  Building {buildingScope = scope, buildingKnown = known} <- get
  own <- lift (reached ty)
  others <- lift (Set.unions <$> traverse (reached . fst) known)
  let common = Set.intersection own others
      next = extend scope Nothing ty
  if Set.null common
    then pure False
    else do
      candidates <- lift (ancestors environment names common (ty, N.VNeutral (N.NLocal (depth scope))))
      anyM (fmap isJust . available environment names next . fst) candidates
  where
    reached value = maybe Set.empty (\(family, _, _, _) -> reachable names family) <$> classApplication names value
    anyM predicate = foldr (\value rest -> predicate value >>= \case True -> pure True; False -> rest) (pure False)

-- a class and every class above it.
reachable :: Names -> SymbolId -> Set.Set SymbolId
reachable names = go Set.empty
  where
    go seen family
      | Set.member family seen = seen
      | otherwise = foldl go (Set.insert family seen) (maybe [] classParents (Map.lookup family (nameClasses names)))

-- the dictionaries of the wanted classes that a dictionary holdeth, itself
-- among them.
ancestors :: K.Environment -> Names -> Set.Set SymbolId -> Dictionary -> Elaboration [Dictionary]
ancestors environment names wanted dictionary@(ty, value) =
  classApplication names ty >>= \case
    Nothing -> pure []
    Just (family, levels, arguments, ClassInfo {classParents}) -> do
      above <-
        sequence
          [ parent family levels (map snd arguments) index >>= ancestors environment names wanted
          | (index, parentFamily) <- zip [1 ..] classParents,
            not (Set.disjoint wanted (reachable names parentFamily))
          ]
      pure ([dictionary | Set.member family wanted] ++ concat above)
  where
    parent family levels arguments index = do
      let accessor = parentAccessor family index
          Definition {definitionType} = globals environment Map.! accessor
          (binders, result) = termTelescope definitionType
          context = K.Context (value : reverse arguments) []
          count = length binders
      parentLevelled <- E.fromEither (instantiateLevels levels result)
      (,)
        <$> E.evaluateGlued context parentLevelled
        <*> E.evaluateGlued context (applyArguments (Global accessor levels) [(plicity, Local (count - 1 - position)) | (position, (plicity, _)) <- zip [0 ..] binders])

-- the type of a class's parent, for a dictionary still being built: given the
-- class's arguments, its fields so far, and its parents' dictionaries so far.
-- the accessor's type nameth the dictionary only to read those.
parentType :: K.Environment -> SymbolId -> [Level] -> [N.Value] -> [N.Value] -> [N.Value] -> Int -> Elaboration N.Value
parentType environment family levels arguments fields dictionaries index = do
  let Definition {definitionType} = globals environment Map.! parentAccessor family index
  template <- E.fromEither (instantiateLevels levels (snd (termTelescope definitionType)))
  opened <- E.fromEither (traverseScoped open template)
  E.evaluateGlued (K.Context (reverse (arguments ++ fields ++ dictionaries)) []) opened
  where
    earlier = Map.fromList [(parentAccessor family position, position - 1) | position <- [1 .. length dictionaries]]
    inner = length dictionaries
    outer = inner + length fields
    open bound term descend = case term of
      Field position (Local local) | local == bound, position < length fields -> Right (Local (bound + outer - 1 - position))
      Apply {}
        | (Global symbol _, inputs@(_ : _)) <- termSpine term,
          Just position <- Map.lookup symbol earlier,
          (_, Local local) <- last inputs,
          local == bound ->
            Right (Local (bound + inner - 1 - position))
      Local local
        | local == bound -> Left "a parent's type nameth its class's own dictionary"
        | local > bound -> Right (Local (local - 1 + outer))
      _ -> descend

-- the constructor type under the class's parameters: a merged parent is no
-- field, so its value taketh its place.
closeBindings :: [Binding] -> Term -> Term
closeBindings bindings body = foldr close body bindings
  where
    close = \case
      Held _ plicity domain -> Pi plicity domain
      Merged _ _ value _ -> substituteTerm value

-- the merged parents of a checked class: each one's number, pieces, and its
-- accessor's body and type, under the class's parameters and its dictionary.
-- the class's universe parameters stay rigid, so its accessors share them.
mergedParents :: K.Environment -> Names -> SymbolId -> [Maybe String] -> [Expression] -> Elaboration [(Int, [[Int]], Term, Term)]
mergedParents environment names family parameters parents = do
  constructor <- dictionaryConstructor environment family
  let Definition {definitionUniverses, definitionType} = globals environment Map.! constructor
      levels = map LParam [0 .. definitionUniverses - 1]
      Definition {definitionType = familyType} = globals environment Map.! family
      plicities = map fst (take count (fst (termTelescope familyType)))
  signature <- E.evaluate K.emptyContext definitionType
  (scope, rest) <- foldM (\(scope, current) name -> E.force current >>= \case N.VPi _ domain codomain -> bindDomain scope name domain codomain; _ -> E.failure "invalid class constructor") (emptyScope, signature) parameters
  (final, bindings) <- bindParents environment names scope parents
  -- the parents were elaborated anew, so their levels are fixed by the
  -- fields the class was given.
  let typeAt level = K.contextTypes (scopeContext final) !! (depth final - 1 - level)
      agree current (level, Held {}) =
        E.force current >>= \case
          N.VPi _ domain codomain -> E.unify (scopeContext final) (typeAt level) domain >> E.instantiate codomain (N.VNeutral (N.NLocal level))
          _ -> E.failure "invalid class constructor"
      agree current _ = pure current
  foldM_ agree rest (zip [depth scope ..] bindings)
  let fieldNumbers = scanl (\number -> \case Held {} -> number + 1; Merged {} -> number) 0 bindings
      reading bound position = case bindings !! position of
        Held (Just index) _ _ -> accessorApplied (parentAccessor family index) levels plicities bound
        Held Nothing _ _ -> Field (fieldNumbers !! position) (Local bound)
        Merged index _ _ _ -> accessorApplied (parentAccessor family index) levels plicities bound
      -- a term under the parameters and the first `position` bindings.
      readBack position =
        runIdentity . traverseScoped \bound term descend -> case term of
          Local local
            | local < bound -> pure term
            | local - bound < position -> pure (reading bound (position - 1 - (local - bound)))
            | otherwise -> pure (Local (local - position + 1))
          _ -> descend
  sequence
    [ do
        body <- E.zonk value
        annotation <- E.zonk ty
        pure (index, pieces, readBack position body, readBack position annotation)
    | (position, Merged index ty value pieces) <- zip [0 ..] bindings
    ]
  where
    count = length parameters

-- a merged parent's rebuilt dictionary, read back as its accessor's call, so
-- that later types keep the short form.
foldMerged :: [(Term, Term)] -> Term -> Term
foldMerged merged term = foldl one term merged
  where
    one current (body, call) = runIdentity (traverseScoped (\bound inner descend -> if headed inner && sameUpToLevels inner (shiftTerm bound body) then pure (shiftTerm bound call) else descend) current)
      where
        headed inner = constant inner == constant body
    constant inner = case fst (termSpine inner) of
      Global symbol _ -> Just symbol
      _ -> Nothing

parentAccessor :: SymbolId -> Int -> SymbolId
parentAccessor (SymbolId owner name) index = SymbolId owner (name ++ "_parent_" ++ show index)

-- an accessor taketh each written parameter of its class implicitly.
accessorPlicity :: Plicity -> Plicity
accessorPlicity plicity = if plicity == Explicit then Implicit else Searched

-- an accessor applied to the class's parameters and its dictionary, which
-- stand just outside `bound` binders.
accessorApplied :: SymbolId -> [Level] -> [Plicity] -> Int -> Term
accessorApplied symbol levels plicities bound =
  Apply
    Implicit
    (foldl (\function (plicity, position) -> Apply (accessorPlicity plicity) function (Local (bound + length plicities - position))) (Global symbol levels) (zip plicities [0 ..]))
    (Local bound)

projected :: [Int] -> Term -> Term
projected path value = foldl (flip Field) value path

dictionaryConstructor :: K.Environment -> SymbolId -> Elaboration SymbolId
dictionaryConstructor environment family = case Map.lookup family (globals environment) of
  Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveConstructorInfo = [(constructor, _)]}} -> pure constructor
  _ -> E.failure "a class requireth one checked constructor"

classApplication :: Names -> N.Value -> Elaboration (Maybe (SymbolId, [Level], [(Plicity, N.Value)], ClassInfo))
classApplication names value =
  E.force value >>= \case
    N.VConstant family levels arguments | Just info <- Map.lookup family (nameClasses names) -> pure (Just (family, levels, arguments, info))
    _ -> pure Nothing
