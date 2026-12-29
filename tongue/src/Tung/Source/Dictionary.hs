-- | reading and building a class's dictionary: its constructor, the accessors of
-- its parents, and the type of a parent while the dictionary is still being
-- built. how overlapping parents are merged, `Tung.Source.Parent` telleth.
module Tung.Source.Dictionary
  ( accessorApplied,
    accessorPlicity,
    classApplication,
    dictionaryConstructor,
    parentAccessor,
    parentType,
    projected,
  )
where

import Data.Map.Strict qualified as Map
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (SymbolId (..))
import Tung.Source.Environment
import Tung.Source.Unify qualified as E

type Elaboration = E.Elaboration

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

-- a parent hath no accessor to write: `value.parent` readeth it, by its class's
-- name. the number telleth parents of one class apart.
parentAccessor :: SymbolId -> Int -> SymbolId
parentAccessor (SymbolId owner name) index = SymbolId owner (name ++ ".parent_" ++ show index)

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
