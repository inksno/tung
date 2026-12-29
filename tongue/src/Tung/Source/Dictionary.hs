-- | the shape of a class's or a bundle's values, and reading and building them:
-- the constructor, the accessors of the parents, and the type of a parent while
-- the value is still being built. how overlapping parents are merged, `Tung.Source.Parent` telleth.
module Tung.Source.Dictionary
  ( accessorApplied,
    accessorPlicity,
    classApplication,
    valueConstructor,
    Shape (..),
    Parent (..),
    Member (..),
    familyShape,
    memberNoun,
    membersOf,
    reachedNames,
    fieldAccessor,
    parentAccessor,
    parentType,
    projected,
  )
where

import Data.Foldable (fold)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (SymbolId (..), recordFields, recordParents)
import Tung.Source.Environment
import Tung.Source.Unify qualified as E

type Elaboration = E.Elaboration

-- a class and a bundle are one kind of type: one constructor that taketh the
-- parents and then the members. a class's parents may be merged, and search
-- findeth its values.
data Shape = Shape
  { shapeIsClass :: Bool,
    shapeParents :: [Parent],
    -- its own members, without its parents'.
    shapeMembers :: [String],
    shapeAccessor :: String -> SymbolId
  }

-- a parent is named by its class, or by its bundle. pieces are as in
-- 'ClassInfo'.
data Parent = Parent
  { parentName :: String,
    parentFamily :: SymbolId,
    parentReader :: SymbolId,
    parentPieces :: Maybe [[Int]]
  }

familyShape :: Globals -> Names -> SymbolId -> Maybe Shape
familyShape definitions names family
  | Just ClassInfo {..} <- Map.lookup family (nameClasses names) =
      Just (Shape True (zipWith3 (\index parent -> Parent (symbolName parent) parent (parentAccessor family index)) [1 ..] classParents classPieces) classMembers (\name -> family {symbolName = name}))
  | Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveConstructorInfo = [(constructor, _)]}} <- Map.lookup family definitions,
    Just fields <- recordFields constructor =
      let named = recordParents constructor
          parents =
            [ Parent name parent reader Nothing
            | name <- named,
              let reader = fieldAccessor family name,
              Just Definition {definitionType} <- [Map.lookup reader definitions],
              (Global parent _, _) <- [termSpine (snd (termTelescope definitionType))]
            ]
       in Just (Shape False parents (drop (length named) fields) (fieldAccessor family))
  | otherwise = Nothing

memberNoun :: Shape -> String
memberNoun shape = if shapeIsClass shape then "member" else "field"

-- a name that `value.name` reacheth, with the accessors to apply in turn, and
-- whether it holdeth a parent whole.
data Member = Member {memberName :: String, memberPath :: [SymbolId], memberHoldsParent :: Bool}

-- each parent, followed by what it reacheth itself, and then the family's own
-- members, which hide a parent's namesakes. classes that share an ancestor
-- reach its members by several ways, and each is listed.
membersOf :: Globals -> Names -> SymbolId -> Maybe [Member]
membersOf definitions names family = do
  Shape {..} <- familyShape definitions names family
  let through Parent {..} = Member parentName [parentReader] True : [found {memberPath = parentReader : memberPath found} | found <- fold (membersOf definitions names parentFamily)]
  pure ([found | parent <- shapeParents, found <- through parent, memberName found `notElem` shapeMembers] ++ [Member name [shapeAccessor name] False | name <- shapeMembers])

-- every name that rows for the family may give.
reachedNames :: Globals -> Names -> SymbolId -> Set.Set String
reachedNames definitions names = go Set.empty . pure
  where
    go _ [] = Set.empty
    go seen (family : rest)
      | Set.member family seen = go seen rest
      | Just Shape {..} <- familyShape definitions names family =
          Set.union (Set.fromList (shapeMembers ++ map parentName shapeParents)) (go (Set.insert family seen) (map parentFamily shapeParents ++ rest))
      | otherwise = go seen rest

-- the hidden accessor of a bundle's field.
fieldAccessor :: SymbolId -> String -> SymbolId
fieldAccessor family field = family {symbolName = symbolName family ++ "." ++ field}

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

valueConstructor :: K.Environment -> SymbolId -> Elaboration SymbolId
valueConstructor environment family = case Map.lookup family (globals environment) of
  Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveConstructorInfo = [(constructor, _)]}} -> pure constructor
  _ -> E.failure "a class or a bundle requireth one checked constructor"

classApplication :: Names -> N.Value -> Elaboration (Maybe (SymbolId, [Level], [(Plicity, N.Value)], ClassInfo))
classApplication names value =
  E.force value >>= \case
    N.VConstant family levels arguments | Just info <- Map.lookup family (nameClasses names) -> pure (Just (family, levels, arguments, info))
    _ -> pure Nothing
