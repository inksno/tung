-- | what a checked root bringeth or declareth and nothing in it useth, for the
-- editor to fade.
--
-- a bring serveth a root by a written name it showeth, by a bizen it
-- registereth, or by a definition the checked terms reach. names are re-shown
-- and registries are merged along brings, so several brings may supply one
-- use. each use is therefore the set of brings that supply it, and a bring is
-- unused when it standeth outside a small cover of these sets: all the unused
-- brings may be removed together. a bring that only passeth bizens on to the
-- module's own importers is unused, unless the module re-showeth names: such
-- a module gathereth others, so every bizen it passeth on is a use.
--
-- a declaration is unused when it is a private let, type, bundle, or class,
-- and no name written outside it resolveth to it, its constructors, or its
-- members. `main`, bizens, axioms, and foreign bindings always count as used.
module Tung.Source.Unused
  ( Unused (..),
    unusedIn,
  )
where

import Data.Either (fromRight)
import Data.List (maximumBy, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe, maybeToList)
import Data.Ord (Down (..), comparing)
import Data.Set qualified as Set
import Tung.Core.Check qualified as K
import Tung.Core.Syntax (definitionReferences, termReferences)
import Tung.Identity (ModuleId, SymbolId (..))
import Tung.Identity qualified as Identity
import Tung.Source.Environment
import Tung.Source.Parse (SourceSnapshot (..))
import Tung.Source.Syntax
import Tung.Token

data Unused
  = -- a whole `bring`, with its path.
    UnusedBring SourceSpan String
  | -- a declared name.
    UnusedName SourceSpan String
  deriving stock (Eq, Show)

-- a bring's place among the root's brings, its span, namespace, and module.
data Bring = Bring
  { bringIndex :: Int,
    bringSpan :: SourceSpan,
    bringPath :: String,
    bringSpace :: String,
    bringProgram :: SourceProgram
  }

-- the checked modules by path, the root's module and source, its checked
-- program, and its yielded expression.
unusedIn :: Map.Map String SourceProgram -> ModuleId -> SourceSnapshot -> SourceProgram -> Maybe K.Inferred -> [Unused]
unusedIn compiled owner SourceSnapshot {snapshotText, snapshotProgram} SourceProgram {programEnvironment, programNames, programReferences, globalNames} yielded =
  sortOn unusedSpan (unusedBrings ++ unusedNames)
  where
    (declarations, yieldedSource) = fromRight ([], Nothing) snapshotProgram
    tokens = fromRight [] (lexTokensDetailed snapshotText)
    unusedSpan = \case
      UnusedBring span _ -> span
      UnusedName span _ -> span

    -- a bring's span from its keyword to its path or alias, by the start of the path.
    bringSpans = Map.fromList (walk tokens)
      where
        walk = \case
          keyword@TImport : rest@(path : _)
            | Just first <- tokenSpan keyword,
              Just inner <- tokenSpan path,
              Just final <- tokenSpan (last (takeWhile segment rest ++ [path | not (segment path)])) ->
                (spanStart inner, SourceSpan (spanStart first) (spanEnd final)) : (spanStart first, SourceSpan (spanStart first) (spanEnd final)) : walk rest
          _ : rest -> walk rest
          [] -> []
        segment = \case
          TIdent _ -> True
          TDot -> True
          _ -> False
    brings =
      [ Bring index span path (Identity.importAlias path alias) imported
      | (index, (Just written, ImportDeclaration path alias)) <- zip [0 ..] declarations,
        Just span <- [Map.lookup (spanStart written) bringSpans],
        Just imported <- [Map.lookup path compiled]
      ]

    unusedBrings = [UnusedBring bringSpan bringPath | Bring {..} <- brings, Set.notMember bringIndex needed]
    needed = cover (Set.delete Set.empty (Set.fromList (map namedBy written ++ map registeredBy bizens ++ map reachedBy reached)))
    suppliers supplied = Set.fromList [bringIndex bring | bring <- brings, supplied bring]

    -- each written name with what it resolved to. a re-shown name is written
    -- in its declaration rather than resolved by elaboration.
    texts = Map.fromList [(span, name) | token@(TIdent name) <- tokens, Just span <- [tokenSpan token]]
    written =
      [(name, symbol) | (span, symbol, _) <- programNames, Just name <- [Map.lookup span texts]]
        ++ [(name, symbol) | name <- reshown, Just symbol <- [lookupName name globalNames >>= bindingSymbol]]
    reshown = concat [names | (_, ReExportDeclaration names) <- declarations]
    namedBy (name, symbol) = suppliers \Bring {bringSpace, bringProgram} ->
      or
        [ (bindingSymbol =<< lookupName shown (sourceExports bringProgram)) == Just symbol
        | shown <- name : [rest | (space, '~' : rest) <- [break (== '~') name], space == bringSpace]
        ]

    -- what the root's checked terms refer to, among the imported globals.
    references =
      Set.filter ((/= owner) . symbolModule) . Set.unions $
        [Set.fromList (termReferences (K.inferredTerm result) ++ termReferences (K.inferredType result)) | result <- maybeToList yielded]
          ++ [Set.fromList (definitionReferences definition) | (symbol, definition) <- Map.toList (globals programEnvironment), symbolModule symbol == owner]
          ++ [used | (symbol, used) <- Map.toList programReferences, symbolModule symbol == owner]
    registered names = Set.fromList [bizen | ClassInfo {..} <- Map.elems (nameClasses names), bizen <- classInstances ++ classInherited, not (null reshown) || Set.member bizen references]
    registries = Map.fromList [(bringIndex, registered (sourceExports bringProgram)) | Bring {..} <- brings]
    bizens = Set.toList (Set.unions (Map.elems registries))
    registeredBy bizen = suppliers \Bring {bringIndex} -> maybe False (Set.member bizen) (Map.lookup bringIndex registries)
    reached = Set.toList references
    reachedBy symbol = suppliers \Bring {bringProgram} -> Map.member symbol (globals (sourceEnvironment bringProgram))

    unusedNames =
      [ UnusedName span name
      | (span, name, symbols) <- candidates,
        not (any (\(place, symbol) -> Set.member symbol symbols && holder (spanStart place) /= Just span) uses)
      ]
    candidates =
      [ (span, name, Set.fromList (map (SymbolId owner) (name : names)))
      | (Just span, declaration) <- declarations,
        private declaration,
        (name, _) : rest <- [declaredNames declaration],
        let names = map fst rest,
        name /= "main",
        not (any (`elem` reshown) (name : names))
      ]
    private = \case
      Declaration {} -> True
      InductiveDeclaration {} -> True
      ClassDeclaration {} -> True
      _ -> False
    uses = [(span, owning symbol) | (span, symbol, _) <- programNames, symbolModule symbol == owner]
    -- a field is a use of its bundle.
    owning symbol
      | Set.member symbol declared = symbol
      | (family, '.' : _) <- break (== '.') (symbolName symbol) = symbol {symbolName = family}
      | otherwise = symbol
    declared = Set.unions [symbols | (_, _, symbols) <- candidates]
    -- the declaration a written name standeth in: the last to begin before
    -- it. the yield standeth in none.
    holder place = case Map.lookupLE place starts of
      Just (_, found) -> found
      Nothing -> Nothing
    starts = Map.fromList ([(spanStart span, Just span) | (Just span, _) <- declarations] ++ [(spanStart span, Nothing) | Just span <- [yieldedSource >>= expressionSpan]])

-- a small set that meeteth every given set: the sole suppliers, then
-- repeatedly the bring that supplieth most of what is left, the earliest
-- among equals.
cover :: Set.Set (Set.Set Int) -> Set.Set Int
cover sets = go sole (remaining sole (Set.toList sets))
  where
    sole = Set.fromList (mapMaybe single (Set.toList sets))
    single set = case Set.toList set of
      [only] -> Just only
      _ -> Nothing
    remaining chosen = filter (Set.disjoint chosen)
    go chosen [] = chosen
    go chosen left =
      let counts = Map.fromListWith (+) [(index, 1 :: Int) | set <- left, index <- Set.toList set]
          (best, _) = maximumBy (comparing \(index, count) -> (count, Down index)) (Map.toList counts)
          next = Set.insert best chosen
       in go next (remaining next left)
