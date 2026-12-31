{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}

-- | nominal module and symbol identities, shared by source lookup and the core.
-- `internSymbols` reuseth definition keys through a pure table of identities.
module Tung.Identity
  ( ModuleId (..),
    SymbolId (SymbolId, symbolModule, symbolName),
    internSymbols,
    numbered,
    numberOf,
    shared,
    inductionSymbol,
    inducedFamily,
    modelSymbol,
    modelledHost,
    classConstructorName,
    recordConstructorName,
    shownFields,
    recordFields,
    recordParents,
    parentMark,
    unmarkedField,
    importAlias,
    importNamespace,
    lastQualifiedSegment,
  )
where

import Control.DeepSeq (NFData (..))
import Data.Bits (xor)
import Data.Char (ord)
import Data.List (stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import GHC.Generics (Generic)
import System.FilePath (stripExtension, takeFileName)

-- primitive definitions belong to no source file.
data ModuleId = RootModule | SourceModule FilePath | PrimitiveModule
  deriving stock (Eq, Ord, Show, Generic)

-- an identity carrieth a hash of its name and module, computed once when it
-- is built. global lookups compare identities constantly; equal hashes are
-- rare, so most comparisons never walk the name or the long module path. the
-- module belongeth to the hash, since each module hath a `#instance_0`.
data SymbolId = SymbolIdHashed !Int ModuleId String

pattern SymbolId :: ModuleId -> String -> SymbolId
pattern SymbolId {symbolModule, symbolName} <- SymbolIdHashed _ symbolModule symbolName
  where
    SymbolId owner name = SymbolIdHashed (identityHash owner name) owner name

{-# COMPLETE SymbolId #-}

-- fnv-1a over the characters of the name, then of the module.
identityHash :: ModuleId -> String -> Int
identityHash owner name = case owner of
  RootModule -> hashed
  SourceModule path -> foldl' step hashed path
  PrimitiveModule -> step hashed '\0'
  where
    hashed = foldl' step 2166136261 name
    step hash character = (hash `xor` ord character) * 16777619

-- its name and module are read from sources, and hold nothing back.
instance NFData SymbolId where
  rnf symbol = symbol `seq` ()

instance Show SymbolId where
  showsPrec depth (SymbolId owner name) =
    showParen (depth >= 11) $
      showString "SymbolId {symbolModule = " . shows owner . showString ", symbolName = " . shows name . showString "}"

instance Eq SymbolId where
  left@(SymbolIdHashed leftHash leftModule leftName) == right@(SymbolIdHashed rightHash rightModule rightName) =
    shared left right || leftHash == rightHash && same leftName rightName && same leftModule rightModule

-- the order is by hash, then name, then module: any total order serveth maps.
-- a found lookup endeth in equal identities, whose names and modules are
-- usually the very values a module's checking shared, so a pointer test
-- skippeth walking the long module path.
instance Ord SymbolId where
  compare left@(SymbolIdHashed leftHash leftModule leftName) right@(SymbolIdHashed rightHash rightModule rightName)
    | shared left right = EQ
    | otherwise = compare leftHash rightHash <> ordered leftName rightName <> ordered leftModule rightModule
    where
      ordered left right = if shared left right then EQ else compare left right

same :: (Eq a) => a -> a -> Bool
same left right = shared left right || left == right

-- the same heap object. a false answer proveth nothing, since evaluation and
-- collection may copy a value.
shared :: a -> a -> Bool
shared left right = isTrue# (reallyUnsafePtrEquality# left right)

-- reuse an environment's keys, without a process-wide pool. values hold only
-- identities, so a delayed traversal cannot retain the original definitions.
-- absent identities retain their nominal meaning; interning never changeth
-- equality or ordering, so maps may retain their existing key order.
internSymbols :: Map.Map SymbolId a -> SymbolId -> SymbolId
internSymbols symbols = \symbol -> Map.findWithDefault symbol symbol canonical
  where
    canonical = Map.mapWithKey const symbols

-- a number standing for an identity in an interface, whose table spelleth each
-- identity once. no source nameth it, and numbers keep their order.
numbered :: Int -> SymbolId
numbered number = SymbolIdHashed number RootModule ""

numberOf :: SymbolId -> Maybe Int
numberOf = \case
  SymbolIdHashed number RootModule "" -> Just number
  _ -> Nothing

-- the eliminator of a type, written `recur name`. its spelling
-- containeth a space, so no source name can collide with it or name it.
inductionSymbol :: SymbolId -> SymbolId
inductionSymbol family = family {symbolName = inductionPrefix ++ symbolName family}

inducedFamily :: SymbolId -> Maybe SymbolId
inducedFamily = stripSymbolPrefix inductionPrefix

-- the structural model of a host binding. it is the same function, so goals
-- print it under the binding's name; the space keepeth it out of source.
modelSymbol :: SymbolId -> SymbolId
modelSymbol host = host {symbolName = modelPrefix ++ symbolName host}

modelledHost :: SymbolId -> Maybe SymbolId
modelledHost = stripSymbolPrefix modelPrefix

stripSymbolPrefix :: String -> SymbolId -> Maybe SymbolId
stripSymbolPrefix prefix symbol = case stripPrefix prefix (symbolName symbol) of
  Just name@(_ : _) -> Just symbol {symbolName = name}
  _ -> Nothing

-- a bundle's constructor hath no source name: `comatch` buildeth its values.
-- its spelling keepeth the fields in order, as `wight.comatch.name.eld`, so a
-- value printeth without the environment; the dot keepeth it out of source. a
-- field that holdeth a parent is marked, as in `limit.comatch.:cone.factor`.
recordConstructorName :: String -> [String] -> String
recordConstructorName record fields = record ++ concatMap ('.' :) ("comatch" : fields)

-- the fields a bundle's constructor taketh, or nothing for another symbol.
recordFields :: SymbolId -> Maybe [String]
recordFields = fmap (map unmarkedField) . markedFields

-- a class's constructor is hidden as a bundle's is, and keepeth its members.
classConstructorName :: String -> [String] -> String
classConstructorName name members = name ++ concatMap ('.' :) ("class" : members)

-- the rows that a bundle's value or a class's printeth as.
shownFields :: SymbolId -> Maybe [String]
shownFields symbol = case nameSegments symbol of
  _ : "class" : members -> Just members
  _ -> recordFields symbol

-- the fields that hold a bundle's parents.
recordParents :: SymbolId -> [String]
recordParents symbol = [field | Just fields <- [markedFields symbol], mark : field <- fields, mark == parentMark]

-- no name of source beginneth with a colon.
parentMark :: Char
parentMark = ':'

unmarkedField :: String -> String
unmarkedField = \case
  mark : field | mark == parentMark -> field
  field -> field

markedFields :: SymbolId -> Maybe [String]
markedFields symbol = case nameSegments symbol of
  _ : "comatch" : fields -> Just fields
  _ -> Nothing

nameSegments :: SymbolId -> [String]
nameSegments = segments . symbolName
  where
    segments name = case break (== '.') name of
      (segment, _ : rest) -> segment : segments rest
      (segment, []) -> [segment]

modelPrefix :: String
modelPrefix = "model "

inductionPrefix :: String
inductionPrefix = "recur "

importNamespace :: String -> String
importNamespace path = fromMaybe path (stripExtension ".tung" path)

importAlias :: String -> Maybe String -> String
importAlias path = fromMaybe (takeWhile (/= '.') (takeFileName path))

lastQualifiedSegment :: String -> String
lastQualifiedSegment name = case break (== '~') (reverse name) of
  (member, '~' : namespace) | not (null namespace), not (null member) -> reverse member
  _ -> name
