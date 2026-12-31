{-# OPTIONS_GHC -Wno-orphans #-}

-- | checked module interfaces on disk, in `.tung/cache` beside the nearest
-- `tung.yaml`, or beside the file without one.
--
-- a module's key hasheth its source text, path, imports' keys, and the running
-- compiler's path and modification time, so an edited module, every module
-- reaching it, and a rebuilt compiler all miss. a module whose imports are
-- missing or unparsed hath no key.
--
-- a module hath one file for each compiler, named by the compiler's path and
-- the module's, and the file holdeth its key. a newly checked module
-- overwriteth its last interface, so neither an edit nor a new build maketh
-- the cache grow; a text that returneth is checked again.
--
-- an interface holdeth only the module's own definitions, exports, resolved
-- checking references, and written level names, which display alone useth.
-- loading interneth identities across decoded interfaces and primitives, then
-- rebuildeth each environment from its imports' interfaces, sharing them. a
-- file spelleth each identity's module and name once, in a table, and nameth it
-- by its place there: sharing is an optimisation, never the meaning of
-- equality.
--
-- terms, levels, and plicities have written binary encodings with one tag byte
-- per constructor; other types derive theirs generically. generic decoding
-- walketh a tree of constructors for every node, which took most of a cached
-- load. a change to an encoding bumpeth `interfaceVersion`.
--
-- an unreadable interface is ignored, and a failed write leaveth the cache
-- unchanged. an interface without checking references is rejected; reference
-- keys must belong to the module and every referenced symbol must exist in the
-- rebuilt environment. loading trusteth checked output and doth not rerun the
-- kernel; `tung --recheck` doth, through `Tung.Core.Replay`.
--
-- beside the interfaces, `recordUniverses` keepeth each imported module's
-- shown names with their universe parameter counts and inferred constraints,
-- one record per module path. a command-line check compareth every reached
-- import with its record and printeth a `note:` on standard error for each
-- shown name present in both whose parameters or constraints changed, since
-- importers were checked against them and no source spelleth them. it then
-- recordeth the new ones, so the note appeareth once. the editor neither
-- compareth nor recordeth, and the byspel runner ignoreth `note:` lines.
module Tung.Source.Cache
  ( Build (..),
    Key,
    cacheKeys,
    compilerBuild,
    loadInterfaces,
    recordUniverses,
    saveInterfaces,
  )
where

import Control.Exception (SomeException, evaluate, onException, try)
import Control.Monad (guard, join, unless, void)
import Data.Binary (Binary (..), decodeFileOrFail, encode, getWord8, putWord8)
import Data.Binary.Get (ByteOffset, Get)
import Data.Bits (xor)
import Data.ByteString.Lazy qualified as LazyByteString
import Data.Char (ord)
import Data.Either (fromRight)
import Data.IntMap.Strict qualified as IntMap
import Data.List (intercalate, sort)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Word (Word32, Word64, Word8)
import Numeric (showHex)
import System.Directory (createDirectoryIfMissing, doesFileExist, getModificationTime, removeFile, renameFile)
import System.Environment (getExecutablePath)
import System.FilePath (takeDirectory, (<.>), (</>))
import System.IO (hClose, openBinaryTempFile)
import Tung.Core.Check (Environment (..), Inferred (..))
import Tung.Core.Host qualified as H
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..), internSymbols, numberOf, numbered)
import Tung.Primitive (hostConstructorIds)
import Tung.Source.Environment
import Tung.Source.Parse (SourceSnapshot (..))
import Tung.Source.Syntax (Declaration (..))
import Tung.Token (SourceSpan (..))

instance Binary ModuleId

instance Binary SourceSpan

instance Binary HostLiteral

instance Binary Constraint

instance (Binary face, Binary a) => Binary (GlueCase face a)

instance Binary InductiveInfo

instance Binary DefinitionBody

instance Binary Definition

instance Binary Environment

instance Binary Inferred

instance Binary NameBinding

instance Binary Names

instance Binary ClassInfo

instance Binary ClassUse

instance Binary Hole

instance Binary SourceProgram

-- terms and levels fill most of an interface. generic decoding walketh a
-- tree of constructors for every node, so their tags are written directly.
instance Binary Level where
  put = \case
    LZero -> putWord8 0
    LParam index -> putWord8 1 >> put index
    LMeta index -> putWord8 2 >> put index
    LSucc level -> putWord8 3 >> put level
    LMax left right -> putWord8 4 >> put left >> put right
  get =
    getWord8 >>= \case
      0 -> pure LZero
      1 -> LParam <$> get
      2 -> LMeta <$> get
      3 -> LSucc <$> get
      4 -> LMax <$> get <*> get
      _ -> fail "invalid level"

instance Binary Plicity where
  put = \case
    Explicit -> putWord8 0
    Searched -> putWord8 2
    Implicit -> putWord8 1
  get =
    getWord8 >>= \case
      0 -> pure Explicit
      1 -> pure Implicit
      2 -> pure Searched
      _ -> fail "invalid plicity"

instance Binary Term where
  put = \case
    Local index -> putWord8 0 >> put index
    Global symbol levels -> putWord8 1 >> put symbol >> put levels
    Sort level -> putWord8 2 >> put level
    Pi plicity domain codomain -> putWord8 3 >> put plicity >> put domain >> put codomain
    Lambda plicity domain body -> putWord8 4 >> put plicity >> put domain >> put body
    Apply plicity function argument -> putWord8 5 >> put plicity >> put function >> put argument
    Let annotation value body -> putWord8 6 >> put annotation >> put value >> put body
    Meta identity arguments -> putWord8 7 >> put identity >> put arguments
    Literal symbol value -> putWord8 8 >> put symbol >> put value
    Field index value -> putWord8 9 >> put index >> put value
    Interval -> putWord8 10
    IntervalZero -> putWord8 11
    IntervalOne -> putWord8 12
    Path family left right -> putWord8 13 >> put family >> put left >> put right
    PathLambda body -> putWord8 14 >> put body
    PathApply path at left right -> putWord8 15 >> put path >> put at >> put left >> put right
    Coerce family from to value -> putWord8 16 >> put family >> put from >> put to >> put value
    Compose ty from to cases base -> putWord8 17 >> put ty >> put from >> put to >> put cases >> put base
    Glue base cases -> putWord8 18 >> put base >> put cases
    GlueIn base cases value -> putWord8 19 >> put base >> put cases >> put value
    Unglue base cases value -> putWord8 20 >> put base >> put cases >> put value
    Carry family from to value -> putWord8 21 >> put family >> put from >> put to >> put value
  get =
    getWord8 >>= \case
      0 -> Local <$> get
      1 -> Global <$> get <*> get
      2 -> Sort <$> get
      3 -> Pi <$> get <*> get <*> get
      4 -> Lambda <$> get <*> get <*> get
      5 -> Apply <$> get <*> get <*> get
      6 -> Let <$> get <*> get <*> get
      7 -> Meta <$> get <*> get
      8 -> Literal <$> get <*> get
      9 -> Field <$> get <*> get
      10 -> pure Interval
      11 -> pure IntervalZero
      12 -> pure IntervalOne
      13 -> Path <$> get <*> get <*> get
      14 -> PathLambda <$> get
      15 -> PathApply <$> get <*> get <*> get <*> get
      16 -> Coerce <$> get <*> get <*> get <*> get
      17 -> Compose <$> get <*> get <*> get <*> get <*> get
      18 -> Glue <$> get <*> get
      19 -> GlueIn <$> get <*> get <*> get
      20 -> Unglue <$> get <*> get <*> get
      21 -> Carry <$> get <*> get <*> get <*> get
      _ -> fail "invalid term"

-- an identity in the table is written by its number there, and any other in
-- full: its hash is rebuilt from the name when it is read.
instance Binary SymbolId where
  put symbol@(SymbolId owner name) = case numberOf symbol of
    Just number -> putWord8 0 >> put (fromIntegral number :: Word32)
    Nothing -> putWord8 1 >> put owner >> put name
  get =
    getWord8 >>= \case
      0 -> numbered . fromIntegral <$> (get :: Get Word32)
      1 -> SymbolId <$> get <*> get
      _ -> fail "invalid identity"

-- fnv-1a over the characters; Word64 overflow keepeth the hash modulo 2^64.
fingerprint :: String -> String
fingerprint text = showHex (foldl' (\hash character -> (hash `xor` fromIntegral (ord character)) * 1099511628211) (14695981039346656037 :: Word64) text) ""

-- a compiler, and which build of it.
data Build = Build {buildCompiler :: String, buildVersion :: String}

-- where a module's interface lieth, and what it was checked from.
data Key = Key {keySlot :: String, keyContent :: String}
  deriving stock (Eq, Ord)

-- each module's key, from its text and its imports' keys. a module whose
-- imports are missing or cyclic hath no key and is never cached.
cacheKeys :: Build -> Map.Map String SourceSnapshot -> Map.Map String Key
cacheKeys Build {buildCompiler, buildVersion} modules = Map.mapMaybe id candidates
  where
    -- the map is lazy in its values, so a key may consult its imports' keys.
    candidates = Lazy.mapWithKey key modules
    key path snapshot = do
      imports <- importsOf snapshot
      importKeys <- traverse (\imported -> if imported == path then Nothing else join (Map.lookup imported candidates)) imports
      let slot = hashed [buildCompiler, path]
      pure (Key slot (hashed ([show interfaceVersion, buildVersion, slot, snapshotText snapshot] ++ sort (map keyContent importKeys))))
    hashed = fingerprint . intercalate "\0"

importsOf :: SourceSnapshot -> Maybe [String]
importsOf snapshot = case snapshotProgram snapshot of
  Right (declarations, _) -> Just [importPath | (_, ImportDeclaration {importPath}) <- declarations]
  Left _ -> Nothing

interfacePath :: FilePath -> Key -> FilePath
interfacePath directory Key {keySlot} = directory </> keySlot <.> "interface"

-- the start of an interface file: the key's content.
newtype Header = Header String
  deriving stock (Eq)

instance Binary Header where
  put (Header content) = put interfaceVersion >> put content
  get = do
    version <- get
    if version == interfaceVersion then Header <$> get else fail "unsupported interface format"

-- whether a file holdeth the interface of this key, read from its start alone.
holdeth :: FilePath -> Key -> IO Bool
holdeth file Key {keyContent} = do
  present <- doesFileExist file
  if present then either (const False) (== Header keyContent) <$> decodeFileOrFail file else pure False

-- a file is written whole or not at all, whatever other processes write. a
-- failure leaveth what was there.
replaceFile :: (Binary a) => FilePath -> a -> IO ()
replaceFile file content = void (try write :: IO (Either SomeException ()))
  where
    write = do
      (temporary, handle) <- openBinaryTempFile (takeDirectory file) "partial"
      (LazyByteString.hPut handle (encode content) >> hClose handle >> renameFile temporary file)
        `onException` (hClose handle >> removeFile temporary)

-- an interface holdeth the module's own definitions, exports, and resolved
-- source references. imports supply the transitive environment and references.
-- each own definition's written level names travel for display.
data Interface = Interface (Map.Map SymbolId Definition) Names (Map.Map SymbolId (Set.Set SymbolId)) (Map.Map SymbolId [String])

-- a file spelleth its identities once, in order, and nameth them by number
-- everywhere else: reading names took most of a cached load.
data Written = Written Header [SymbolId] Interface

written :: Key -> Interface -> Written
written Key {keyContent} interface@(Interface own exports references _) = Written (Header keyContent) (Set.toAscList symbols) (mapInterface number interface)
  where
    symbols = Set.unions (Map.keysSet own : Set.fromList (concatMap definitionReferences (Map.elems own)) : Map.keysSet (nameClasses exports) : Map.elems references)
    numbers = Map.fromDistinctAscList (zip (Set.toAscList symbols) (map numbered [0 ..]))
    number symbol = Map.findWithDefault symbol symbol numbers

-- what each number in a file with these identities standeth for.
spelling :: [SymbolId] -> SymbolId -> SymbolId
spelling symbols = \symbol -> maybe symbol (\number -> IntMap.findWithDefault symbol number table) (numberOf symbol)
  where
    table = IntMap.fromDistinctAscList (zip [0 ..] symbols)

-- a renaming that keepeth the identities' order.
mapInterface :: (SymbolId -> SymbolId) -> Interface -> Interface
mapInterface rename (Interface own exports references levelNames) =
  Interface
    (Map.mapKeysMonotonic rename (Map.map (mapDefinitionSymbols rename) own))
    (internNames rename exports)
    (Map.mapKeysMonotonic rename (Map.map (Set.mapMonotonic rename) references))
    (Map.mapKeysMonotonic rename levelNames)

-- source references must survive type computation. keys and decoding both
-- reject an interface without that provenance.
interfaceVersion :: Word8
interfaceVersion = 17

instance Binary Written where
  put (Written header symbols (Interface own exports references levelNames)) = put header >> put symbols >> put own >> put exports >> put references >> put levelNames
  get = Written <$> get <*> get <*> (Interface <$> get <*> get <*> get <*> get)

-- every module whose interface, and whose imports' interfaces, are on disk.
-- an unreadable file is ignored.
loadInterfaces :: FilePath -> Map.Map String SourceSnapshot -> Map.Map String Key -> IO (Map.Map String SourceProgram)
loadInterfaces directory modules keys = do
  read' <- Map.fromList . concat <$> traverse load (Map.toList keys)
  -- binary decoding doth not preserve pointers. seed one pool from all keys
  -- before walking bodies, so self references and imported identities share
  -- the same keys without traversing rebuilt transitive environments.
  let intern = internSymbols (Map.unions (Map.fromList [(name, ()) | name <- hostConstructorIds] : (() <$ H.primitiveDefinitions) : [() <$ Map.mapKeysMonotonic (spelling symbols) own | Written _ symbols (Interface own _ _ _) <- Map.elems read']))
      interfaces = Map.map (\(Written _ symbols interface) -> mapInterface (spelling (map intern symbols)) interface) read'
      -- a lazy map, so each environment shareth its imports' environments.
      programs = Lazy.mapWithKey (rebuild programs) interfaces
  pure (Map.mapMaybe id programs)
  where
    load (path, key) = fromRight [] <$> (try (readInterface path key) :: IO (Either SomeException [(String, Written)]))
    readInterface path key = do
      let file = interfacePath directory key
      current <- holdeth file key
      if not current
        then pure []
        else
          decodeFileOrFail file >>= \case
            -- another process may have replaced the file meanwhile.
            Right interface@(Written header _ _) | header == Header (keyContent key) -> [(path, interface)] <$ evaluate interface
            _ -> pure []
    rebuild programs path (Interface own exports references levelNames) = do
      imports <- Map.lookup path modules >>= importsOf
      imported <- traverse (\path -> join (Map.lookup path programs)) imports
      let environments = map (globals . programEnvironment) imported
          definitions = Map.unions (own : H.primitiveDefinitions : environments)
          allReferences = Map.unionsWith Set.union (references : map programReferences imported)
          allLevelNames = Map.unions (levelNames : map programLevelNames imported)
      guard (Map.keysSet references `Set.isSubsetOf` Map.keysSet own)
      guard (Set.unions (Map.elems references) `Set.isSubsetOf` Map.keysSet definitions)
      pure (SourceProgram (Environment definitions) [] exports Set.empty exports [] allReferences [] Map.empty allLevelNames)

-- each newly checked interface is written beside the others; a failure to
-- write leaveth the cache as it was.
saveInterfaces :: FilePath -> Map.Map String Key -> Map.Map String SourceProgram -> IO ()
saveInterfaces directory keys programs = do
  createDirectoryIfMissing True directory
  mapM_ save [(key, path, program) | (path, program) <- Map.toList programs, Just key <- [Map.lookup path keys]]
  where
    save (key, path, program) = do
      let file = interfacePath directory key
          Environment globals = programEnvironment program
          own = Map.filterWithKey (\symbol _ -> symbolModule symbol == SourceModule path) globals
          references = Map.restrictKeys (programReferences program) (Map.keysSet own)
          levelNames = Map.restrictKeys (programLevelNames program) (Map.keysSet own)
      current <- fromRight False <$> (try (holdeth file key) :: IO (Either SomeException Bool))
      unless current (replaceFile file (written key (Interface own (programExports program) references levelNames)))

-- the universe parameters and inferred constraints of each name a module
-- showeth. a shown name's constraints are part of what its importers were
-- checked against, though no source spelleth them.
type ShownUniverses = Map.Map String (Int, [Constraint])

shownUniverses :: String -> SourceProgram -> ShownUniverses
shownUniverses path program =
  Map.fromList
    [ (name, (definitionUniverses definition, sort (definitionConstraints definition)))
    | (name, FreshName symbol _) <- Map.toList (nameTable (programExports program)),
      symbolModule symbol == SourceModule path,
      Just definition <- [Map.lookup symbol globals]
    ]
  where
    Environment globals = programEnvironment program

-- each newly checked module's shown universes are compared with those last
-- recorded for its path beside the interfaces, then recorded. the result is
-- each module and shown name, kept under that name, whose universe
-- parameters or constraints changed. an unreadable record is no change, and a
-- failure to write leaveth the old record.
recordUniverses :: FilePath -> Map.Map String SourceProgram -> IO [(String, String)]
recordUniverses directory programs = do
  createDirectoryIfMissing True directory
  concat <$> traverse record (Map.toList programs)
  where
    record (path, program) = do
      let file = directory </> fingerprint path <.> "universes"
          current = shownUniverses path program
      present <- doesFileExist file
      previous <-
        if present
          then either (const Map.empty) (fromRight Map.empty) <$> (try (decodeFileOrFail file) :: IO (Either SomeException (Either (ByteOffset, String) ShownUniverses)))
          else pure Map.empty
      unless (previous == current) (replaceFile file current)
      pure [(path, name) | (name, True) <- Map.toList (Map.intersectionWith (/=) previous current)]

-- the running compiler's path, and its modification time.
compilerBuild :: IO Build
compilerBuild = do
  executable <- getExecutablePath
  Build executable . show <$> getModificationTime executable
