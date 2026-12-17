{-# OPTIONS_GHC -Wno-orphans #-}

-- | checked module interfaces on disk, in `.tung/cache` beside the nearest
-- `tung.yaml`, or beside the file without one.
--
-- a module's key hasheth its source text, path, imports' keys, and the running
-- compiler's path and modification time, so an edited module, every module
-- reaching it, and a rebuilt compiler all miss. a module whose imports are
-- missing or unparsed hath no key.
--
-- an interface holdeth only the module's own definitions, exports, resolved
-- checking references, and written level names, which display alone useth.
-- loading interneth identities across decoded interfaces and primitives, then
-- rebuildeth each environment from its imports' interfaces, sharing them. the
-- format still storeth module and name: sharing is an optimisation, never the
-- meaning of equality.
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
-- kernel.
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
  ( cacheKeys,
    compilerBuild,
    loadInterfaces,
    recordUniverses,
    saveInterfaces,
  )
where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (guard, join, unless, void)
import Data.Binary (Binary (..), decodeFileOrFail, encodeFile, getWord8, putWord8)
import Data.Binary.Get (ByteOffset)
import Data.Bits (xor)
import Data.Char (ord)
import Data.Either (fromRight)
import Data.List (sort)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Word (Word64, Word8)
import Numeric (showHex)
import System.Directory (createDirectoryIfMissing, doesFileExist, getModificationTime, renameFile)
import System.Environment (getExecutablePath)
import System.FilePath ((<.>), (</>))
import Tung.Core.Check (Environment (..), Inferred (..))
import Tung.Core.Host qualified as H
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..), internSymbols)
import Tung.Source.Environment
import Tung.Source.Parse (SourceSnapshot (..))
import Tung.Source.Syntax (Declaration (..))
import Tung.Token (SourceSpan (..))

instance Binary ModuleId

instance Binary SourceSpan

instance Binary HostLiteral

instance Binary Constraint

instance Binary InductiveInfo

instance Binary DefinitionBody

instance Binary Definition

instance Binary Environment

instance Binary Inferred

instance Binary NameBinding

instance Binary Names

instance Binary ClassInfo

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
    RecordType fields -> putWord8 9 >> put fields
    Record fields -> putWord8 10 >> put fields
    Project record name -> putWord8 11 >> put record >> put name
    Field index value -> putWord8 12 >> put index >> put value
    Interval -> putWord8 13
    IntervalZero -> putWord8 14
    IntervalOne -> putWord8 15
    Path family left right -> putWord8 16 >> put family >> put left >> put right
    PathLambda body -> putWord8 17 >> put body
    PathApply path at left right -> putWord8 18 >> put path >> put at >> put left >> put right
    Coerce family from to value -> putWord8 19 >> put family >> put from >> put to >> put value
    Compose ty from to cases base -> putWord8 20 >> put ty >> put from >> put to >> put cases >> put base
    Glue base cases -> putWord8 21 >> put base >> put cases
    GlueIn base cases value -> putWord8 22 >> put base >> put cases >> put value
    Unglue base cases value -> putWord8 23 >> put base >> put cases >> put value
    Carry family from to value -> putWord8 24 >> put family >> put from >> put to >> put value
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
      9 -> RecordType <$> get
      10 -> Record <$> get
      11 -> Project <$> get <*> get
      12 -> Field <$> get <*> get
      13 -> pure Interval
      14 -> pure IntervalZero
      15 -> pure IntervalOne
      16 -> Path <$> get <*> get <*> get
      17 -> PathLambda <$> get
      18 -> PathApply <$> get <*> get <*> get <*> get
      19 -> Coerce <$> get <*> get <*> get <*> get
      20 -> Compose <$> get <*> get <*> get <*> get <*> get
      21 -> Glue <$> get <*> get
      22 -> GlueIn <$> get <*> get <*> get
      23 -> Unglue <$> get <*> get <*> get
      24 -> Carry <$> get <*> get <*> get <*> get
      _ -> fail "invalid term"

-- the hash is rebuilt from the name when an identity is read.
instance Binary SymbolId where
  put (SymbolId owner name) = put owner >> put name
  get = SymbolId <$> get <*> get

-- fnv-1a over the characters; Word64 overflow keepeth the hash modulo 2^64.
fingerprint :: String -> String
fingerprint text = showHex (foldl' (\hash character -> (hash `xor` fromIntegral (ord character)) * 1099511628211) (14695981039346656037 :: Word64) text) ""

-- each module's key, from its text and its imports' keys. a module whose
-- imports are missing or cyclic hath no key and is never cached.
cacheKeys :: String -> Map.Map String SourceSnapshot -> Map.Map String String
cacheKeys build modules = Map.mapMaybe id candidates
  where
    -- the map is lazy in its values, so a key may consult its imports' keys.
    candidates = Lazy.mapWithKey key modules
    key path snapshot = do
      imports <- importsOf snapshot
      importKeys <- traverse (\imported -> if imported == path then Nothing else join (Map.lookup imported candidates)) imports
      pure (fingerprint (show interfaceVersion ++ "\0" ++ build ++ "\0" ++ path ++ "\0" ++ snapshotText snapshot ++ "\0" ++ concat (sort importKeys)))

importsOf :: SourceSnapshot -> Maybe [String]
importsOf snapshot = case snapshotProgram snapshot of
  Right (declarations, _) -> Just [importPath | (_, ImportDeclaration {importPath}) <- declarations]
  Left _ -> Nothing

interfacePath :: FilePath -> String -> FilePath
interfacePath directory key = directory </> key <.> "interface"

-- an interface holdeth the module's own definitions, exports, and resolved
-- source references. imports supply the transitive environment and references.
-- each own definition's written level names travel for display.
data Interface = Interface (Map.Map SymbolId Definition) Names (Map.Map SymbolId (Set.Set SymbolId)) (Map.Map SymbolId [String])

-- source references must survive type computation. keys and decoding both
-- reject an interface without that provenance.
interfaceVersion :: Word8
interfaceVersion = 12

instance Binary Interface where
  put (Interface own exports references levelNames) = put interfaceVersion >> put own >> put exports >> put references >> put levelNames
  get = do
    version <- get
    if version == interfaceVersion then Interface <$> get <*> get <*> get <*> get else fail "unsupported interface format"

-- every module whose interface, and whose imports' interfaces, are on disk.
-- an unreadable file is ignored.
loadInterfaces :: FilePath -> Map.Map String SourceSnapshot -> Map.Map String String -> IO (Map.Map String SourceProgram)
loadInterfaces directory modules keys = do
  read' <- Map.fromList . concat <$> traverse load (Map.toList keys)
  -- binary decoding doth not preserve pointers. seed one pool from all keys
  -- before walking bodies, so self references and imported identities share
  -- the same keys without traversing rebuilt transitive environments.
  let intern = internSymbols (Map.unions (H.primitiveDefinitions : [own | Interface own _ _ _ <- Map.elems read']))
      interfaces = Map.map (\(Interface own exports references levelNames) -> Interface (Map.mapKeysMonotonic intern (Map.map (mapDefinitionSymbols intern) own)) (internNames intern exports) (Map.mapKeysMonotonic intern (Map.map (Set.mapMonotonic intern) references)) (Map.mapKeysMonotonic intern levelNames)) read'
      -- a lazy map, so each environment shareth its imports' environments.
      programs = Lazy.mapWithKey (rebuild programs) interfaces
  pure (Map.mapMaybe id programs)
  where
    load (path, key) = do
      let file = interfacePath directory key
      present <- doesFileExist file
      if not present then pure [] else fromRight [] <$> (try (readInterface path file) :: IO (Either SomeException [(String, Interface)]))
    readInterface path file =
      decodeFileOrFail file >>= \case
        Left _ -> pure []
        Right interface -> [(path, interface)] <$ evaluate interface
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
saveInterfaces :: FilePath -> Map.Map String String -> Map.Map String SourceProgram -> IO ()
saveInterfaces directory keys programs = do
  createDirectoryIfMissing True directory
  mapM_ save [(key, path, program) | (path, program) <- Map.toList programs, Just key <- [Map.lookup path keys]]
  where
    save (key, path, program) = do
      let file = interfacePath directory key
          temporary = file <.> "partial"
          Environment globals = programEnvironment program
          own = Map.filterWithKey (\symbol _ -> symbolModule symbol == SourceModule path) globals
          references = Map.restrictKeys (programReferences program) (Map.keysSet own)
          levelNames = Map.restrictKeys (programLevelNames program) (Map.keysSet own)
      present <- doesFileExist file
      unless present $
        void (try (encodeFile temporary (Interface own (programExports program) references levelNames) >> renameFile temporary file) :: IO (Either SomeException ()))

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
          temporary = file <.> "partial"
          current = shownUniverses path program
      present <- doesFileExist file
      previous <-
        if present
          then either (const Map.empty) (either (const Map.empty) id) <$> (try (decodeFileOrFail file) :: IO (Either SomeException (Either (ByteOffset, String) ShownUniverses)))
          else pure Map.empty
      unless (previous == current) $
        void (try (encodeFile temporary current >> renameFile temporary file) :: IO (Either SomeException ()))
      pure [(path, name) | (name, True) <- Map.toList (Map.intersectionWith (/=) previous current)]

-- the running compiler's identity: its path and modification time.
compilerBuild :: IO String
compilerBuild = do
  executable <- getExecutablePath
  modified <- getModificationTime executable
  pure (executable ++ show modified)
