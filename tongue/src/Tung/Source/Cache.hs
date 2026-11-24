{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | checked module interfaces on disk. a key hasheth a module's source, the
-- keys of its imports, and the compiler build, so an interface is reused only
-- when nothing it was checked from hath changed.
module Tung.Source.Cache
  ( cacheKeys,
    compilerBuild,
    loadInterfaces,
    saveInterfaces,
  )
where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (guard, join, unless, void)
import Data.Binary (Binary (..), decodeFileOrFail, encodeFile, getWord8, putWord8)
import Data.Bits (xor)
import Data.Char (ord)
import Data.Either (fromRight)
import Data.List (sort)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Word (Word64, Word8)
import GHC.Generics (Generic)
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

deriving stock instance Generic ModuleId

deriving stock instance Generic SourceSpan

deriving stock instance Generic Constraint

deriving stock instance Generic InductiveInfo

deriving stock instance Generic DefinitionBody

deriving stock instance Generic Definition

deriving stock instance Generic Environment

deriving stock instance Generic Inferred

deriving stock instance Generic NameBinding

deriving stock instance Generic Names

deriving stock instance Generic ClassInfo

deriving stock instance Generic Hole

deriving stock instance Generic SourceProgram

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
  put plicity = put (plicity == Implicit)
  get = (\implicit -> if implicit then Implicit else Explicit) <$> get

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
data Interface = Interface (Map.Map SymbolId Definition) Names (Map.Map SymbolId (Set.Set SymbolId))

-- source references must survive type computation. keys and decoding both
-- reject an interface without that provenance.
interfaceVersion :: Word8
interfaceVersion = 6

instance Binary Interface where
  put (Interface own exports references) = put interfaceVersion >> put own >> put exports >> put references
  get = do
    version <- get
    if version == interfaceVersion then Interface <$> get <*> get <*> get else fail "unsupported interface format"

-- every module whose interface, and whose imports' interfaces, are on disk.
-- an unreadable file is ignored.
loadInterfaces :: FilePath -> Map.Map String SourceSnapshot -> Map.Map String String -> IO (Map.Map String SourceProgram)
loadInterfaces directory modules keys = do
  read' <- Map.fromList . concat <$> traverse load (Map.toList keys)
  -- binary decoding doth not preserve pointers. seed one pool from all keys
  -- before walking bodies, so self references and imported identities share
  -- the same keys without traversing rebuilt transitive environments.
  let intern = internSymbols (Map.unions (H.primitiveDefinitions : [own | Interface own _ _ <- Map.elems read']))
      interfaces = Map.map (\(Interface own exports references) -> Interface (Map.mapKeysMonotonic intern (Map.map (mapDefinitionSymbols intern) own)) (internNames intern exports) (Map.mapKeysMonotonic intern (Map.map (Set.mapMonotonic intern) references))) read'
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
    rebuild programs path (Interface own exports references) = do
      imports <- Map.lookup path modules >>= importsOf
      imported <- traverse (\path -> join (Map.lookup path programs)) imports
      let environments = map (globals . programEnvironment) imported
          definitions = Map.unions (own : H.primitiveDefinitions : environments)
          allReferences = Map.unionsWith Set.union (references : map programReferences imported)
      guard (Map.keysSet references `Set.isSubsetOf` Map.keysSet own)
      guard (Set.unions (Map.elems references) `Set.isSubsetOf` Map.keysSet definitions)
      pure (SourceProgram (Environment definitions) [] exports Set.empty exports [] allReferences [])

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
      present <- doesFileExist file
      unless present $
        void (try (encodeFile temporary (Interface own (programExports program) references) >> renameFile temporary file) :: IO (Either SomeException ()))

-- the running compiler's identity: its path and modification time.
compilerBuild :: IO String
compilerBuild = do
  executable <- getExecutablePath
  modified <- getModificationTime executable
  pure (executable ++ show modified)
