-- source text compiled as the library compileth snapshots. the string forms
-- keep only a failure's text.
module Test.Compile
  ( compileSource,
    compileProject,
    compileProjectWith,
    compileProjectDetailed,
    compileYieldWith,
    bringNatural,
    naturalModule,
    standardSources,
    loadStandard,
    shareStandard,
    checkStandardModule,
    filesWithExtension,
  )
where

import Control.Concurrent (forkIO, getNumCapabilities, newEmptyMVar, putMVar, setNumCapabilities, takeMVar)
import Control.Concurrent.QSem (newQSem, signalQSem, waitQSem)
import Control.Exception (SomeException, bracket_, evaluate, throwIO, try)
import Control.Monad (forM)
import Data.Bifunctor (first)
import Data.Bits (xor)
import Data.Char (ord)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (isInfixOf, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import GHC.Conc (getNumProcessors)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, listDirectory, removeFile)
import System.Environment (lookupEnv)
import System.FilePath (takeBaseName, takeExtension, (</>))
import System.IO.Unsafe (unsafeInterleaveIO, unsafePerformIO)
import Tung (readLibraryImports)
import Tung.Core (Inferred, ModuleId (..))
import Tung.Source (CompileFailure (..), SourceProgram, SourceSnapshot, cacheKeys, compileImports, compileSnapshot, loadInterfaces, saveInterfaces, snapshotImportPaths, sourceSnapshot)

compileSource :: ModuleId -> String -> Either String SourceProgram
compileSource owner source = compileProject owner source Map.empty

compileProject :: ModuleId -> String -> Map.Map String String -> Either String SourceProgram
compileProject = compileProjectWith Map.empty

compileProjectWith :: Map.Map String SourceProgram -> ModuleId -> String -> Map.Map String String -> Either String SourceProgram
compileProjectWith compiled owner source = first failureText . compileProjectDetailed compiled owner source

compileProjectDetailed :: Map.Map String SourceProgram -> ModuleId -> String -> Map.Map String String -> Either CompileFailure SourceProgram
compileProjectDetailed compiled owner source modules = fst <$> compileYieldDetailed compiled owner source modules

compileYieldWith :: Map.Map String SourceProgram -> ModuleId -> String -> Map.Map String String -> Either String (SourceProgram, Maybe Inferred)
compileYieldWith compiled owner source modules = first failureText (compileYieldDetailed compiled owner source modules)

compileYieldDetailed :: Map.Map String SourceProgram -> ModuleId -> String -> Map.Map String String -> Either CompileFailure (SourceProgram, Maybe Inferred)
compileYieldDetailed compiled owner source modules =
  compileSnapshot compiled owner (sourceSnapshot (bringNatural source)) (Map.map sourceSnapshot (Map.mapWithKey bringing modules `Map.union` naturalModule))
  where
    -- a library module bringeth what it nameth; one that only speaketh of
    -- `ℕ` in a comment would bring the naturals into a cycle.
    bringing path written
      | path == naturalPath || Map.lookup path standardSources == Just written = written
      | otherwise = bringNatural written

-- `ℕ` is a library type, so a source that nameth it must bring it. sources
-- about something else need not say so, and lie beside a file that only
-- declareth it, unless they bring the library's.
bringNatural :: String -> String
bringNatural source
  | 'ℕ' `elem` source && not (any (`isInfixOf` source) [naturalPath, "often.tung", "type ℕ"]) = "bring " ++ naturalPath ++ " " ++ source
  | otherwise = source

naturalPath :: String
naturalPath = "number/natural.tung"

-- that file with the type alone, which bindeth no host key.
naturalModule :: Map.Map String String
naturalModule = Map.singleton naturalPath "type ℕ: * { zero: ℕ, next: [ℕ; ℕ] } show ℕ, next"

-- each test process readeth one immutable source snapshot. fixture overrides
-- bypass this cache, including every transitive dependant of a changed source.
standardSources :: Map.Map String String
standardSources = let (sources, _, _, _) = standard in sources

-- what is newly checked is saved for this run and later ones.
loadStandard :: [String] -> IO (Either String (Map.Map String SourceProgram))
loadStandard paths = do
  checked <- readIORef cache
  if all (`Map.member` checked) paths
    then pure (Right checked)
    else checkLayers checked >>= either (pure . Left . failureText) (\compiled -> Right compiled <$ writeIORef cache compiled)
  where
    (_, snapshots, keys, cache) = standard
    needed = reach Set.empty paths
    reach seen = \case
      [] -> seen
      path : rest
        | Set.member path seen -> reach seen rest
        | otherwise -> reach (Set.insert path seen) (importsOf path ++ rest)
    importsOf path = maybe [] snapshotImportPaths (Map.lookup path snapshots)
    -- modules whose imports are all checked form a layer, and are checked side
    -- by side. each is saved and read back, since a checked module retaineth
    -- its elaboration: the whole library held so filleth over 12 gb.
    checkLayers checked = case Set.toList (Set.filter ready needed) of
      -- every module is checked, or a cycle or an absent module remaineth.
      [] -> pure (compileImports checked snapshots paths)
      layer -> do
        results <- atOnce 4 [evaluate (compileImports checked snapshots [path]) >>= traverse (keep path) | path <- layer]
        case sequence results of
          Left failure -> pure (Left failure)
          Right modules -> do
            let done = Map.union checked (Map.fromList modules)
            loaded <- loadInterfaces interfaceDirectory snapshots (Map.restrictKeys keys (Map.keysSet done))
            checkLayers $! Map.union loaded done
      where
        ready path = Map.notMember path checked && all (`Map.member` checked) (importsOf path)
        keep path compiled = do
          let own = Map.restrictKeys compiled (Set.singleton path)
          saveInterfaces interfaceDirectory keys own
          pure (path, own Map.! path)

-- run actions side by side, at most so many at once, and keep their order.
atOnce :: Int -> [IO a] -> IO [a]
atOnce limit actions = do
  before <- getNumCapabilities
  processors <- getNumProcessors
  setNumCapabilities (min limit processors)
  slots <- newQSem limit
  waiting <- forM actions \action -> do
    done <- newEmptyMVar
    _ <- forkIO (bracket_ (waitQSem slots) (signalQSem slots) (try action) >>= putMVar done)
    pure done
  results <- mapM takeMVar waiting
  setNumCapabilities before
  mapM (either (throwIO :: SomeException -> IO a) pure) results

-- one library module checked from its source, its imports taken as given. it
-- is the root here, since an import keepeth only what others may see.
checkStandardModule :: Map.Map String SourceProgram -> String -> Either String SourceProgram
checkStandardModule imports path =
  let (_, snapshots, _, _) = standard
      check snapshot = fst <$> first failureText (compileSnapshot imports (SourceModule path) snapshot snapshots)
   in maybe (Left ("library module was not loaded: " ++ path)) check (Map.lookup path snapshots)

-- every process beginneth with the interfaces an earlier run saved. they are
-- read when first needed, so a group without the library waiteth for none.
{-# NOINLINE standard #-}
standard :: (Map.Map String String, Map.Map String SourceSnapshot, Map.Map String String, IORef (Map.Map String SourceProgram))
standard = unsafePerformIO do
  sources <- readLibraryImports "." >>= either fail pure
  mapM_ (evaluate . length) (Map.elems sources)
  let snapshots = Map.map sourceSnapshot sources
  keys <- (`cacheKeys` snapshots) <$> libraryBuild
  directory <- fromMaybe interfaceDirectory <$> lookupEnv sharedVariable
  cache <- unsafeInterleaveIO (loadInterfaces directory snapshots keys) >>= newIORef
  pure (sources, snapshots, keys, cache)

interfaceDirectory :: FilePath
interfaceDirectory = "dist-newstyle/test-interfaces"

-- the parent test process checketh the library once and saveth its interfaces
-- in a directory it nameth to its group processes. interfaces an earlier run
-- saved for the same sources are reused, and stale ones removed. a module that
-- faileth is not saved, so each group checketh and reporteth it again.
shareStandard :: IO (String, FilePath)
shareStandard = do
  let directory = interfaceDirectory
      (_, snapshots, keys, _) = standard
  _ <- loadStandard (Map.keys snapshots)
  createDirectoryIfMissing True directory
  stale <- filter ((`notElem` Map.elems keys) . takeBaseName) <$> listDirectory directory
  mapM_ (removeFile . (directory </>)) stale
  pure (sharedVariable, directory)

-- checking dependeth only on the compiler library's sources, so interfaces
-- outlive a rebuild that changed only the tests.
libraryBuild :: IO String
libraryBuild = show . foldl' (\hash character -> (hash `xor` ord character) * 16777619) (2166136261 :: Int) . concat <$> (traverse readFile . sort =<< filesWithExtension ".hs" "src")

filesWithExtension :: String -> FilePath -> IO [FilePath]
filesWithExtension extension directory = do
  entries <- map (directory </>) <$> listDirectory directory
  concat <$> traverse (\entry -> doesDirectoryExist entry >>= \nested -> if nested then filesWithExtension extension entry else pure [entry | takeExtension entry == extension]) entries

sharedVariable :: String
sharedVariable = "TUNG_TEST_INTERFACES"
