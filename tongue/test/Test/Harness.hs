-- shared assertions preserve the boundary between static evaluator rejection
-- and deliberate runtime failure from an unhandled effect. further library
-- imports are compiled once per process; a test replacing a library source
-- invalidateth that cache and its compiled dependants in both shared helpers.
module Test.Harness
  ( Test,
    runGroups,
    selectGroups,
    expect,
    expectEq,
    expectFailure,
    propertyTest,
    parseOk,
    parseErr,
    typeOk,
    typeErr,
    typeOkWith,
    typeErrWith,
    runnableErr,
    evalOkWith,
    evalTypeErrWith,
    evaluateSource,
    evaluateSourceWithArgs,
    runMainSource,
    checkSource,
    checkFileSource,
    integerSource,
    withDirectory,
    filesWithExtension,
  )
where

import Control.Concurrent (forkIO, killThread, newEmptyMVar, newMVar, putMVar, takeMVar, threadDelay, withMVar)
import Control.Concurrent.QSem (newQSem, signalQSem, waitQSem)
import Control.Exception (bracket, bracket_, evaluate)
import Control.Monad (foldM, forM, when)
import Data.Functor (void, (<&>))
import Data.List (elemIndex, intercalate, isInfixOf, isPrefixOf, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Time.Clock.POSIX (getPOSIXTime)
import Foreign.C.Types (CInt (..))
import GHC.Conc (getNumProcessors)
import System.Directory (createDirectory, getTemporaryDirectory, removePathForcibly)
import System.Environment qualified as Environment
import System.Exit (ExitCode (..), exitFailure, exitWith)
import System.FilePath ((</>))
import System.IO (hFlush, stdout)
import System.IO.Unsafe (unsafePerformIO)
import System.Process (env, proc, readCreateProcessWithExitCode)
import Test.Compile (compileProjectDetailed, compileYieldWith, filesWithExtension, loadStandard, shareStandard, standardSources)
import Test.QuickCheck qualified as QuickCheck
import Test.QuickCheck.Random qualified as QuickCheck
import Text.Read (readMaybe)
import Tung
import Tung.Run (checkMain, ioHost, renderRuntime, requireMain, runMain, runYield)
import Tung.Source (CompileFailure (..), FailureKind (..), SourceProgram, parseProgram, snapshotImportPaths, sourceSnapshot)

type Test = IO (Maybe String)

-- each group is named once, where it is listed; its action buildeth the
-- tests, loading what they share.
runGroups :: [(String, IO [Test])] -> IO ()
runGroups groups = do
  progress <- (== Just "1") <$> Environment.lookupEnv "TUNG_TEST_PROGRESS"
  selected <- Environment.lookupEnv "TUNG_TEST_GROUP"
  case selected of
    -- each group runneth in its own process, so caches stay per group. groups
    -- run in parallel, slowest first, and print whole when they finish. they
    -- begin with the library's interfaces, checked once here.
    Nothing -> runTogether (map fst groups)
    Just names -> case selectGroups groups names of
      Left message -> putStrLn message >> exitFailure
      Right [single] -> runGroup progress single
      Right several -> runTogether (map fst several)
  where
    runTogether chosen = do
      shared <- shareStandard
      executable <- Environment.getExecutablePath
      environment <- Environment.getEnvironment
      processors <- getNumProcessors
      jobs <- maybe processors (max 1) . (>>= readMaybe) <$> Environment.lookupEnv "TUNG_TEST_JOBS"
      slots <- newQSem jobs
      printing <- newMVar ()
      let names = sortOn (\name -> fromMaybe (length slowGroups) (elemIndex name slowGroups)) chosen
          run name = bracket_ (waitQSem slots) (signalQSem slots) do
            let childEnvironment = ("TUNG_TEST_GROUP", name) : shared : filter ((`notElem` ["TUNG_TEST_GROUP", fst shared]) . fst) environment
            (status, output, errors) <- readCreateProcessWithExitCode (proc executable []) {env = Just childEnvironment} ""
            withMVar printing \_ -> putStr (output ++ errors) >> hFlush stdout
            pure status
      finished <- forM names \name -> do
        done <- newEmptyMVar
        _ <- forkIO (run name >>= putMVar done)
        pure done
      statuses <- mapM takeMVar finished
      case [failure | failure@(ExitFailure _) <- statuses] of
        failure : _ -> exitWith failure
        [] -> pure ()
    runGroup progress (name, action) = do
      tests <- watched (name ++ "'s loading") action
      when progress (putStrLn ("running " ++ name) >> hFlush stdout)
      failures <- foldM (runTest progress name) [] (zip [1 :: Int ..] tests)
      if null failures
        then putStrLn ("ok " ++ name ++ " (" ++ show (length tests) ++ " tests)")
        else mapM_ putStrLn (reverse failures) >> exitFailure
    runTest progress name failures (index, test) = do
      when progress (putStrLn (name ++ "/" ++ show index) >> hFlush stdout)
      result <- watched (name ++ "/" ++ show index) (test >>= evaluate)
      -- force each outcome before the next test, releasing successful checks.
      pure $! case result of
        Nothing -> failures
        Just failure -> (name ++ "/" ++ failure) : failures

-- a step that never endeth is named and endeth its group's process, rather than
-- outlasting ci's own limit without a word. c's `_exit` stoppeth the process
-- even while its main thread is in a foreign call, which no exception doth.
watched :: String -> IO a -> IO a
watched label action = bracket (forkIO guard) killThread (const action)
  where
    guard = do
      threadDelay (minutes * 60 * 1000000)
      putStrLn (label ++ " outlasteth " ++ show minutes ++ " minutes")
      hFlush stdout
      endProcess 1
    minutes = 20 :: Int

foreign import ccall unsafe "_exit" endProcess :: CInt -> IO ()

-- groups that take longest start first, so parallel runs finish together.
slowGroups :: [String]
slowGroups = ["type", "evaluate", "standard", "program", "module", "recursion", "source"]

-- an explicit selection must name existing groups; a typo cannot pass zero tests.
selectGroups :: [(String, a)] -> String -> Either String [(String, a)]
selectGroups groups selection = case unknown of
  _ : _ -> Left ("unknown test groups: " ++ intercalate ", " unknown)
  []
    | null requested -> Left "no test groups selected"
    | otherwise -> Right [entry | entry@(name, _) <- groups, name `elem` requested]
  where
    requested = words selection
    unknown = filter (`notElem` map fst groups) requested

expect :: String -> Bool -> Test
expect name passed = pure $ if passed then Nothing else Just name

expectEq :: (Eq a, Show a) => String -> a -> a -> Test
expectEq name expected actual =
  expectMessage name (expected == actual) ("expected " ++ show expected ++ ", got " ++ show actual)

propertyTest :: (QuickCheck.Testable property) => String -> property -> Test
propertyTest name property = do
  result <-
    QuickCheck.quickCheckWithResult
      QuickCheck.stdArgs
        { QuickCheck.chatty = False,
          QuickCheck.maxSuccess = 50,
          QuickCheck.replay = Just (QuickCheck.mkQCGen 20260820, 0)
        }
      property
  pure case result of
    QuickCheck.Success {} -> Nothing
    _ -> Just (name ++ ": " ++ QuickCheck.output result)

parseOk, typeOk :: String -> String -> Test
parseOk name = expectEq name (Right ()) . void . parseProgram
typeOk name source = expectEq name "type ok" (checkSource False source Map.empty)

-- a rejection nameth the message it expecteth, after a name and before the
-- source, so a case cannot pass by failing for another reason.
parseErr, typeErr, runnableErr :: String -> String -> String -> Test
parseErr name expected = expectFailure name "" expected . either id (const "accepted") . parseProgram
typeErr name expected source = typeErrWith name expected source Map.empty
runnableErr name expected source = expectFailure name "type error:" expected (checkSource True source Map.empty)

typeOkWith :: String -> String -> Map.Map String String -> Test
typeOkWith name source imports = expectEq name "type ok" (checkSource False source imports)

typeErrWith :: String -> String -> String -> Map.Map String String -> Test
typeErrWith name expected source imports = expectFailure name "type error:" expected (checkSource False source imports)

evalOkWith :: String -> String -> Map.Map String String -> String -> Test
evalOkWith name source imports expected = evaluateSource source imports >>= expectEq name expected

evalTypeErrWith :: String -> String -> String -> Map.Map String String -> Test
evalTypeErrWith name expected source imports = evaluateSource source imports >>= expectFailure name "eval error: type error:" expected

-- `type ok`, or the parse or type error. a runnable source must also define
-- `main`. a test's own modules join the compiled library.
checkSource :: Bool -> String -> Map.Map String String -> String
checkSource runnable = checkWith (if runnable then requireMain else const (Right ()))

-- as `tung --check`: a module, or a program whose `main` is runnable.
checkFileSource :: String -> Map.Map String String -> String
checkFileSource = checkWith checkMain

checkWith :: (SourceProgram -> Either String ()) -> String -> Map.Map String String -> String
checkWith entry source imports = case compiled >>= \modules -> either (Left . failureText) Right (compileProjectDetailed modules (SourceModule "main.tung") source (Map.union imports librarySources)) of
  Left message -> message
  Right program
    | Left message <- entry program -> "type error: " ++ message
    | otherwise -> "type ok"
  where
    (librarySources, compiled) = libraryFor source imports
    failureText CompileFailure {failureKind, failureText = text} = (if failureKind == ParseFailure then "parse error: " else "type error: ") ++ text

-- the yielded value, printed, or `eval error:` and the failure.
evaluateSource :: String -> Map.Map String String -> IO String
evaluateSource = evaluateSourceWithArgs []

evaluateSourceWithArgs :: [String] -> String -> Map.Map String String -> IO String
evaluateSourceWithArgs arguments source imports = do
  let (librarySources, compiled) = libraryFor source imports
  case compiled >>= \modules -> compileYieldWith modules (SourceModule "main.tung") source (Map.union imports librarySources) of
    Left message -> pure ("eval error: type error: " ++ message)
    Right (_, Nothing) -> pure "eval error: nothing is yielded"
    Right (program, Just inferred) -> do
      host <- ioHost arguments
      runYield host program inferred <&> either ("eval error: " ++) (("eval ok: " ++) . renderRuntime)

-- `main` performed: `ok` and its exit status, or the failure.
runMainSource :: String -> Map.Map String String -> IO String
runMainSource source imports = do
  let (librarySources, compiled) = libraryFor source imports
  case compiled >>= \modules -> compileYieldWith modules (SourceModule "main.tung") source (Map.union imports librarySources) of
    Left message -> pure ("type error: " ++ message)
    Right (program, _) -> do
      host <- ioHost []
      case runMain host program of
        Left message -> pure ("type error: " ++ message)
        Right action -> action <&> either ("runtime error: " ++) (\status -> "ok " ++ show status)

-- fixture overrides invalidate all checked interfaces; unchanged tests load
-- only their direct library imports, whose transitive imports are shared.
libraryFor :: String -> Map.Map String String -> (Map.Map String String, Either String (Map.Map String SourceProgram))
libraryFor source imports = (standardSources, compiled)
  where
    changed = any (\(path, text) -> maybe False (/= text) (Map.lookup path standardSources)) (Map.toList imports)
    paths = filter (`Map.member` standardSources) (snapshotImportPaths (sourceSnapshot source))
    compiled
      | changed = Right Map.empty
      | otherwise = unsafePerformIO do
          cached <- loadStandard paths
          -- the root compiler owneth diagnostic order, including parse failures.
          pure (either (const (Right Map.empty)) Right cached)
{-# NOINLINE libraryFor #-}

-- a failure that beginneth with `prefix` and containeth `expected`.
expectFailure :: String -> String -> String -> String -> Test
expectFailure name prefix expected actual =
  expectMessage name (prefix `isPrefixOf` actual && expected `isInfixOf` actual) ("expected a failure containing " ++ show expected ++ ", got " ++ show actual)

expectMessage :: String -> Bool -> String -> Test
expectMessage name passed detail = pure $ if passed then Nothing else Just (name ++ ": " ++ detail)

-- an integer literal always hath a sign; unsigned digits are a natural.
integerSource :: (Integral a, Show a) => a -> String
integerSource value = (if value < 0 then "" else "+") ++ show value

-- a fresh directory, removed after the test.
withDirectory :: (FilePath -> Test) -> Test
withDirectory = bracket create removePathForcibly
  where
    create = do
      base <- getTemporaryDirectory
      stamp <- round . (* 1000000) <$> getPOSIXTime
      let path = base </> ("tung-test-" ++ show (stamp :: Integer))
      createDirectory path
      pure path
