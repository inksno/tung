-- shared helpers for the dependent core and source test groups.
module Test.Support
  ( level,
    sort,
    rejectAll,
    rejectContaining,
    accepts,
    axiomFree,
    validateDefinitions,
    normalisesTo,
    normalisesAll,
    eraseLevels,
    compileAs,
    compileWithEquality,
    equalitySource,
    Library,
    loadLibrary,
    libraryModule,
    auditingModule,
    axiomFreeIn,
    withModules,
    compileWith,
    sameNormalIn,
    fixtureSource,
    repositorySource,
    World (..),
    world,
    runWorld,
    runSimulated,
  )
where

import Control.Monad.Trans.State.Strict (State, gets, modify', runState, state)
import Data.Either (fromLeft, isLeft)
import Data.Foldable (traverse_)
import Data.Functor (void)
import Data.Functor.Identity (Identity (..))
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import System.Directory (doesFileExist, getCurrentDirectory)
import System.FilePath (takeDirectory, (</>))
import Test.Compile (checkStandardModule, compileProject, compileProjectWith, compileSource, loadStandard, standardSources)
import Test.Harness (Test, expect, expectEq)
import Tung.Core
import Tung.Run (HostIO (..), Request, Response, Runtime, runMain)
import Tung.Source (SourceProgram, auditProof, normaliseSourceExpression, sourceDefinitions, sourceEnvironment, verifyProof)

level :: Int -> Level
level n = iterate LSucc LZero !! n

sort :: Int -> Term
sort = Sort . level

rejectAll :: String -> [String] -> Either String a -> Test
rejectAll label fragments result = expect (label ++ ": " ++ message) (isLeft result && all (`isInfixOf` message) fragments)
  where
    message = fromLeft "unexpected acceptance" result

rejectContaining :: String -> String -> Either String a -> Test
rejectContaining label expected = rejectAll label [expected]

-- a source that checketh, whatever it yieldeth.
accepts :: String -> Either String a -> Test
accepts label result = expectEq label (Right ()) (void result)

-- in a checked program, the named proofs rest on no hole and no axiom.
axiomFree :: String -> Either String SourceProgram -> [String] -> Test
axiomFree label program names = expectEq label (Right ()) do
  checked <- program
  traverse (auditProof checked) names >>= mapM_ (verifyProof checked True (Just []))

-- recheck every source definition in a compiled program with the kernel.
validateDefinitions :: SourceProgram -> Either String SourceProgram
validateDefinitions program = program <$ traverse_ (validate (sourceEnvironment program) . snd) (sourceDefinitions program)

-- in a checked program, an expression normaliseth to another.
normalisesTo :: String -> Either String SourceProgram -> String -> String -> Test
normalisesTo label program actual expected = expectEq label (Right True) (program >>= \checked -> sameNormalIn checked actual expected)

-- in a checked program, each expression normaliseth to its partner.
normalisesAll :: String -> Either String SourceProgram -> [(String, String)] -> Test
normalisesAll label program pairs = expectEq label (Right (True <$ pairs)) (program >>= \checked -> traverse (uncurry (sameNormalIn checked)) pairs)

-- separate source elaborations may generalise their universe holes differently.
eraseLevels :: Term -> Term
eraseLevels = \case
  Global symbol levels -> Global symbol (LZero <$ levels)
  Sort _ -> Sort LZero
  term -> runIdentity (mapChildren (\_ -> Identity . eraseLevels) term)

compileAs :: FilePath -> String -> Either String SourceProgram
compileAs = compileSource . SourceModule

-- a source that bringeth the equality family below as `equal.tung`.
compileWithEquality :: FilePath -> String -> Either String SourceProgram
compileWithEquality name source = compileProject (SourceModule name) ("bring equal.tung\n" ++ source) (Map.singleton "equal.tung" equalitySource)

-- isolated source tests may supply this ordinary family as an explicit fixture.
-- library tests check the real declaration and its dependent lemmas.
equalitySource :: String
equalitySource = "show type =:[@A:*; x:A; A;*] { =1:x = @A x }\n"

-- library sources and the modules a group useth, compiled once.
data Library = Library (Map.Map String String) (Map.Map String SourceProgram)

loadLibrary :: [String] -> IO Library
loadLibrary paths = do
  compiled <- loadStandard paths >>= either fail pure
  pure (Library standardSources compiled)

-- a checked owning module retaineth private helpers for model and proof tests.
-- a loaded interface keepeth only shown names, so the module is checked again
-- from its source against its loaded imports.
libraryModule :: Library -> String -> Either String SourceProgram
libraryModule (Library _ compiled) path
  | Map.member path compiled = checkStandardModule (Map.delete path compiled) path
  | otherwise = Left ("library module was not loaded: " ++ path)

-- a module whose named proofs are to be audited. the loaded one answereth for
-- shown names, so only a private name hath the module checked again.
auditingModule :: Library -> String -> [String] -> Either String SourceProgram
auditingModule library@(Library _ compiled) path names = case Map.lookup path compiled of
  Just loaded | Right _ <- traverse (auditProof loaded) names -> Right loaded
  _ -> libraryModule library path

-- in a library module, the named proofs rest on no hole and no axiom.
axiomFreeIn :: Library -> String -> String -> [String] -> Test
axiomFreeIn library label path names = axiomFree label (auditingModule library path names) names

-- further sources beside the library, keyed by bring path. a changed source
-- invalidateth every cached module, including its transitive dependants.
withModules :: [(String, String)] -> Library -> Library
withModules modules (Library sources compiled) =
  let added = Map.fromList modules
      changed = any (\(path, source) -> maybe False (/= source) (Map.lookup path sources)) (Map.toList added)
   in Library (Map.union added sources) (if changed then Map.empty else compiled)

-- a source may use any library module; loaded ones are not checked again.
compileWith :: Library -> FilePath -> String -> Either String SourceProgram
compileWith (Library sources compiled) name source = compileProjectWith compiled (SourceModule name) source sources

-- both expressions are checked, normalised, and compared without universe levels.
sameNormalIn :: SourceProgram -> String -> String -> Either String Bool
sameNormalIn program actual expected = do
  first <- normaliseSourceExpression program actual
  second <- normaliseSourceExpression program expected
  pure (eraseLevels first == eraseLevels second)

-- a fixture is a source that several tests extend.
fixtureSource :: FilePath -> IO String
fixtureSource name = repositorySource ("tongue" </> "test" </> "fixture" </> name)

-- a file of the repository; tests may run from the package or repository root.
repositorySource :: FilePath -> IO String
repositorySource name = getCurrentDirectory >>= search
  where
    search directory = do
      let path = directory </> name
      found <- doesFileExist path
      if found
        then readFile path
        else
          if takeDirectory directory == directory
            then fail ("cannot find " ++ name)
            else search (takeDirectory directory)

-- a deterministic world for the dependent runner.
data World = World
  { worldInput :: [String],
    worldOutput :: String,
    worldFiles :: Map.Map FilePath String,
    worldArguments :: [String],
    worldEnvironment :: [(String, String)],
    -- `serve` answereth each queued request, then reporteth that none remain.
    worldRequests :: [Request],
    worldResponses :: [Response],
    worldTasks :: Map.Map Int (Either String Runtime)
  }

world :: World
world = World [] "" Map.empty [] [] [] [] Map.empty

runWorld :: World -> SourceProgram -> Either String (Either String Integer, World)
runWorld start program = (`runState` start) <$> runMain simulated program

-- a run from queued input lines to its exit status and written text.
runSimulated :: SourceProgram -> [String] -> Either String (Either String Integer, String)
runSimulated program inputs = fmap worldOutput <$> runWorld world {worldInput = inputs} program

-- random is 0.25, the clock is 1700000000, `echo` is the only program, and
-- tasks finish when forked.
simulated :: HostIO (State World)
simulated =
  HostIO
    { hostWrite = \text -> Right <$> modify' \current -> current {worldOutput = worldOutput current ++ text},
      hostRead =
        gets worldInput >>= \case
          line : rest -> modify' (\current -> current {worldInput = rest}) >> pure (Right line)
          [] -> pure (Left "end of input"),
      hostReadFile = \path -> maybe (Left ("no file " ++ path)) Right . Map.lookup path <$> gets worldFiles,
      hostWriteFile = \path text -> Right <$> modify' \current -> current {worldFiles = Map.insert path text (worldFiles current)},
      hostAppendFile = \path text -> Right <$> modify' \current -> current {worldFiles = Map.insertWith (flip (++)) path text (worldFiles current)},
      hostRandom = pure 0.25,
      hostUnixTime = pure 1700000000,
      hostArguments = gets worldArguments,
      hostEnvironment = \name -> lookup name <$> gets worldEnvironment,
      hostRunProcess = \command inputs -> pure case command of
        "echo" -> Right (0, unwords inputs ++ "\n", "")
        _ -> Left ("no program " ++ command),
      hostFork = \action -> do
        result <- action
        state \current -> let handle = Map.size (worldTasks current) in (handle, current {worldTasks = Map.insert handle result (worldTasks current)}),
      hostWait = \handle -> fromMaybe (Left "unknown task") . Map.lookup handle <$> gets worldTasks,
      hostWaitFor = \handle _ -> Map.lookup handle <$> gets worldTasks,
      hostCancel = \_ -> pure (),
      hostSleep = \_ -> pure (),
      hostServe = \_ respond ->
        let serve =
              gets worldRequests >>= \case
                [] -> pure (Left "no more requests")
                request : rest -> do
                  modify' \current -> current {worldRequests = rest}
                  respond request >>= \case
                    Left stop -> pure (Right stop)
                    Right response -> modify' (\current -> current {worldResponses = worldResponses current ++ [response]}) >> serve
         in serve
    }
