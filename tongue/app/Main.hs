{-# LANGUAGE MultilineStrings #-}

-- the cli shares one project loader across running, checking, and inspection.
-- `--editor-session` starteth the persistent bridge the editor useth.
module Main where

import Control.Exception qualified as Exception
import Control.Monad (unless)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Version (showVersion)
import GHC.IO.Encoding (setLocaleEncoding, utf8)
import Paths_tung (version)
import System.Directory (getCurrentDirectory)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitFailure, exitWith)
import System.FilePath ((</>))
import System.IO (hPutStrLn, hSetEncoding, hSetNewlineMode, noNewlineTranslation, stderr, stdin, stdout)
import Tung
import Tung.Core (Environment, replay)
import Tung.Run qualified as Run
import Tung.Source qualified as Source

main :: IO ()
main = do
  -- sources and output are utf-8 with line feeds on every system, whatever
  -- the locale or console saith.
  setLocaleEncoding utf8
  mapM_ (\handle -> hSetEncoding handle utf8 >> hSetNewlineMode handle noNewlineTranslation) [stdin, stdout, stderr]
  arguments <- getArgs
  (strict, allowed, args) <- either (\message -> putStrLn message >> exitFailure) pure (commandOptions arguments)
  case args of
    ["--name", name, path] -> checkNameFile strict allowed name path
    _ | Just _ <- allowed -> putStrLn "axiom options require --name" >> exitFailure
    ["--check-stdin"] -> checkStdin strict
    ["--editor-session"] -> editorSession
    ["--language-metadata"] -> putStr languageMetadata
    ["--library-paths"] -> getCurrentDirectory >>= listLibraryPaths
    ["--library-paths", path] -> listLibraryPaths path
    ["--check", path] -> checkFile strict path
    ["--pieces", path] -> readFile path >>= putStr . concatMap ((++ "\n") . renderPiece) . lexPieces
    ["--parse", path] -> readFile path >>= putStr . unlines . outlineSource
    ["--core", path] -> outlineFile outlineCore path
    ["--normal", path] -> outlineFile outlineNormal path
    ["--replay", path] -> readFile path >>= putStr . unlines . outlineReplay
    ["--recheck", path] -> recheckFile path
    ["--levels", path] -> readFile path >>= putStr . unlines . outlineLevels
    ["--tidy-stdin"] -> getContents >>= either (\message -> putStrLn ("tidy error: " ++ message) >> exitFailure) putStr . formatSource
    "--tidy" : paths | not (null paths) -> mapM formatFile paths >>= \results -> unless (and results) exitFailure
    ["--version"] -> putStrLn ("tung " ++ showVersion version)
    ["--help"] -> putStr usage
    path : programArgs
      | not ("-" `isPrefixOf` path) -> runFile strict path programArgs
    _ -> putStr usage >> exitFailure

-- proof-policy options precede the command. an explicit empty allowlist
-- cannot be combined with named allowances.
commandOptions :: [String] -> Either String (Bool, Maybe [String], [String])
commandOptions = go False Nothing False
  where
    go _ allowed empty ("--no-sorry" : rest) = go True allowed empty rest
    go strict allowed empty ("--allow-axiom" : name : rest)
      | not ("--" `isPrefixOf` name), not empty = go strict (Just (fromMaybe [] allowed ++ [name])) False rest
    go _ _ _ ["--allow-axiom"] = Left "--allow-axiom requireth a name"
    go strict allowed _ ("--no-axiom" : rest)
      | maybe True null allowed = go strict (Just []) True rest
    go _ _ _ ("--allow-axiom" : _) = Left "--allow-axiom requireth a name and cannot accompany --no-axiom"
    go _ _ _ ("--no-axiom" : _) = Left "--no-axiom cannot accompany --allow-axiom"
    go strict allowed _ args = Right (strict, allowed, args)

-- a project loaded from the library roots of `base`, and the `bring` paths it
-- reacheth, checked together.
withProject :: FilePath -> ([FilePath] -> IO (Either String Project)) -> (Project -> Diagnostic -> [Source.Hole] -> IO ()) -> (Source.SourceProgram -> IO ()) -> IO ()
withProject base load failed action =
  resolveLibraryRoots base >>= \case
    Left message -> projectFailure message
    Right roots ->
      load roots >>= \case
        Left message -> projectFailure message
        Right project@Project {projectPath, projectModule, projectSource, projectImports, projectImportPaths, projectSnapshot, projectImportSnapshots} -> do
          -- imports reuse checked interfaces; newly checked ones are saved, as
          -- is that of a root that others may bring.
          directory <- cacheDirectory projectPath
          keys <- (`Source.cacheKeys` maybe id (`Map.insert` projectSnapshot) projectModule projectImportSnapshots) <$> Source.compilerBuild
          (available, imported) <- Source.compileImportsCached (Just directory) keys Map.empty projectImportSnapshots (Source.snapshotImportPaths projectSnapshot)
          let owner = SourceModule (fromMaybe projectPath projectModule)
              failure known problem = failed project (failureDiagnostic projectSource projectImports problem) (Source.recoverSnapshotHoles known owner projectSnapshot projectImportSnapshots)
          case imported of
            Left problem -> failure available problem
            Right reached -> do
              -- a module that bringeth a shown name was checked against its
              -- universe constraints, which no source spelleth.
              changed <- Source.recordUniverses directory reached
              mapM_ (\(path, name) -> hPutStrLn stderr ("note: " ++ Map.findWithDefault path path projectImportPaths ++ ": the inferred universe constraints of shown '" ++ name ++ "' changed, and modules that bring it depend on them")) changed
              case Source.compileSnapshot reached owner projectSnapshot projectImportSnapshots of
                Left problem -> failure reached problem
                Right (program, _) -> do
                  mapM_ (\path -> Source.saveInterfaces directory keys (Map.singleton path program)) projectModule
                  action program

-- a file's failure is reported in the file that raised it.
withProgram :: FilePath -> (Source.SourceProgram -> IO ()) -> IO ()
withProgram path = withProject path (`loadProjectFile` path) (\project diagnostic _ -> report project diagnostic [])

-- a checked file's own core definitions, printed in one of the kernel's
-- outlines.
outlineFile :: (Environment -> ModuleId -> [String]) -> FilePath -> IO ()
outlineFile outline path = withProject path (`loadProjectFile` path) report \program ->
  putStr (unlines (outline (Source.sourceEnvironment program) (maybe (SourceModule path) (symbolModule . fst) (listToMaybe (Source.sourceDefinitions program)))))

-- every definition of a checked file and of all that it bringeth, cached or
-- not, built again by the kernel from the primitives alone.
recheckFile :: FilePath -> IO ()
recheckFile path = withProgram path \program -> do
  let verdicts = replay (Source.sourceEnvironment program)
      refused = [symbolName name ++ ": " ++ problem | (name, Left problem) <- verdicts]
  mapM_ putStrLn refused
  if null refused then putStrLn ("rechecked " ++ show (length verdicts) ++ " definitions") else exitFailure

-- a failure in an imported module is reported at that module's file.
-- checking still faileth, but unrelated unfinished proofs retain their goals.
report :: Project -> Diagnostic -> [Source.Hole] -> IO a
report Project {projectPath, projectSource, projectImports, projectImportPaths} diagnostic@Diagnostic {diagnosticPath} holes = do
  putStrLn
    ( renderFileDiagnostic
        (maybe projectPath (\owner -> Map.findWithDefault owner owner projectImportPaths) diagnosticPath)
        (maybe projectSource (\owner -> Map.findWithDefault projectSource owner projectImports) diagnosticPath)
        diagnostic
    )
  printGoals projectPath projectSource holes
  exitFailure

printGoals :: FilePath -> String -> [Source.Hole] -> IO ()
printGoals path source = mapM_ \hole@Source.Hole {holeSpan} ->
  putStrLn case holeSpan of
    Just span -> renderFileDiagnostic path source (Diagnostic GoalDiagnostic Nothing span (goalMessage hole))
    Nothing -> goalMessage hole

-- main runneth only after the whole program is checked.
runProgram :: [String] -> Source.SourceProgram -> IO ()
runProgram programArgs program = do
  host <- Run.ioHost programArgs
  case Run.runMain host program of
    Left message -> typeFailure message
    Right action ->
      action >>= \case
        Left message -> putStrLn ("runtime error: " ++ message) >> exitFailure
        Right 0 -> pure ()
        Right status -> exitWith (ExitFailure (fromInteger status))

-- each file is tidied on its own; one that doth not parse is reported and
-- left unchanged.
formatFile :: FilePath -> IO Bool
formatFile path = do
  source <- readFile path
  _ <- Exception.evaluate (length source)
  case formatSource source of
    Left message -> putStrLn ("tidy error: " ++ path ++ ": " ++ message) >> pure False
    Right formatted -> unless (formatted == source) (writeFile path formatted) >> pure True

runFile :: Bool -> FilePath -> [String] -> IO ()
runFile strict path programArgs = withProgram path \program -> do
  refuseSorry strict program
  runProgram programArgs program

-- a checked file is a module or a program: a `main` it defineth must be
-- `𝟙 effect`.
checkFile :: Bool -> FilePath -> IO ()
checkFile strict path = withProject path (`loadProjectFile` path) report \program -> do
  source <- readFile path
  checkedOk strict path source program

-- a checked program printeth `type ok`, each declaration or law that assumeth
-- `sorry`, and then the goal and named context of each `sorry` in the file.
-- under `--no-sorry` an assumption faileth instead.
checkedOk :: Bool -> FilePath -> String -> Source.SourceProgram -> IO ()
checkedOk strict path source program = do
  either typeFailure pure (Run.checkMain program)
  refuseSorry strict program
  putStrLn "type ok"
  mapM_ (putStrLn . ("sorry: " ++)) (Source.sorryAssumptions program)
  mapM_ (putStrLn . ("axiom: " ++)) (Source.axiomAssumptions program)
  printGoals path source (reverse (Source.sourceHoles program))

refuseSorry :: Bool -> Source.SourceProgram -> IO ()
refuseSorry strict program = case Source.sorryAssumptions program of
  assumptions@(_ : _)
    | strict -> mapM_ (putStrLn . ("sorry: " ++)) assumptions >> exitFailure
  _ -> pure ()

-- one name is audited independently of unfinished, unrelated declarations.
checkNameFile :: Bool -> Maybe [String] -> String -> FilePath -> IO ()
checkNameFile strict explicit name path = withProgram path \program -> do
  policy <- axiomPolicy explicit path
  case Source.auditVerified program strict policy name of
    Left message -> putStrLn ("name error: " ++ message) >> exitFailure
    Right (audit, verified) -> do
      putStr (proofReport audit verified)
      either (const exitFailure) pure verified

-- standard input is checked as a file in the current directory. it hath no
-- file position, so a failure printeth only its message.
checkStdin :: Bool -> IO ()
checkStdin strict = do
  source <- getContents
  current <- getCurrentDirectory
  withProject current (\roots -> loadProjectSource roots (current </> "<stdin>.tung") source) (\_ diagnostic holes -> putStrLn (diagnosticMessage diagnostic) >> printGoals "<stdin>" source holes >> exitFailure) $
    checkedOk strict "<stdin>" source

listLibraryPaths :: FilePath -> IO ()
listLibraryPaths path = resolveLibraryRoots path >>= either projectFailure (mapM_ putStrLn)

typeFailure :: String -> IO a
typeFailure message = putStrLn ("type error: " ++ message) >> exitFailure

projectFailure :: String -> IO a
projectFailure message = putStrLn ("project error: " ++ message) >> exitFailure

usage :: String
usage =
  """
  usage: tung <file.tung> [arguments...]
         tung --check <file.tung>
         tung --recheck <file.tung>
         tung --name <name> <file.tung>
         tung --tidy <file.tung>...
         tung --tidy-stdin
         tung --pieces <file.tung>
         tung --parse <file.tung>
         tung --core <file.tung>
         tung --normal <file.tung>
         tung --replay <file>
         tung --levels <file>
         tung --language-metadata
         tung --library-paths [project-path]
         tung --version

  --recheck buildeth each definition that a checked file reacheth again, through
  the kernel alone, trusting neither the elaborator nor cached interfaces.
  --name printeth the name's type and the sorry, axioms, and hosts it reacheth.
  --no-sorry before a command rejecteth any reachable sorry.
  --allow-axiom <name> may precede --name repeatedly; --no-axiom alloweth none.
  without either option, --name useth the nearest tung.yaml proof policy.
  --pieces printeth each lexed piece's utf-16 span and kind, one per line.
  --parse printeth a file's parse failures, syntax, roles, scopes, and tree,
  one node per line.
  --core printeth a file's checked core and all that it reacheth, and --normal
  the normal form of each of its own types and values.
  --replay readeth the lines of --core and printeth the kernel's verdict on
  each definition.
  --levels answereth a file of questions about universe levels, one per line.

  """
