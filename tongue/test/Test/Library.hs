-- local paths and pinned git checkouts supply ordinary modules.
module Test.Library (group) where

import Control.Monad (void)
import Data.Char (toUpper)
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import System.Directory (canonicalizePath, createDirectory, createDirectoryIfMissing, createDirectoryLink, renameDirectory)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, takeFileName, (</>))
import System.Process (readProcessWithExitCode)
import Test.Harness (Test, expect, expectEq, withDirectory)
import Test.Support (rejectAll)
import Tung (cacheDirectory, loadProjectFile, projectImports, proofAxiomPolicy, resolveLibraryRoots)

group :: IO [Test]
group =
  pure $
    [pinnedCheckout, gitSubdirectory, distinctGitSubdirectories, conflictingGitSubdirectoryNames, escapedGitSubdirectory, localPathDependency, transitivePathDependency, sharedTransitivePin, conflictingTransitivePins, conflictingAliasedPins, conflictingRepositoryNames, conflictingLibrarySources, conflictingPathNames, conflictingPathAndGitSources, invalidPathSource, transitiveCheckout, proofPolicyForms, proofPolicyNearestProject, cachePlace]
      ++ [ rejectManifest label yaml fragments
         | (label, yaml, fragments) <-
             [ ("rejecteth a moving git revision", yamlManifest [("sample", "../source", "main")], []),
               ("rejecteth duplicate yaml dependency names", "dependencies:\n  sample:\n    repo: ../first\n    hash: abc\n  sample:\n    repo: ../second\n    hash: def\n", ["DuplicateKey"]),
               ("rejecteth misspelled yaml fields", "dependencies:\n  sample:\n    repository: ../source\n    hash: abc\n", ["unknown library field 'repository'"]),
               ("rejecteth malformed yaml", "dependencies: [\n", [])
             ]
         ]
      ++ map
        (uncurry invalidProofPolicy)
        [ ("null", "expected Object"),
          ("{ axiom: [] }", "unknown proof field 'axiom'"),
          ("{ axioms: null }", "expected Array"),
          ("{ axioms: [1] }", "expected String"),
          ("{ axioms: [trusted, trusted] }", "duplicate proof axiom names")
        ]

proofPolicyForms :: Test
proofPolicyForms = withDirectory \root -> do
  let owner = root </> "main.tung"
  writeFile owner "let answer ^ +1"
  absent <- proofAxiomPolicy owner
  forms <-
    traverse
      ( \policy -> do
          writeFile (root </> "tung.yaml") ("dependencies: {}\n" ++ policy)
          proofAxiomPolicy owner
      )
      ["", "proof: {}\n", "proof: { axioms: [] }\n", "proof: { axioms: [trusted, 'often~≍_to_='] }\n"]
  expectEq
    "distinguish absent and empty proof axiom policies and preserve names"
    [Right Nothing, Right Nothing, Right Nothing, Right (Just []), Right (Just ["trusted", "often~≍_to_="])]
    (absent : forms)

proofPolicyNearestProject :: Test
proofPolicyNearestProject = withDirectory \root -> do
  let library = root </> "library"
      project = root </> "project"
      source = project </> "src"
      owner = source </> "main.tung"
      dependencies = "dependencies: { sample: { path: ../library } }\n"
  mapM_ (createDirectoryIfMissing True) [library, source]
  writeFile owner "let answer ^ +1"
  writeFile (root </> "tung.yaml") "dependencies: {}\nproof: { axioms: [outer] }\n"
  writeFile (library </> "tung.yaml") "dependencies: {}\nproof: { axioms: [] }\n"
  writeFile (project </> "tung.yaml") (dependencies ++ "proof: { axioms: [trusted] }\n")
  selected <- proofAxiomPolicy owner
  roots <- resolveLibraryRoots owner
  writeFile (project </> "tung.yaml") dependencies
  absent <- proofAxiomPolicy owner
  expectedRoot <- canonicalizePath library
  expectEq
    "only the nearest project manifest governeth its proof policy"
    (Right (Just ["trusted"]), Right [expectedRoot], Right Nothing)
    (selected, roots, absent)

-- a source that is no file, as standard input, hath its cache beside it too.
cachePlace :: Test
cachePlace = withDirectory \root -> do
  writeFile (root </> "main.tung") ""
  places <- traverse cacheDirectory [root, root </> "main.tung", root </> "<stdin>.tung"]
  expectEq "the cache lieth in the source's directory" (replicate 3 (root </> ".tung" </> "cache")) places

invalidProofPolicy :: String -> String -> Test
invalidProofPolicy policy fragment = withDirectory \root -> do
  let owner = root </> "main.tung"
  writeFile owner "let answer ^ +1"
  writeFile (root </> "tung.yaml") ("dependencies: {}\nproof: " ++ policy ++ "\n")
  selected <- proofAxiomPolicy owner
  roots <- resolveLibraryRoots owner
  expect ("rejecteth malformed proof policy " ++ policy) $
    all (either (isInfixOf fragment) (const False)) [void selected, void roots]

pinnedCheckout :: Test
pinnedCheckout = withDirectory \root -> do
  let repository = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
  commit <- initCommitted repository [("value.tung", "show let value ^ +41")]
  writeFiles project [("tung.yaml", yamlManifest [("sample", "file://" ++ repository, map toUpper commit)]), ("main.tung", "bring value.tung let answer ^ value + +1")]
  first <- resolveLibraryRoots owner
  imported <- importedSource first owner "value.tung"
  writeFile (repository </> "value.tung") "show let value ^ +99"
  commitAll repository "second"
  renameDirectory repository (root </> "source-moved")
  offline <- resolveLibraryRoots owner
  pure $ case (first, imported, offline) of
    (Right [firstRoot], Right (Just "show let value ^ +41"), Right [offlineRoot]) ->
      if firstRoot == offlineRoot then Nothing else Just "git library cache changed after its source moved"
    other -> Just ("pinned git library failed: " ++ show other)

gitSubdirectory :: Test
gitSubdirectory = withDirectory \root -> do
  let repository = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
  commit <- initCommitted repository [("library/value.tung", "show let value ^ +42"), ("outside.tung", "show let outside ^ +0")]
  writeFiles project [("tung.yaml", yamlSubdirManifest [("library", repository, commit, "library")]), ("main.tung", "bring value.tung let answer ^ value")]
  roots <- resolveLibraryRoots owner
  imported <- importedSource roots owner "value.tung"
  pure $ case (roots, imported) of
    (Right [libraryRoot], Right (Just "show let value ^ +42"))
      | takeFileName libraryRoot == "library" -> Nothing
    other -> Just ("git library subdirectory failed: " ++ show other)

distinctGitSubdirectories :: Test
distinctGitSubdirectories = withDirectory \root -> do
  let repository = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
  commit <- initCommitted repository [("first/first.tung", "show let one ^ +1"), ("second/second.tung", "show let two ^ +2")]
  writeFiles
    project
    [ ("tung.yaml", yamlSubdirManifest [("first", repository, commit, "first"), ("second", repository, commit, "second")]),
      ("main.tung", "bring first.tung bring second.tung let answer ^ one + two")
    ]
  roots <- resolveLibraryRoots owner
  one <- importedSource roots owner "first.tung"
  two <- importedSource roots owner "second.tung"
  expectEq
    "distinct git subdirectories load independently"
    (Right 2, Right (Just "show let one ^ +1"), Right (Just "show let two ^ +2"))
    (length <$> roots, one, two)

conflictingGitSubdirectoryNames :: Test
conflictingGitSubdirectoryNames = withDirectory \root -> do
  let repository = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
  commit <- initCommitted repository [("library/value.tung", "show let value ^ +1")]
  writeFiles project [("tung.yaml", yamlSubdirManifest [("first", repository, commit, "library"), ("second", repository, commit, "library")]), ("main.tung", "let answer ^ +1")]
  rejectRoots "rejecteth two names for one git subdirectory" ["repository '" ++ repository ++ "' subdirectory 'library'", "library 'first'", "library 'second'"] owner

escapedGitSubdirectory :: Test
escapedGitSubdirectory = withDirectory \root -> do
  let repository = root </> "source"
      outside = root </> "outside"
      project = root </> "project"
      owner = project </> "main.tung"
  initRepository repository
  createDirectory outside
  createDirectoryLink outside (repository </> "escape")
  commitAll repository "symlink"
  commit <- headCommit repository
  writeFiles project [("tung.yaml", yamlSubdirManifest [("escape", repository, commit, "escape")]), ("main.tung", "let answer ^ +1")]
  rejectRoots "rejecteth a git library subdirectory outside its checkout" ["escapeth checkout"] owner

localPathDependency :: Test
localPathDependency = withDirectory \root -> do
  let library = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
      source = library </> "value.tung"
  writeFiles library [("value.tung", "show let value ^ +41")]
  writeFiles project [("tung.yaml", "dependencies:\n  sample:\n    path: ../source\n"), ("main.tung", "bring value.tung let answer ^ value + +1")]
  first <- resolveLibraryRoots owner
  firstImport <- importedSource first owner "value.tung"
  writeFile source "show let value ^ +99"
  second <- resolveLibraryRoots owner
  secondImport <- importedSource second owner "value.tung"
  expected <- canonicalizePath library
  expectEq
    "local library path tracketh source edits"
    (Right [expected], Right (Just "show let value ^ +41"), Right [expected], Right (Just "show let value ^ +99"))
    (first, firstImport, second, secondImport)

transitivePathDependency :: Test
transitivePathDependency = withDirectory \root -> do
  let owner = root </> "project/main.tung"
  writeFiles
    root
    [ ("dependency/dep.tung", "show let answer ^ +42"),
      ("parent/parent.tung", "bring dep.tung show let value ^ answer"),
      ("parent/tung.yaml", "dependencies:\n  dependency:\n    path: ../dependency\n"),
      ("project/tung.yaml", "dependencies:\n  parent:\n    path: ../parent\n"),
      ("project/main.tung", "bring parent.tung let outcome ^ value")
    ]
  roots <- resolveLibraryRoots owner
  imported <- importedSource roots owner "dep.tung"
  expectEq "transit local path resolveth" (Right 2, Right (Just "show let answer ^ +42")) (length <$> roots, imported)

importedSource :: Either String [FilePath] -> FilePath -> FilePath -> IO (Either String (Maybe String))
importedSource (Left message) _ _ = pure (Left message)
importedSource (Right roots) owner name = do
  project <- loadProjectFile roots owner
  pure (Map.lookup name . projectImports <$> project)

rejectManifest :: String -> String -> [String] -> Test
rejectManifest label yaml fragments = withDirectory \root -> do
  writeFiles root [("main.tung", "let answer ^ +1"), ("tung.yaml", yaml)]
  rejectRoots label fragments (root </> "main.tung")

rejectRoots :: String -> [String] -> FilePath -> Test
rejectRoots label fragments owner = resolveLibraryRoots owner >>= rejectAll label fragments

transitiveCheckout :: Test
transitiveCheckout = withDirectory \root -> do
  let dependency = root </> "dependency"
      parent = root </> "parent"
      project = root </> "project"
      owner = project </> "main.tung"
  dependencyCommit <- initCommitted dependency [("dep.tung", "show let answer ^ +42")]
  parentCommit <- initCommitted parent [("parent.tung", "bring dep.tung show let value ^ answer"), ("tung.yaml", yamlManifest [("dependency", dependency, dependencyCommit)])]
  writeFiles project [("tung.yaml", yamlManifest [("parent", "../parent", parentCommit)]), ("main.tung", "bring parent.tung let outcome ^ value")]
  resolved <- resolveLibraryRoots owner
  imported <- importedSource resolved owner "dep.tung"
  expectEq "transit git library resolveth" (Right 2, Right (Just "show let answer ^ +42")) (length <$> resolved, imported)

sharedTransitivePin :: Test
sharedTransitivePin = withDirectory \root -> do
  (repository, first, _) <- dependencyVersions root
  owner <- createDiamond root repository first "shared" first
  result <- resolveLibraryRoots owner
  expectEq "shareth one checkout for an agreed transit pin" (Right 3) (length <$> result)

conflictingTransitivePins :: Test
conflictingTransitivePins = withDirectory \root -> do
  (repository, first, second) <- dependencyVersions root
  createDiamond root repository first "shared" second
    >>= rejectRoots "rejecteth conflicting transit pins before import" ["library 'shared'", first, second]

conflictingAliasedPins :: Test
conflictingAliasedPins = withDirectory \root -> do
  (repository, first, second) <- dependencyVersions root
  createDiamond root repository first "renamed" second
    >>= rejectRoots "rejecteth different aliases for two versions of one repository" ["repository '" ++ repository ++ "'", first, second]

conflictingRepositoryNames :: Test
conflictingRepositoryNames = withDirectory \root -> do
  (repository, commit, _) <- dependencyVersions root
  createDiamond root repository commit "renamed" commit
    >>= rejectRoots "rejecteth two names for one library repository" ["repository '" ++ repository ++ "'", "library 'shared'", "library 'renamed'"]

conflictingLibrarySources :: Test
conflictingLibrarySources = withDirectory \root -> do
  (firstRepository, firstCommit, _) <- dependencyVersions root
  let other = root </> "other"
  createDirectory other
  (secondRepository, secondCommit, _) <- dependencyVersions other
  createDiamondWith root (firstRepository, "shared", firstCommit) (secondRepository, "shared", secondCommit)
    >>= rejectRoots "rejecteth one library name from two repositories" ["library 'shared'", firstRepository, secondRepository]

conflictingPathNames :: Test
conflictingPathNames = withDirectory \root -> do
  let source = root </> "source"
      project = root </> "project"
      owner = project </> "main.tung"
  createDirectory source
  writeFiles project [("main.tung", "let answer ^ +1"), ("tung.yaml", "dependencies:\n  first:\n    path: ../source\n  second:\n    path: ../source\n")]
  resolved <- canonicalizePath source
  rejectRoots "rejecteth two names for one local library path" ["path '" ++ resolved ++ "'", "library 'first'", "library 'second'"] owner

conflictingPathAndGitSources :: Test
conflictingPathAndGitSources = withDirectory \root -> do
  let source = root </> "source"
      owner = root </> "project/main.tung"
  commit <- initCommitted source [("value.tung", "show let value ^ +1")]
  writeFiles
    root
    [ ("parent/tung.yaml", yamlManifest [("shared", source, commit)]),
      ("project/tung.yaml", "dependencies:\n  parent:\n    path: ../parent\n  shared:\n    path: ../source\n"),
      ("project/main.tung", "let answer ^ +1")
    ]
  rejectRoots "rejecteth a local path and git pin for one library name" ["library 'shared'", commit, "local path"] owner

invalidPathSource :: Test
invalidPathSource = withDirectory \root -> do
  let owner = root </> "main.tung"
  writeFiles root [("main.tung", "let answer ^ +1"), ("tung.yaml", "dependencies:\n  sample:\n    path: missing\n")]
  missing <- resolveLibraryRoots owner
  writeFile (root </> "tung.yaml") "dependencies:\n  sample:\n    path: .\n    repo: elsewhere\n    hash: '0123456789012345678901234567890123456789'\n"
  mixed <- resolveLibraryRoots owner
  expect "rejecteth missing and mixed library sources" $
    either (isInfixOf "does not exist") (const False) missing
      && either (isInfixOf "either 'path' or 'repo' with 'hash' and optional 'subdir'") (const False) mixed

dependencyVersions :: FilePath -> IO (FilePath, String, String)
dependencyVersions root = do
  let repository = root </> "dependency"
  first <- initCommitted repository [("dep.tung", "show let answer ^ +1")]
  writeFile (repository </> "dep.tung") "show let answer ^ +2"
  commitAll repository "second"
  second <- headCommit repository
  pure (repository, first, second)

createDiamond :: FilePath -> FilePath -> String -> String -> String -> IO FilePath
createDiamond root dependency first secondName second =
  createDiamondWith root (dependency, "shared", first) (dependency, secondName, second)

createDiamondWith :: FilePath -> (FilePath, String, String) -> (FilePath, String, String) -> IO FilePath
createDiamondWith root left right = do
  parents <- traverse createParent [("left", left), ("right", right)]
  let project = root </> "project"
      owner = project </> "main.tung"
  writeFiles project [("tung.yaml", yamlManifest [(name, "../" ++ name, commit) | (name, commit) <- parents]), ("main.tung", "let answer ^ +1")]
  pure owner
  where
    createParent (name, (dependency, dependencyName, commit)) = do
      parentCommit <- initCommitted (root </> name) [("tung.yaml", yamlManifest [(dependencyName, dependency, commit)])]
      pure (name, parentCommit)

yamlManifest :: [(String, String, String)] -> String
yamlManifest entries = yamlSubdirManifest [(name, repository, commit, "") | (name, repository, commit) <- entries]

yamlSubdirManifest :: [(String, String, String, FilePath)] -> String
yamlSubdirManifest entries =
  "dependencies:\n"
    ++ concat
      [ "  " ++ name ++ ":\n    repo: " ++ show repository ++ "\n    hash: " ++ show commit ++ "\n" ++ (if null subdirectory then "" else "    subdir: " ++ show subdirectory ++ "\n")
      | (name, repository, commit, subdirectory) <- entries
      ]

writeFiles :: FilePath -> [(FilePath, String)] -> IO ()
writeFiles root = mapM_ \(path, content) -> do
  let target = root </> path
  createDirectoryIfMissing True (takeDirectory target)
  writeFile target content

initCommitted :: FilePath -> [(FilePath, String)] -> IO String
initCommitted repository files = do
  initRepository repository
  writeFiles repository files
  commitAll repository "initial"
  headCommit repository

headCommit :: FilePath -> IO String
headCommit repository = runGit ["-C", repository, "rev-parse", "HEAD"]

initRepository :: FilePath -> IO ()
initRepository repository = do
  createDirectoryIfMissing True repository
  runGit ["init", "--quiet", repository]
  runGit ["-C", repository, "config", "user.name", "Tung Test"]
  void (runGit ["-C", repository, "config", "user.email", "tung-test@example.invalid"])

commitAll :: FilePath -> String -> IO ()
commitAll repository message = do
  runGit ["-C", repository, "add", "."]
  void (runGit ["-C", repository, "commit", "--quiet", "-m", message])

runGit :: [String] -> IO String
runGit arguments = do
  (status, output, errors) <- readProcessWithExitCode "git" arguments ""
  case status of
    ExitSuccess -> pure (filter (/= '\n') output)
    ExitFailure _ -> fail ("git " ++ unwords arguments ++ ": " ++ errors)
