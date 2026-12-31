-- project loading tests filesystem discovery without involving cli presentation.
module Test.Project (group) where

import Control.Exception (evaluate)
import Control.Monad ((>=>))
import Data.Map.Strict qualified as Map
import System.Directory (canonicalizePath, createDirectoryIfMissing, createFileLink, listDirectory)
import System.FilePath (takeDirectory, (</>))
import System.Mem.StableName (makeStableName)
import Test.Compile (bringNatural, compileProject, compileProjectWith, naturalModule)
import Test.Harness (Test, expectEq, withDirectory)
import Test.Support (equalitySource, rejectContaining)
import Tung (ModuleId (..), Project (..), loadEditorProject, loadProjectFile)
import Tung.Core (HostLiteral (..), SymbolId (..), Term (Global, Literal))
import Tung.Source (Build (..), DependencyKind (..), ProofDependency (..), auditDependencies, auditProof, cacheKeys, compileImports, loadInterfaces, normaliseSourceExpression, recordUniverses, saveInterfaces, sourceEnvironment, sourceExports, sourceGlobal, sourceSnapshot, typeOfName, verifyProof)

group :: IO [Test]
group =
  pure
    [ nestedImports,
      preparedProject,
      localImportPaths,
      moduleRootImport,
      rootModule,
      localShadowsModuleRoot,
      ambiguousModuleRoots,
      missingImport,
      ambiguousRelativeImport,
      canonicalAlias,
      editorProject,
      interfaceRoundTrip,
      universeRecord,
      interfaceProofAudit,
      interfaceKeys,
      interfaceFiles
    ]

nestedImports :: Test
nestedImports = withProject files "main.tung" \result ->
  expectEq "loadeth nested relative imports" (Right expected) (projectContents <$> result)
  where
    files =
      [ ("main.tung", "bring lib/a.tung let main: [_:;] ^ only"),
        ("lib/a.tung", "bring b.tung show let a ^ b"),
        ("lib/b.tung", "show let b ^ +1")
      ]
    expected =
      ( "bring lib/a.tung let main: [_:;] ^ only",
        Map.fromList
          [ ("lib/a.tung", "bring b.tung show let a ^ b"),
            ("b.tung", "show let b ^ +1")
          ]
      )

    projectContents project = (projectSource project, projectImports project)

preparedProject :: Test
preparedProject = withProject [("main.tung", "bring dep.tung let answer ^ value"), ("dep.tung", "show let value ^ +41")] "main.tung" \case
  Left message -> pure (Just message)
  Right Project {projectPath, projectSource, projectImports} ->
    expectEq "prepared project checketh and inspecteth a type" (Right "ℤ") (compileProject (SourceModule projectPath) projectSource projectImports >>= (`typeOfName` "answer"))

localImportPaths :: Test
localImportPaths = withDirectory \root -> do
  let mainPath = root </> "main.tung"
      depPath = root </> "dep.tung"
  writeProject root [("main.tung", "bring dep.tung"), ("dep.tung", "show let value ^ +1")]
  canonicalMain <- canonicalizePath mainPath
  canonicalDep <- canonicalizePath depPath
  result <- loadProjectFile [] mainPath
  expectEq
    "retaineth owning filesystem paths"
    (Right (Just (canonicalMain, canonicalDep)))
    ((\Project {projectPath, projectImportPaths} -> (projectPath,) <$> Map.lookup "dep.tung" projectImportPaths) <$> result)

moduleRootImport :: Test
moduleRootImport = withDirectory \root -> do
  let source = "show let shared ^ +7"
  writeProject root [("project/main.tung", "bring shared.tung"), ("modules/shared.tung", source)]
  result <- loadProjectFile [root </> "modules"] (root </> "project/main.tung")
  expectEq "loadeth an import from a module root" (Right (Just source)) (Map.lookup "shared.tung" . projectImports <$> result)

-- a root that others may bring is checked under the path they bring it by, so
-- its interface serveth them too.
rootModule :: Test
rootModule = withDirectory \root -> do
  writeProject root [("project/main.tung", "bring deep/shared.tung"), ("modules/deep/shared.tung", "show let shared ^ +7")]
  roots <- traverse (loadProjectFile [root </> "modules"] . (root </>)) ["modules/deep/shared.tung", "project/main.tung"]
  expectEq "a root file in a module root is known by its bring path" (Right [Just ("deep" </> "shared.tung"), Nothing]) (map projectModule <$> sequence roots)

localShadowsModuleRoot :: Test
localShadowsModuleRoot = withDirectory \root -> do
  let localSource = "show let shared ^ +2"
  writeProject
    root
    [ ("project/main.tung", "bring shared.tung"),
      ("project/shared.tung", localSource),
      ("modules/shared.tung", "show let shared ^ +1")
    ]
  result <- loadProjectFile [root </> "modules"] (root </> "project/main.tung")
  expectEq "local use precedeth a module root" (Right (Just localSource)) (Map.lookup "shared.tung" . projectImports <$> result)

ambiguousModuleRoots :: Test
ambiguousModuleRoots = withDirectory \root -> do
  writeProject
    root
    [ ("project/main.tung", "bring shared.tung"),
      ("left/shared.tung", "show let left ^ +1"),
      ("right/shared.tung", "show let right ^ +2")
    ]
  loadProjectFile [root </> "left", root </> "right"] (root </> "project/main.tung")
    >>= rejectContaining "rejecteth duplicate module-root matches" "ambiguous bring 'shared.tung'"

missingImport :: Test
missingImport =
  withProject [("main.tung", "bring missing.tung")] "main.tung" $
    rejectContaining "reporteth the owner of a missing use" "from '"

ambiguousRelativeImport :: Test
ambiguousRelativeImport =
  withProject files "main.tung" $
    rejectContaining "rejecteth one use spelling for two files" "ambiguous bring 'shared.tung'"
  where
    files =
      [ ("main.tung", "bring left/a.tung bring right/b.tung"),
        ("left/a.tung", "bring shared.tung"),
        ("left/shared.tung", "show let left ^ +1"),
        ("right/b.tung", "bring shared.tung"),
        ("right/shared.tung", "show let right ^ +2")
      ]

canonicalAlias :: Test
canonicalAlias = withDirectory \root -> do
  writeProject root [("main.tung", "bring source.tung bring alias.tung"), ("source.tung", "show let value ^ +1")]
  createFileLink (root </> "source.tung") (root </> "alias.tung")
  loadProjectFile [] (root </> "main.tung")
    >>= rejectContaining "rejecteth two import paths for one canonical file" "resolveth to the same file"

-- the editor's load readeth an unsaved text before the file, and leaveth out
-- a missing or ambiguous bring for checking to report at its span.
editorProject :: Test
editorProject = withDirectory \root -> do
  writeProject
    root
    [ ("main.tung", "bring dep.tung bring missing.tung bring shared.tung"),
      ("dep.tung", "show let saved ^ +1"),
      ("left/shared.tung", "show let left ^ +1"),
      ("right/shared.tung", "show let right ^ +2")
    ]
  dep <- canonicalizePath (root </> "dep.tung")
  result <- loadEditorProject [root </> "left", root </> "right"] (Map.singleton (root </> "dep.tung") "show let unsaved ^ +2") (root </> "main.tung") "bring dep.tung bring missing.tung bring shared.tung"
  expectEq
    "an editor project readeth unsaved texts and leaveth out unresolved brings"
    (Right (Map.singleton "dep.tung" "show let unsaved ^ +2", Map.singleton "dep.tung" dep))
    ((\Project {projectImports, projectImportPaths} -> (projectImports, projectImportPaths)) <$> result)

withProject :: [(FilePath, String)] -> FilePath -> (Either String Project -> Test) -> Test
withProject files entry assertion =
  withDirectory \root -> writeProject root files >> loadProjectFile [] (root </> entry) >>= assertion

writeProject :: FilePath -> [(FilePath, String)] -> IO ()
writeProject root = mapM_ \(path, source) -> do
  let target = root </> path
  createDirectoryIfMissing True (takeDirectory target)
  writeFile target source

-- a shown name whose universe constraints change is reported once; a body
-- that keepeth them, or a name not shown, is not.
universeRecord :: Test
universeRecord = withDirectory \root -> do
  let record source = either (const (pure [("failed", "")])) (recordUniverses root) (compileImports Map.empty (Map.singleton "a.tung" (sourceSnapshot source)) ["a.tung"])
  outcomes <-
    traverse
      record
      [ "show let wrap: [A: *; *] ^ A let hidden: [A: *; *] ^ A",
        "show let wrap: [A: *; *] ^ [A; A] let hidden: [A: *; *] ^ *",
        "show let wrap: [A: *; *] ^ *",
        "show let wrap: [A: *; *] ^ *"
      ]
  expectEq "changed universe constraints of shown names" [[], [], [("a.tung", "wrap")], []] outcomes

-- interfaces preserve private bodies, class registries, re-exports, and nominal
-- identities. repeated references share one symbol after checking and loading.
interfaceRoundTrip :: Test
interfaceRoundTrip = withDirectory \root -> do
  let modules = Map.map sourceSnapshot (Map.map bringNatural (Map.fromList sources) `Map.union` naturalModule)
      keys = cacheKeys (Build "tung" "build") modules
  case compileImports Map.empty modules ["a.tung"] of
    Left failure -> pure (Just (show failure))
    Right compiled -> do
      saveInterfaces root keys compiled
      loaded <- loadInterfaces root modules keys
      sharing <- traverse shared [compiled, loaded]
      let same path = (sourceEnvironment <$> Map.lookup path loaded) == (sourceEnvironment <$> Map.lookup path compiled) && (sourceExports <$> Map.lookup path loaded) == (sourceExports <$> Map.lookup path compiled)
      expectEq
        "interfaces preserve checking, exports, nominal identity, and symbol sharing"
        (True, [Right expected, Right expected], [True, True])
        ( Map.keys loaded == Map.keys compiled && all same (Map.keys compiled),
          map checked [compiled, loaded],
          sharing
        )
  where
    sources =
      [ ( "a.tung",
          """
          bring b.tung base
          bring c.tung different
          show base~two
          show base~one
          show base~keep
          show base~rose_sample
          show base~depth
          show base~keeps
          show let a:base~two ^ base~value base~keep
          show let number ^ base~number
          """
        ),
        ( "b.tung",
          """
          show type two:* { one:two, other:two }
          show class keeps:[A:*; *] { keep:[A; A] }
          bizen:two keeps { x keep ^ x }
          let secret:two ^ one
          show let value:two ^ secret keep
          show let number ^ +7
          type box:[A:*; *] { pack:[A; A box] }
          type rose:* { leaf:rose, node:[rose box; rose] }
          show let rose_sample:rose ^ (leaf pack @rose) node
          show let depth:[rose; ℕ] ^
            {_:rose ^ ℕ} recur rose {_:rose box ^ ℕ}
              0 {child:rose box ^ {below:ℕ ^ below next}}
              {child:rose ^ {below:ℕ ^ below}}
          """
        ),
        ("c.tung", "show type two:* { one:two }")
      ]
    checked compiled = do
      program <- rootProgram compiled
      traverse (normaliseSourceExpression program) ["answer", "number", "different~one", "shared~rose_sample shared~depth"]
    rootProgram compiled = compileProjectWith compiled RootModule rootSource Map.empty
    rootSource =
      """
      bring a.tung shared
      bring c.tung different
      let answer:shared~two ^ shared~a shared~keep
      let number:ℤ ^ shared~number
      """
    expected = [Global (SymbolId (SourceModule "b.tung") "one") [], Literal (SymbolId PrimitiveModule "ℤ") (IntegerValue 7), Global (SymbolId (SourceModule "c.tung") "one") [], Literal (SymbolId (SourceModule "number/natural.tung") "ℕ") (NaturalValue 1)]
    shared programs = case references programs of
      Nothing -> pure False
      Just symbols -> do
        names <- traverse (evaluate >=> makeStableName) symbols
        pure case names of
          first : rest -> all (== first) rest
          [] -> False
    references programs = do
      defining <- Map.lookup "b.tung" programs
      using <- either (const Nothing) Just (rootProgram programs)
      original <- sourceGlobal defining "one"
      exported <- sourceGlobal using "shared~one"
      case normaliseSourceExpression using "answer" of
        Right (Global used _) -> Just [original, exported, used]
        _ -> Nothing

interfaceProofAudit :: Test
interfaceProofAudit = withDirectory \root -> do
  let modules = Map.map sourceSnapshot (Map.map bringNatural (Map.fromList sources) `Map.union` naturalModule)
      keys = cacheKeys (Build "tung" "proof-audit") modules
  case compileImports Map.empty modules ["a.tung"] of
    Left failure -> pure (Just (show failure))
    Right compiled -> do
      saveInterfaces root keys compiled
      loaded <- loadInterfaces root modules keys
      expectEq
        "proof dependencies and policies survive a disk interface round trip"
        [Right expected, Right expected]
        (map checked [compiled, loaded])
  where
    sources =
      [ ("a.tung", "bring b.tung source\nshow source~visible\nshow source~computed\nshow let theorem:ℕ ^ source~secret"),
        ( "b.tung",
          equalitySource
            ++ """
               show axiom visible:ℕ
               axiom hidden:ℕ
               let ignore:[ℕ;*] ^ {_ ^ ℕ}
               let annotation:* ^ hidden ignore
               show let secret:annotation ^ 0
               let add:[ℕ;ℕ;ℕ] ^ 'add_natural' foreign
               show let computed:(0 add 0) = 0 ^ =1
               """
        )
      ]
    source = "bring a.tung shared\nlet selected:ℕ ^ shared~theorem\nlet allowed:ℕ ^ shared~visible\nlet computed ^ shared~computed"
    checked compiled = do
      program <- compileProjectWith compiled RootModule source Map.empty
      selected <- auditProof program "selected"
      allowed <- auditProof program "allowed"
      computed <- auditProof program "computed"
      pure
        ( [[(dependencySymbol, dependencyKind) | ProofDependency {..} <- auditDependencies audited] | audited <- [selected, allowed, computed]],
          verifyProof program True Nothing selected,
          verifyProof program True (Just ["shared~visible"]) allowed
        )
    expected =
      ( [[(SymbolId (SourceModule "b.tung") "hidden", AxiomDependency)], [(SymbolId (SourceModule "b.tung") "visible", AxiomDependency)], [(SymbolId (SourceModule "b.tung") "add", HostDependency "add_natural")]],
        Right (),
        Right ()
      )

-- a key changeth with its own text, an import's text, and the build, and a
-- module with a missing import hath none.
interfaceKeys :: Test
interfaceKeys =
  expectEq
    "an interface key followeth its sources and build"
    [True, True, True, True]
    [ changed (Map.insert "b.tung" "show let b ^ +2"),
      changed (Map.insert "a.tung" "bring b.tung show let a ^ b let c ^ a"),
      key "other" base /= key "build" base,
      Map.notMember "a.tung" (cacheKeys (Build "tung" "build") (Map.map sourceSnapshot (Map.delete "b.tung" base)))
    ]
  where
    base = Map.fromList [("a.tung", "bring b.tung show let a ^ b"), ("b.tung", "show let b ^ +1")]
    key build sources = Map.lookup "a.tung" (cacheKeys (Build "tung" build) (Map.map sourceSnapshot sources))
    changed edit = key "build" (edit base) /= key "build" base

-- an edited module, or a rebuilt compiler, overwriteth the module's file, and
-- another compiler hath its own.
interfaceFiles :: Test
interfaceFiles = withDirectory \root -> do
  let save build text = do
        let modules = Map.singleton "a.tung" (sourceSnapshot text)
            keys = cacheKeys build modules
        mapM_ (saveInterfaces root keys) (compileImports Map.empty modules ["a.tung"])
        pure (Map.keys <$> loadInterfaces root modules keys)
  loads <- sequence [save (Build "tung" "0") "show let a ^ +1", save (Build "tung" "0") "show let a ^ +2", save (Build "tung" "1") "show let a ^ +2", save (Build "other" "0") "show let a ^ +2"]
  loaded <- sequence loads
  files <- listDirectory root
  expectEq "each compiler keepeth one interface of a module" ([[], [], ["a.tung"], ["a.tung"]], 2) (loaded, length files)
