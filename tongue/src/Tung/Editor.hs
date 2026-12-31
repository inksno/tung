{-# LANGUAGE OverloadedStrings #-}

-- | the editor session: one persistent process that answereth json requests on
-- standard input, one per line, with one response line each. requests run
-- concurrently and may be cancelled; responses never interleave. messages are
-- utf-8 json lines, one complete message per line with embedded newlines and
-- control characters escaped. compiler and extension must share the protocol
-- version.
--
-- the session reuseth compiled imports by transitive interface key: an edited
-- import invalidateth its dependants only. it cacheth the last root result, an
-- import failure included, until the root text or imports change, and each
-- manifest's module roots until its text changeth, so a pinned checkout is not
-- verified per request. highlighting needeth no compilation.
--
-- - requests carry `protocol: 1`, `id`, document `version`, `command`, `name`,
--   `source`, and `texts`, which map open files' paths to their unsaved text;
--   a file document also carrieth `path`. the session resolveth the document's
--   brings by the command line's rules from `path`, or from its working
--   directory, reading `texts` before files. the client allocateth unique
--   increasing ids.
-- - a request with `path` also loadeth and saveth interfaces in that project's
--   `.tung/cache`.
-- - responses carry `protocol: 1`, the request's `id` and `version`, and a
--   `result` whose `kind` is `check`, `type`, `proof`, `format`, `highlight`,
--   or `error`: `check` returneth `diagnostics`, `type` `type`, `format`
--   `source`, and infrastructure errors `message`.
-- - `highlight` returneth one parse's `roles`, `[start, end, role,
--   modifiers]`; `tokens`, `[start, end, kind]`; `declarations`, each `let`,
--   `fast`, `type`, `class`, `bizen`, or `axiom` with its keyword's `start`,
--   `end`, `headerEnd` where the body beginneth, `shown`, and its last doc
--   comment as `doc`; `imports` with `path`, `alias`, and the path's `start`
--   and `end`; and `scopes`, `[start; end; scopeStart; scopeEnd]` for each
--   local binder: a slot is seen by the later slots and the body, a
--   declaration's header by the whole declaration, a block's let by the rest
--   of its block, and a row's pattern by its row. offsets are utf-16 and cover
--   broken regions too.
-- - `names` returneth `files`, the canonical file of each bring path the
--   document reacheth; `resolved`, `[start; end; module; name; type]` for each
--   written name checking resolved to a global, from every declaration that
--   checketh, even beside an error; and `visible`, `[written, module, name,
--   constructor]` for each name the module may write at top level, from its
--   own declarations and its imports' interfaces, without checking. `module`
--   is `<root>`, `<primitive>`, or a bring path. `type` is whether the
--   global's type, after its inputs, is a sort. elaboration recordeth a name
--   where it resolveth one, and speculative trials roll the record back.
-- - `proof` taketh `name` and optional `allowedAxioms`; without it the nearest
--   manifest decideth. it returneth `audit` (`name`, `type`, `dependencies`),
--   `verified`, `message`, and the cli `report`. a dependency hath a nominal
--   `symbol` (`module`, `name`), display `name`, `type`, and `kind` (`sorry`,
--   `axiom`, or `host`, with its catalogue key in `host`). checking errors
--   return `error`; an audit failing its policy still returneth its
--   dependencies with `verified: false`. clients never rebuild dependency
--   graphs from source, and the language server discardeth a result if the
--   root version or text, or the text of any module its names reached,
--   changeth meanwhile.
-- - diagnostics carry `kind` (`parse`, `type`, `goal`, or `unused`), optional import
--   `path`, utf-16 `start` and `end`, and `message`; an empty array is
--   success. goals are informational, with their context in the message, and a
--   failed check may return its error beside recoverable root goals. an
--   `unused` one spanneth a bring or a private name that the document never
--   useth, as `Tung.Source.Unused` decideth; a failed check hath none.
-- - locations come from source failures; an unlocated infrastructure failure
--   useth the start of its file, and no client parseth error prose for one.
-- - `cancel` nameth the target id; late replies to cancelled requests are
--   ignored, and a response line is never interrupted.
-- - a malformed request endeth the session. a malformed reply, unsupported
--   version, or mismatched live reply settleth every pending request as an
--   error and endeth it; the next request starteth a fresh session.
module Tung.Editor (editorSession) where

import Control.Concurrent (MVar, ThreadId, forkIO, killThread, modifyMVar, modifyMVar_, newEmptyMVar, newMVar, putMVar, takeMVar, withMVar)
import Control.Exception qualified as Exception
import Control.Monad (unless)
import Data.Aeson (FromJSON (..), Value, eitherDecodeStrict', encode, object, withObject, (.!=), (.:), (.:?), (.=))
import Data.ByteString.Char8 qualified as ByteString
import Data.ByteString.Lazy qualified as LazyByteString
import Data.Either (fromLeft, isRight)
import Data.Functor ((<&>))
import Data.Map.Strict qualified as Map
import System.Directory (getCurrentDirectory)
import System.FilePath ((</>))
import System.IO (hFlush, isEOF, stdout)
import Tung.Diagnostic (Diagnostic (..), failureDiagnostic, goalDiagnostics, proofReport, unusedDiagnostics)
import Tung.Format (formatSource)
import Tung.Highlight (DeclarationSummary (..), ImportSummary (..), SourceSyntax (..), sourceSyntaxSummary)
import Tung.Identity (ModuleId (..), SymbolId (..))
import Tung.Library (axiomPolicy, cacheDirectory, findManifest, resolveLibraryRoots)
import Tung.Project (Project (..), loadEditorProject)
import Tung.Source qualified as Source
import Tung.Token (SourceSpan (..))

-- the protocol version is independent of the document version, which
-- identifyeth the source snapshot being checked.
data EditorRequest = EditorRequest
  { requestId :: Int,
    requestVersion :: Int,
    requestCommand :: String,
    requestName :: String,
    requestSource :: String,
    -- unsaved texts of open files, by path; other modules are read from disk.
    requestTexts :: Map.Map FilePath String,
    requestPath :: Maybe FilePath,
    requestAllowedAxioms :: Maybe [String]
  }

instance FromJSON EditorRequest where
  parseJSON = withObject "editor request" \request -> do
    protocol <- request .: "protocol"
    unless (protocol == (1 :: Int)) (fail "unsupported editor protocol")
    EditorRequest
      <$> request .: "id"
      <*> request .: "version"
      <*> request .: "command"
      <*> request .:? "name" .!= ""
      <*> request .: "source"
      <*> request .:? "texts" .!= Map.empty
      <*> request .:? "path"
      <*> request .:? "allowedAxioms"

-- the root's result, its goals and resolved names, the names it may write, and
-- what it bringeth or declareth without use, which is empty when it faileth.
data CompilationReport = CompilationReport
  { reportResult :: Either Source.CompileFailure Source.SourceProgram,
    reportFound :: Source.Report,
    reportVisible :: [(String, SymbolId, Bool)],
    reportUnused :: [Source.Unused]
  }

-- the session keepeth checked modules by interface key, so editing one file
-- rechecketh only the modules that depend on it. a request that nameth its
-- file also loadeth and saveth interfaces in that project's disk cache. the
-- last root result is kept for a repeated request.
data SessionCache = SessionCache
  { cacheBuild :: Source.Build,
    cacheState :: MVar (Map.Map Source.Key Source.SourceProgram, Maybe ((String, Map.Map String String), CompilationReport)),
    -- module roots by manifest and its text, so a pinned checkout is
    -- verified again only after its manifest changeth.
    cacheRoots :: MVar (Map.Map (Maybe FilePath, Maybe ByteString.ByteString) [FilePath])
  }

editorSession :: IO ()
editorSession = do
  workers <- newMVar Map.empty
  outputLock <- newMVar ()
  build <- Source.compilerBuild
  state <- newMVar (Map.empty, Nothing)
  roots <- newMVar Map.empty
  sessionLoop (SessionCache build state roots) workers outputLock

sessionLoop :: SessionCache -> MVar (Map.Map Int ThreadId) -> MVar () -> IO ()
sessionLoop cache workers outputLock = go 0
  where
    go previousId = do
      eof <- isEOF
      unless eof do
        line <- ByteString.getLine
        request@EditorRequest {requestId, requestCommand} <- either (ioError . userError . ("invalid editor request: " ++)) pure (eitherDecodeStrict' line)
        unless (requestCommand == "cancel" || requestId > previousId) (ioError (userError "editor request ids must increase"))
        dispatchEditorRequest cache workers outputLock request
        go (if requestCommand == "cancel" then previousId else requestId)

dispatchEditorRequest :: SessionCache -> MVar (Map.Map Int ThreadId) -> MVar () -> EditorRequest -> IO ()
dispatchEditorRequest cache workers outputLock request@EditorRequest {..}
  | requestCommand == "cancel" = cancelEditorRequest workers outputLock requestId
  | otherwise = do
      gate <- newEmptyMVar
      thread <- forkIO $ do
        takeMVar gate
        run `Exception.finally` modifyMVar_ workers (pure . Map.delete requestId)
      modifyMVar_ workers (pure . Map.insert requestId thread)
      putMVar gate ()
  where
    run =
      (editorResponse cache request >>= sendEditorResponse outputLock requestId requestVersion)
        `Exception.catch` \exception ->
          case Exception.fromException exception of
            Just Exception.ThreadKilled -> pure ()
            _ -> sendEditorResponse outputLock requestId requestVersion (editorError ("checker session failed: " ++ Exception.displayException exception))

cancelEditorRequest :: MVar (Map.Map Int ThreadId) -> MVar () -> Int -> IO ()
cancelEditorRequest workers outputLock requestId =
  -- cancellation must not interrupt a response halfway through its json line.
  withMVar outputLock \_ -> do
    thread <- modifyMVar workers \running -> pure (Map.delete requestId running, Map.lookup requestId running)
    mapM_ killThread thread

-- tidying and highlighting read only the source. every other command
-- checketh it with the modules its brings reach, resolved as the command
-- line resolveth them.
editorResponse :: SessionCache -> EditorRequest -> IO Value
editorResponse cache request@EditorRequest {requestCommand, requestSource = source} =
  case requestCommand of
    "format" -> pure (either (editorError . ("tidy error: " ++)) (\formatted -> object ["kind" .= ("format" :: String), "source" .= formatted]) (formatSource source))
    "highlight" -> pure (syntaxResponse (sourceSyntaxSummary source))
    _ ->
      editorProject cache request >>= \case
        Left message -> pure (editorError ("project error: " ++ message))
        Right Project {projectModule, projectImports, projectImportPaths} -> projectResponse cache request (maybe RootModule SourceModule projectModule) projectImports projectImportPaths

-- a document's project: its brings, read through the unsaved texts. an
-- unresolved bring is left for checking to report at its span.
editorProject :: SessionCache -> EditorRequest -> IO (Either String Project)
editorProject cache EditorRequest {requestPath, requestTexts, requestSource} = do
  owner <- maybe ((</> "<untitled>.tung") <$> getCurrentDirectory) pure requestPath
  sessionRoots cache owner >>= \case
    Left message -> pure (Left message)
    Right roots -> loadEditorProject roots requestTexts owner requestSource

-- module roots are resolved again only when the manifest's text changeth.
sessionRoots :: SessionCache -> FilePath -> IO (Either String [FilePath])
sessionRoots SessionCache {cacheRoots} owner =
  findManifest owner >>= \case
    Left message -> pure (Left message)
    Right manifest -> do
      text <- traverse ByteString.readFile manifest
      modifyMVar cacheRoots \known -> case Map.lookup (manifest, text) known of
        Just roots -> pure (known, Right roots)
        Nothing -> resolveLibraryRoots owner <&> \resolved -> (either (const known) (\roots -> Map.insert (manifest, text) roots known) resolved, resolved)

projectResponse :: SessionCache -> EditorRequest -> ModuleId -> Map.Map String String -> Map.Map String FilePath -> IO Value
projectResponse cache EditorRequest {requestCommand, requestName, requestSource = source, requestPath, requestAllowedAxioms} root imports files =
  case requestCommand of
    "check" ->
      compilationReport cache requestPath root source imports <&> \CompilationReport {..} ->
        object ["kind" .= ("check" :: String), "diagnostics" .= (either (pure . failureDiagnostic source imports) (const []) reportResult ++ goalDiagnostics (Source.reportHoles reportFound) ++ unusedDiagnostics reportUnused)]
    -- each written name checking resolved to a global, by its span: the
    -- names of every declaration that checketh, even beside an error, and
    -- the file of each bring path.
    "names" ->
      compilationReport cache requestPath root source imports <&> \CompilationReport {reportFound, reportVisible} ->
        object
          [ "kind" .= ("names" :: String),
            "files" .= files,
            "resolved" .= [(spanStart span, spanEnd span, moduleLabel root owner, name, namesType) | (span, SymbolId owner name, namesType) <- Source.reportNames reportFound],
            "visible" .= [(written, moduleLabel root owner, name, constructor) | (written, SymbolId owner name, constructor) <- reportVisible]
          ]
    "type" ->
      compiled cache requestPath root source imports <&> \case
        Left failure -> editorError (diagnosticMessage (failureDiagnostic source imports failure))
        Right program -> either (editorError . ("type error: " ++)) (\ty -> object ["kind" .= ("type" :: String), "type" .= ty]) (Source.typeOfName program requestName)
    -- the editor's audit is always strict.
    "proof" ->
      compiled cache requestPath root source imports >>= \case
        Left failure -> pure (editorError (diagnosticMessage (failureDiagnostic source imports failure)))
        Right program -> do
          path <- maybe getCurrentDirectory pure requestPath
          policy <- axiomPolicy requestAllowedAxioms path
          pure $ either (editorError . ("name error: " ++)) (uncurry (proofResponse root)) (Source.auditVerified program True policy requestName)
    _ -> pure (editorError ("checker session failed: unknown command '" ++ requestCommand ++ "'"))

-- the parser's roles and the concrete tree's structure, from one parse.
syntaxResponse :: SourceSyntax -> Value
syntaxResponse SourceSyntax {..} =
  object
    [ "kind" .= ("highlight" :: String),
      "roles" .= syntaxRoles,
      "tokens" .= syntaxTokens,
      "declarations" .= [object ["kind" .= declarationKind, "start" .= declarationStart, "end" .= declarationEnd, "headerEnd" .= declarationHeaderEnd, "shown" .= declarationShown, "doc" .= declarationDoc] | DeclarationSummary {..} <- syntaxDeclarations],
      "imports" .= [object ["path" .= importPath, "alias" .= importAlias, "start" .= importStart, "end" .= importEnd] | ImportSummary {..} <- syntaxImports],
      "scopes" .= syntaxScopes
    ]

editorError :: String -> Value
editorError message = object ["kind" .= ("error" :: String), "message" .= message]

proofResponse :: ModuleId -> Source.ProofAudit -> Either String () -> Value
proofResponse root audit verified =
  object
    [ "kind" .= ("proof" :: String),
      "audit" .= object ["name" .= Source.auditName audit, "type" .= Source.auditType audit, "dependencies" .= map dependencyJSON (Source.auditDependencies audit)],
      "verified" .= isRight verified,
      "message" .= fromLeft "name ok" verified,
      "report" .= proofReport audit verified
    ]
  where
    dependencyJSON Source.ProofDependency {dependencySymbol = SymbolId owner name, dependencyName, dependencyType, dependencyKind} =
      object $
        [ "symbol" .= object ["module" .= moduleLabel root owner, "name" .= name],
          "name" .= dependencyName,
          "type" .= dependencyType
        ]
          ++ case dependencyKind of
            Source.SorryDependency -> ["kind" .= ("sorry" :: String)]
            Source.AxiomDependency -> ["kind" .= ("axiom" :: String)]
            Source.HostDependency key -> ["kind" .= ("host" :: String), "host" .= key]

-- a module's name for the editor, which nameth the open file's module `<root>`.
moduleLabel :: ModuleId -> ModuleId -> String
moduleLabel root = \case
  owner | owner == root -> "<root>"
  RootModule -> "<root>"
  SourceModule path -> path
  PrimitiveModule -> "<primitive>"

compiled :: SessionCache -> Maybe FilePath -> ModuleId -> String -> Map.Map String String -> IO (Either Source.CompileFailure Source.SourceProgram)
compiled cache path root source = fmap reportResult . compilationReport cache path root source

compilationReport :: SessionCache -> Maybe FilePath -> ModuleId -> String -> Map.Map String String -> IO CompilationReport
compilationReport SessionCache {cacheBuild, cacheState} path owner source imports = modifyMVar cacheState \previous@(memory, latest) ->
  case latest of
    Just (request, result) | request == (source, imports) -> pure (previous, result)
    _ -> do
      let snapshot = Source.sourceSnapshot source
          modules = Map.map Source.sourceSnapshot imports
          keys = Source.cacheKeys cacheBuild modules
          remembered = Map.mapMaybe (`Map.lookup` memory) keys
          kept reached = Map.fromList [(key, program) | (name, program) <- Map.toList reached, Just key <- [Map.lookup name keys]]
      directory <- traverse cacheDirectory path
      (available, imported) <- Source.compileImportsCached directory keys remembered modules (Source.snapshotImportPaths snapshot)
      case imported of
        Left failure ->
          let result = CompilationReport (Left failure) (Source.recoverSnapshotReport available owner snapshot modules) (Source.snapshotVisible available snapshot modules) []
           in pure ((kept available, Just ((source, imports), result)), result)
        Right reached -> do
          let compiledRoot = Source.compileSnapshot reached owner snapshot modules
              report =
                CompilationReport
                  { reportResult = fst <$> compiledRoot,
                    reportFound = either (const (Source.recoverSnapshotReport reached owner snapshot modules)) (\(program, _) -> Source.Report (reverse (Source.sourceHoles program)) (Source.sourceNames program)) compiledRoot,
                    reportVisible = Source.snapshotVisible reached snapshot modules,
                    reportUnused = either (const []) (uncurry (Source.unusedIn reached owner snapshot)) compiledRoot
                  }
          _ <- Exception.evaluate compiledRoot
          pure ((kept reached, Just ((source, imports), report)), report)

sendEditorResponse :: MVar () -> Int -> Int -> Value -> IO ()
sendEditorResponse outputLock requestId version output = do
  let response = encode (object ["protocol" .= (1 :: Int), "id" .= requestId, "version" .= version, "result" .= output])
  _ <- Exception.evaluate (LazyByteString.length response)
  withMVar outputLock \_ -> do
    LazyByteString.hPut stdout response
    putChar '\n'
    hFlush stdout
