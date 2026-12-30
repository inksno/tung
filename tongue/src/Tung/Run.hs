{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE ViewPatterns #-}

-- | the runner. checked core terms are evaluated with types and universe levels
-- erased; effects are inert values until 'runMain' executeth them through a
-- replaceable host interface.
--
-- normalisation keepeth universes and dependent terms for conversion; the
-- runner keepeth types only as kernel values, `RKernel`, and implementeth the
-- evaluation rules of `tongue/language.md` with haskell thunks shared by
-- delayed arguments, lets, globals, fields, eliminator methods, and recursive
-- hypotheses. each definition and each eliminator's rule is `compiled` once to
-- closures over the environment. a failure is an `RFailure` value that faileth when inspected.
-- `settled` computeth a value fully where the language requireth it, and
-- `execute` keepeth bind and `fast` unfoldings in tail position. a fixpoint's
-- global entry nameth itself through the lazy table of globals; a full
-- application of it is a `DFast` effect, so its body unfoldeth only when
-- performed.
--
-- a `Machine` paireth that table, whose entries take the universe levels of
-- each use, with the kernel's normaliser: types and the cubical forms are
-- evaluated by `kernel`, and `toKernel` and `fromKernel` carry values across
-- as the runner rule in `tongue/dependent.md` saith, so the runner hath no
-- cubical rules of its own. effects reach the host only through `HostIO`:
-- `ioHost` is the process host and useth `Tung.Web` for servers, and tests use
-- the simulated host in `Test.Support`. `runYield` validateth its `Inferred`
-- judgement with the kernel before erasure; `runMain` and validation share one
-- checked-main lookup.
module Tung.Run
  ( HostIO (..),
    Runtime,
    Web.Request (..),
    Web.Response (..),
    Web.parseHead,
    Web.serve,
    ioHost,
    runMain,
    requireMain,
    checkMain,
    runYield,
    renderRuntime,
  )
where

import Control.Concurrent (forkIO, killThread, threadDelay)
import Control.Concurrent.MVar (newEmptyMVar, readMVar, tryPutMVar)
import Control.DeepSeq (rnf)
import Control.Exception (IOException, SomeException, displayException, try)
import Control.Monad (foldM, unless, void, when, (>=>))
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import Data.Bifunctor (first)
import Data.IORef (atomicModifyIORef', newIORef, readIORef)
import Data.List (intercalate)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing)
import Data.Text qualified as Text
import Data.Text.IO qualified as TextIO
import Data.Time.Clock.POSIX (getPOSIXTime)
import GHC.Float (castDoubleToWord64)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.IO (hFlush, isEOF, stdout)
import System.Process (readProcessWithExitCode)
import System.Timeout (timeout)
import Tung.Core.Check qualified as K
import Tung.Core.Host (matchMain)
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (constructedLiteral, literalConstructor, literalType, literalTypeNames, literalValue, renderLiteral, valueLiteral)
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..), lastQualifiedSegment, shownFields)
import Tung.Primitive
  ( HostBinding (..),
    HostSignature (HostSignature, hostVariables),
    HostValue (..),
    consConstructorId,
    emptyConstructorId,
    findForeignBinding,
    hostConstructor,
    integerNegativeId,
    integerPositiveId,
    leftConstructorId,
    naturalSuccessorId,
    noneConstructorId,
    onlyConstructorId,
    processResultConstructorId,
    productConstructorId,
    pureOperation,
    requestConstructorId,
    responseConstructorId,
    rightConstructorId,
    someConstructorId,
    tableConstructorId,
  )
import Tung.Primitive qualified as Primitive
import Tung.Source (SourceProgram, sourceEnvironment, sourceGlobal)
import Tung.Web qualified as Web

-- the trusted operations an effect may perform. a failed console operation endeth
-- the run; other failures reach the program's failure continuation. tests
-- supply a simulated host.
data HostIO m = HostIO
  { hostWrite :: String -> m (Either String ()),
    hostRead :: m (Either String String),
    hostReadFile :: FilePath -> m (Either String String),
    hostWriteFile :: FilePath -> String -> m (Either String ()),
    hostAppendFile :: FilePath -> String -> m (Either String ()),
    -- a float in [0, 1).
    hostRandom :: m Double,
    -- whole seconds since the unix epoch.
    hostUnixTime :: m Integer,
    hostArguments :: m [String],
    hostEnvironment :: String -> m (Maybe String),
    -- status, standard output, and standard error.
    hostRunProcess :: String -> [String] -> m (Either String (Integer, String, String)),
    -- a task runneth its action, possibly concurrently, under a fresh handle.
    hostFork :: m (Either String Runtime) -> m Int,
    hostWait :: Int -> m (Either String Runtime),
    -- milliseconds; nothing when the task hath not finished in time.
    hostWaitFor :: Int -> Integer -> m (Maybe (Either String Runtime)),
    hostCancel :: Int -> m (),
    hostSleep :: Integer -> m (),
    -- serve until the transport faileth, as left, or a response stopth it, as right.
    hostServe :: forall stop. Integer -> (Web.Request -> m (Either stop Web.Response)) -> m (Either String stop)
  }

-- the process host. tasks run on threads; a cancelled task faileth.
ioHost :: [String] -> IO (HostIO IO)
ioHost arguments = do
  tasks <- newIORef (0 :: Int, Map.empty)
  let task handle = Map.lookup handle . snd <$> readIORef tasks
  pure
    HostIO
      { hostWrite = \text -> Right <$> (putStr text >> hFlush stdout),
        hostRead = do
          hFlush stdout
          ended <- isEOF
          if ended then pure (Left "end of input") else Right <$> getLine,
        hostReadFile = io . fmap Text.unpack . TextIO.readFile,
        hostWriteFile = \path text -> io (TextIO.writeFile path (Text.pack text)),
        hostAppendFile = \path text -> io (TextIO.appendFile path (Text.pack text)),
        hostRandom = (\time -> realToFrac (time - fromInteger (floor time))) <$> getPOSIXTime,
        hostUnixTime = floor <$> getPOSIXTime,
        hostArguments = pure arguments,
        hostEnvironment = lookupEnv,
        hostRunProcess = \command inputs ->
          fmap (\(status, output, errors) -> (case status of ExitSuccess -> 0; ExitFailure code -> toInteger code, output, errors))
            <$> io (readProcessWithExitCode command inputs ""),
        hostFork = \action -> do
          result <- newEmptyMVar
          thread <- forkIO (try action >>= void . tryPutMVar result . either (Left . displayException @SomeException) id)
          atomicModifyIORef' tasks \(next, table) -> ((next + 1, Map.insert next (result, thread) table), next),
        hostWait = task >=> maybe (pure (Left "unknown task")) (readMVar . fst),
        hostWaitFor = \handle milliseconds ->
          task handle >>= maybe (pure (Just (Left "unknown task"))) (timeout (microseconds milliseconds) . readMVar . fst),
        hostCancel =
          task >=> mapM_ \(result, thread) -> do
            killThread thread
            void (tryPutMVar result (Left "task cancelled")),
        hostSleep = threadDelay . microseconds,
        hostServe = \port respond ->
          if port < 1 || port > 65535
            then pure (Left "web port must be between 1 and 65535")
            else first displayException <$> try @IOException (Web.serve port respond)
      }
  where
    microseconds milliseconds = fromInteger (max 0 (min (toInteger (maxBound :: Int) `div` 1000) milliseconds)) * 1000
    io :: IO a -> IO (Either String a)
    io = fmap (first displayException) . try @IOException

data Runtime
  = RFunction (Runtime -> Either String Runtime)
  | -- a path, a function of an interval point.
    RPath (Runtime -> Either String Runtime)
  | RConstructor SymbolId [Runtime]
  | RLiteral HostLiteral
  | RErased
  | -- a failed computation, such as `sorry`, standeth
    -- unused until something inspecteth it.
    RFailure String
  | REffect Effect
  | RTask Int
  | -- a value that the kernel computeth: a type, an interval point, or a
    -- formal form, such as a formal coercion in an indexed family.
    RKernel N.Value

-- an effect describeth an action. building or composing one performeth nothing.
data Effect
  = DPure Runtime
  | DBind Runtime Runtime
  | -- a `fast` call, unfolded only when performed.
    DFast (Either String Runtime)
  | -- a catalogue effect with its explicit inputs.
    DHost String [Runtime]

-- execution stopth on a failure or an `exit`.
data Stop = Failure String | Exit Integer

type Execution m = ExceptT Stop m

-- a runnable program defineth `main: 𝟙 effect`.
requireMain :: SourceProgram -> Either String ()
requireMain = void . checkedMain "a runnable file"

-- a checked file may be a module without `main`; a `main` it defineth must
-- be runnable.
checkMain :: SourceProgram -> Either String ()
checkMain program = when (isJust (sourceGlobal program "main")) (requireMain program)

-- validation and execution share the same checked entry point.
checkedMain :: String -> SourceProgram -> Either String (Globals, SymbolId)
checkedMain caller program = do
  let K.Environment globals = sourceEnvironment program
  name <- maybe (Left (caller ++ " requireth a top-level main")) pure (sourceGlobal program "main")
  Definition {definitionType, definitionBody} <- maybe (Left "main is not a checked definition") pure (Map.lookup name globals)
  case definitionBody of
    Transparent _ -> pure ()
    Fixpoint _ _ -> pure ()
    _ -> Left "main must be a let or fast definition"
  matchMain globals definitionType
  pure (globals, name)

-- main must have a unit effect type. a normal end hath exit status 0.
runMain :: (Monad m) => HostIO m -> SourceProgram -> Either String (m (Either String Integer))
runMain host program = do
  (globals, name) <- checkedMain "program" program
  value <- maybe (Left "main is missing") ($ []) (Lazy.lookup name (machineTable (runtimeMachine globals)))
  pure do
    outcome <- runExceptT (execute host value)
    pure case outcome of
      Right _ -> Right 0
      Left (Exit status) -> Right status
      Left (Failure message) -> Left message

-- a yielded judgement is validated before erasure. a yielded effect is
-- performed, as at a repl prompt.
runYield :: (Monad m) => HostIO m -> SourceProgram -> K.Inferred -> m (Either String Runtime)
runYield host program inferred = do
  let environment@(K.Environment globals) = sourceEnvironment program
  case K.validate environment inferred >> evaluate (runtimeMachine globals) [] (K.inferredTerm inferred) of
    Left message -> pure (Left message)
    Right value@(REffect _) -> executionOutcome "exited with status " <$> runExceptT (execute host value)
    Right value -> pure (settled value)

executionOutcome :: String -> Either Stop a -> Either String a
executionOutcome exitPrefix = \case
  Right result -> Right result
  Left (Failure message) -> Left message
  Left (Exit status) -> Left (exitPrefix ++ show status)

-- haskell shareth each delayed computation. a failed one keepeth its failure
-- until inspected, just as an unused argument keepeth its value unevaluated.
delayed :: Either String Runtime -> Runtime
delayed = either RFailure id

inspected :: Runtime -> Either String Runtime
inspected = \case
  RFailure message -> Left message
  value -> Right value

-- observations compute data fully; closures and inert effects stay opaque.
settled :: Runtime -> Either String Runtime
settled =
  inspected >=> \case
    RConstructor name values -> RConstructor name <$> traverse settled values
    RLiteral literal -> rnf literal `seq` pure (RLiteral literal)
    value -> pure value

-- values print as the ordinary evaluator printeth them. erased inputs, such as
-- implicit constructor fields, are not shown.
renderRuntime :: Runtime -> String
renderRuntime = \case
  RLiteral literal -> renderLiteral literal
  RConstructor name values
    | Just fields <- shownFields name ->
        "comatch {" ++ intercalate ", " [field ++ " ^ " ++ renderRuntime value | (field, value) <- zip fields (drop (length values - length fields) values), not (erased value)] ++ "}"
  RConstructor name values -> case filter (not . erased) values of
    [] -> constructorName name
    shown -> "(" ++ unwords (map renderRuntime shown) ++ " " ++ constructorName name ++ ")"
  RFunction _ -> "<function>"
  RPath _ -> "<path>"
  RErased -> "<erased>"
  RFailure _ -> "<failure>"
  REffect _ -> "<effect>"
  RTask _ -> "<task>"
  RKernel _ -> "<value>"
  where
    erased = \case
      RErased -> True
      RKernel value -> kind value
      _ -> False
    kind = \case
      N.VSort _ -> True
      N.VPi {} -> True
      N.VInterval -> True
      N.VIntervalValue _ -> True
      N.VPath {} -> True
      N.VGlue {} -> True
      N.VConstant {} -> True
      _ -> False
    constructorName = lastQualifiedSegment . symbolName

execute :: (Monad m) => HostIO m -> Runtime -> Execution m Runtime
execute host = \case
  REffect effect -> case effect of
    -- producers compute data fully, including literal payloads, before a
    -- continuation receiveth it. bind stayeth in tail position, so a
    -- loop retaineth neither pending arithmetic nor return frames.
    DPure value -> runtime (settled value)
    DBind action continuation -> execute host action >>= runtime . apply continuation >>= execute host
    DFast unfolded -> runtime unfolded >>= execute host
    DHost key arguments -> do
      inputs <- runtime (traverse settled arguments)
      perform host key inputs >>= runtime . settled
  RFailure message -> throwE (Failure message)
  _ -> throwE (Failure "runtime value is not an effect")

-- each case followeth the catalogue type of its key. a fallible effect returneth
-- an option or `string ∨ A`, as in the ordinary runner.
perform :: (Monad m) => HostIO m -> String -> [Runtime] -> Execution m Runtime
perform host key arguments = case (key, arguments) of
  ("write", [text -> Just value]) -> lift (hostWrite host value) >>= runtime >> pure only
  ("read", []) -> option . fmap textValue . rightToMaybe <$> lift (hostRead host)
  ("random", []) -> RLiteral . FloatBits . castDoubleToWord64 <$> lift (hostRandom host)
  ("unix_time", []) -> RLiteral . IntegerValue <$> lift (hostUnixTime host)
  ("sleep", [natural -> Just milliseconds]) -> lift (hostSleep host milliseconds) >> pure only
  ("fork", [action]) -> RTask <$> lift (hostFork host (executionOutcome "task exited with status " <$> runExceptT (execute host action)))
  -- a failed or cancelled task hath no result.
  ("wait", [RTask handle]) -> option . rightToMaybe <$> lift (hostWait host handle)
  ("wait_for", [RTask handle, natural -> Just milliseconds]) -> option . (>>= rightToMaybe) <$> lift (hostWaitFor host handle milliseconds)
  ("cancel", [RTask handle]) -> lift (hostCancel host handle) >> pure only
  ("read_file", [text -> Just path]) -> outcome textValue <$> lift (hostReadFile host path)
  ("write_file", [text -> Just path, text -> Just value]) -> outcome (const only) <$> lift (hostWriteFile host path value)
  ("append_file", [text -> Just path, text -> Just value]) -> outcome (const only) <$> lift (hostAppendFile host path value)
  ("arguments", []) -> list . map textValue <$> lift (hostArguments host)
  ("environment", [text -> Just name]) -> option . fmap textValue <$> lift (hostEnvironment host name)
  ("exit", [natural -> Just status]) -> throwE (Exit status)
  ("run_process", [text -> Just command, inputs]) -> do
    texts <- runtime (maybe (Left "process arguments must be string") Right (listed inputs >>= traverse text))
    outcome (\(status, output, errors) -> RConstructor processResultConstructorId [RLiteral (IntegerValue status), textValue output, textValue errors])
      <$> lift (hostRunProcess host command texts)
  -- serving endeth with a message when the transport or a handler faileth.
  ("serve", [natural -> Just port, handler]) ->
    lift (hostServe host port (runExceptT . respond)) >>= \case
      Left message -> pure (textValue message)
      Right (Failure message) -> pure (textValue message)
      Right stop -> throwE stop
    where
      respond request = runtime (apply handler (requestValue request)) >>= execute host >>= runtime . responseOf
  _ -> throwE (Failure ("invalid runtime host call '" ++ key ++ "'"))
  where
    rightToMaybe = either (const Nothing) Just
    outcome success = either (\message -> RConstructor leftConstructorId [textValue message]) (\value -> RConstructor rightConstructorId [success value])

runtime :: (Monad m) => Either String a -> Execution m a
runtime = either (throwE . Failure) pure

text :: Runtime -> Maybe String
text = \case
  RLiteral (TextValue value) -> Just value
  _ -> Nothing

natural :: Runtime -> Maybe Integer
natural = \case
  RLiteral (NaturalValue value) -> Just (toInteger value)
  _ -> Nothing

textValue :: String -> Runtime
textValue = RLiteral . TextValue

only :: Runtime
only = RConstructor onlyConstructorId []

option :: Maybe Runtime -> Runtime
option = maybe (RConstructor noneConstructorId []) (RConstructor someConstructorId . pure)

list :: [Runtime] -> Runtime
list = foldr (\value rest -> RConstructor consConstructorId [value, rest]) (RConstructor emptyConstructorId [])

listed :: Runtime -> Maybe [Runtime]
listed = \case
  RConstructor constructor []
    | constructor == emptyConstructorId -> Just []
  RConstructor constructor [value, rest]
    | constructor == consConstructorId -> (value :) <$> listed rest
  _ -> Nothing

pair :: Runtime -> Runtime -> Runtime
pair left right = RConstructor productConstructorId [left, right]

-- headers cross the boundary as a text table of pairs.
headerTable :: [(Text.Text, Text.Text)] -> Runtime
headerTable headers = RConstructor tableConstructorId [list [pair (textValue (Text.unpack name)) (textValue (Text.unpack value)) | (name, value) <- headers]]

requestValue :: Web.Request -> Runtime
requestValue Web.Request {..} =
  RConstructor
    requestConstructorId
    [ textValue (Text.unpack requestMethod),
      textValue (Text.unpack requestTarget),
      headerTable requestHeaders,
      textValue (Text.unpack requestBody)
    ]

responseOf :: Runtime -> Either String Web.Response
responseOf = \case
  RConstructor constructor [natural -> Just status, RConstructor table [rows], text -> Just body]
    | constructor == responseConstructorId,
      table == tableConstructorId -> do
        pairs <- maybe (Left "web response containeth a non-string header") pure do
          entries <- listed rows
          traverse (\case RConstructor product [text -> Just name, text -> Just value] | product == productConstructorId -> Just (Text.pack name, Text.pack value); _ -> Nothing) entries
        unless (all (\(name, value) -> Web.validHeaderName name && Web.validHeaderValue value) pairs) (Left "invalid response header")
        pure (Web.Response status pairs (Text.pack body))
  _ -> Left "web handler returned an invalid response"

-- pure host values cross by the catalogue's shared shape.
toHostValue :: Runtime -> Maybe HostValue
toHostValue = \case
  RLiteral literal -> Just (literalValue literal)
  value -> HostList <$> (listed value >>= traverse toHostValue)

fromHostValue :: HostValue -> Runtime
fromHostValue value
  | Just literal <- valueLiteral value = RLiteral literal
  | Just (constructor, fields) <- hostConstructor value = RConstructor constructor (map fromHostValue fields)
  | otherwise = RErased

-- the runner's table of globals, and the kernel's normaliser for what the
-- runner cannot compute alone: types, which coercion and composition read,
-- and the cubical operations that compute by them.
data Machine = Machine
  { -- each entry taketh the universe levels that its use nameth.
    machineTable :: Lazy.Map SymbolId ([Level] -> Either String Runtime),
    machineKernel :: N.Normaliser
  }

-- this lazy table evaluateth each global at most once. a fixpoint's body
-- may name its own entry, so a call of it is an effect that unfoldeth the body
-- when performed. its inputs are then evaluated to their outer form, so a
-- loop's accumulator holdeth no chain of pending computations, and a
-- self-call outside any bind loopeth only when performed.
runtimeMachine :: Globals -> Machine
runtimeMachine globals = machine
  where
    machine = Machine (Lazy.mapWithKey global globals) (N.closed globals)
    shared = const
    global name Definition {definitionBody} = case definitionBody of
      Transparent term -> shared (evaluate machine [] term)
      EliminationTarget _ term -> shared (evaluate machine [] term)
      Fixpoint arity term ->
        let body = evaluate machine [] term
         in shared (curried arity \inputs -> pure (REffect (DFast (body >>= \function -> traverse inspected inputs >>= foldM apply function))))
      TypeConstructor _ -> kernelGlobal name
      -- number constructors work on literals.
      DataConstructor _ _
        | Just literal <- constructedLiteral name [] -> shared (pure (RLiteral literal))
        | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] ->
            shared (pure (RFunction (inspected >=> \case RLiteral field | Just literal <- constructedLiteral name [field] -> pure (RLiteral literal); _ -> Left "a number constructor of a non-literal")))
      DataConstructor _ _
        -- a path constructor is the kernel's, which taketh it to its ends.
        | isJust (pathEnds globals name) -> kernelGlobal name
        | otherwise -> shared do
            (parameters, fields) <- maybe (Left "invalid runtime constructor metadata") Right (constructorInfo globals name)
            curried (parameters + length fields) (pure . RConstructor name . drop parameters)
      Eliminator family -> eliminator name family
      Host key _ | key `elem` Primitive.opaqueTypeFamilyNames ++ literalTypeNames -> kernelGlobal name
      Host "sorry" _ -> shared (pure (RFunction \_ -> pure (RFailure "reached sorry")))
      Assumption -> shared (pure (RFailure ("reached axiom '" ++ symbolName name ++ "'")))
      Host "literal_case" _ -> shared $ curried 6 \case
        [_, _, actual, expected, yes, no] ->
          traverse inspected [actual, expected] >>= \case
            [RLiteral actual, RLiteral expected] -> inspected (if actual == expected then yes else no)
            _ -> Left "invalid runtime literal case"
        _ -> Left "invalid runtime literal case"
      Host key _ -> shared (host key)
    kernelGlobal name levels = pure (RKernel (N.VNeutral (N.NGlobal name levels)))
    -- both evaluators execute the same checked constructor rule. runtime
    -- constructors have already discarded their original uniform parameters.
    -- a formal form, which no runtime constructor is, the kernel eliminateth.
    eliminator name family = case eliminatorCounts globals family of
      Left message -> shared (Left message)
      Right (info, prefixSize, total) ->
        let rules = Lazy.fromList [(constructorName, (length fields, compiled machine rule)) | (constructorName, _) <- inductiveConstructorInfo info, Just (fields, rule) <- [constructorRule globals family info constructorName]]
         in \levels -> curried total \arguments -> do
              let (prefix, rest) = splitAt prefixSize arguments
              scrutinee <- case drop (total - prefixSize - 1) rest of
                [value] -> inspected value
                _ -> Left "invalid runtime induction arguments"
              case literalView scrutinee of
                RConstructor constructorName values
                  | Just (count, rule) <- Lazy.lookup constructorName rules,
                    count == length values ->
                      runCode rule (reverse (prefix ++ values))
                RKernel _ -> foldM (kernelApply machine Explicit) (RKernel (N.VNeutral (N.NGlobal name levels))) arguments
                RFailure message -> Left message
                _ -> Left ("induction " ++ show name ++ " received a non-constructor")
    literalView = \case
      RLiteral literal | Just (constructor, fields) <- literalConstructor literal -> RConstructor constructor (map RLiteral fields)
      value -> value
    -- type inputs arrive erased before the explicit inputs.
    host key = do
      binding@HostBinding {hostSignature = HostSignature {hostVariables}} <- maybe (Left ("unknown host key '" ++ key ++ "'")) pure (findForeignBinding key)
      curried (length hostVariables + Primitive.hostArity binding) \inputs -> do
        let arguments = drop (length hostVariables) inputs
        case (pureOperation key, key, arguments) of
          (Just (_, operation), _, _) -> do
            values <- traverse settled arguments
            maybe (Left ("invalid runtime host call '" ++ key ++ "'")) (pure . fromHostValue) (traverse toHostValue values >>= operation)
          (_, "effect_unit", [value]) -> pure (REffect (DPure value))
          (_, "effect_bind", [action, continuation]) -> pure (REffect (DBind action continuation))
          _ -> pure (REffect (DHost key arguments))

-- inputs arrive in order; the body receiveth them once all are present.
curried :: Int -> ([Runtime] -> Either String Runtime) -> Either String Runtime
curried arity body = go arity []
  where
    go 0 arguments = body (reverse arguments)
    go remaining arguments = pure (RFunction \argument -> go (remaining - 1) (argument : arguments))

-- a term compiled once to a function of its environment, so that running it
-- again neither walketh the term nor looketh a global up. the box keepeth
-- haskell from joining the two stages and compiling at each run.
data Code = Code {runCode :: [Runtime] -> Either String Runtime}

evaluate :: Machine -> [Runtime] -> Term -> Either String Runtime
evaluate machine environment term = runCode (compiled machine term) environment

compiled :: Machine -> Term -> Code
compiled machine = go
  where
    go term = case term of
      Local index -> Code \environment -> local index environment
      Global name levels ->
        let found = maybe (Left "unknown runtime global") ($ levels) (Lazy.lookup name (machineTable machine))
         in Code (const found)
      Lambda _ _ body ->
        let inner = go body
         in Code \environment -> pure (RFunction \argument -> runCode inner (argument : environment))
      Apply plicity function argument ->
        let called = go function
            given = argumentOf argument
         in Code \environment ->
              runCode called environment >>= \case
                value@(RKernel _) -> kernelApply machine plicity value (given environment)
                value -> apply value (given environment)
      Let _ value body ->
        let bound = argumentOf value
            inner = go body
         in Code \environment -> runCode inner (bound environment : environment)
      Meta {} -> Code (const (Left "runtime term containeth an inference hole"))
      Literal _ value ->
        let literal = pure (RLiteral value)
         in Code (const literal)
      Field index value ->
        let record = go value
         in Code \environment ->
              runCode record environment >>= inspected >>= \case
                RConstructor _ fields | field : _ <- drop index fields -> inspected field
                kernelValue@(RKernel _) -> kernel machine [kernelValue] (Field index (Local 0))
                _ -> Left "runtime field of a non-constructor"
      PathLambda body ->
        let inner = go body
         in Code \environment -> pure (RPath \argument -> runCode inner (argument : environment))
      -- a path at an end is that end of its type, whatever the path. a program
      -- reacheth only the ends, since its interval values are points; a
      -- variable cometh only from the kernel, which computeth a path there.
      PathApply path at left right ->
        let point = go at
            line = go path
            first' = go left
            last' = go right
         in Code \environment ->
              runCode point environment >>= inspected >>= \case
                RKernel (N.VIntervalValue I.Zero) -> runCode first' environment
                RKernel (N.VIntervalValue I.One) -> runCode last' environment
                place ->
                  runCode line environment >>= \case
                    RKernel _ -> kernel machine environment term
                    path' -> apply path' place
      -- types, interval points, coercion, composition, and glue compute in the
      -- kernel, which keepeth the types that the runner would erase.
      _ -> Code \environment -> kernel machine environment term
    -- an argument is computed when first inspected; a local is already so.
    argumentOf = \case
      Local index -> either RFailure id . local index
      term -> let code = go term in \environment -> delayed (runCode code environment)
    local index environment = case drop index environment of
      value : _ -> pure value
      [] -> Left "unbound runtime local"

apply :: Runtime -> Runtime -> Either String Runtime
apply function argument = case function of
  RFunction body -> body argument
  RPath body -> body argument
  RErased -> pure RErased
  RFailure message -> Left message
  _ -> Left "runtime application of a non-function"

-- a term evaluated by the kernel, its environment carried across.
kernel :: Machine -> [Runtime] -> Term -> Either String Runtime
kernel machine environment term = N.evaluateWith (machineKernel machine) (map (toKernel machine) environment) term >>= fromKernel machine

kernelApply :: Machine -> Plicity -> Runtime -> Runtime -> Either String Runtime
kernelApply machine plicity function argument = N.applyValueWith (machineKernel machine) plicity (toKernel machine function) (toKernel machine argument) >>= fromKernel machine

-- a runtime value as the kernel holdeth it. a constructor's discarded
-- parameters return as placeholders, since the kernel's rules read a
-- family's parameters from its type; a function is a native closure that
-- the kernel may apply with either plicity. an effect, a task, or a
-- failure is held as a constant that no global nameth, which standeth
-- inert, as `sorry` doth, and is a failure when it returneth.
toKernel :: Machine -> Runtime -> N.Value
toKernel machine = \case
  RLiteral literal -> N.VLiteral (literalType literal) literal
  RConstructor name fields
    | Just (parameters, types) <- constructorInfo (N.normalGlobals (machineKernel machine)) name ->
        N.VNeutral (N.applyNeutral (N.NGlobal name []) (replicate parameters (Implicit, placeholder) ++ zip [plicity | (plicity, _, _) <- types] (map (toKernel machine) fields)))
  RFunction function -> N.VLambda Explicit placeholder (native function)
  RPath path -> N.VPathLambda (native path)
  RKernel value -> value
  RFailure message -> unheld message
  RConstructor name _ -> unheld ("the constructor '" ++ symbolName name ++ "' entered a type's computation without its metadata")
  RErased -> unheld "an erased value entered a type's computation"
  REffect _ -> unheld "an effect entered a type's computation"
  RTask _ -> unheld "a task entered a type's computation"
  where
    placeholder = N.VSort LZero
    native function = N.Native (N.Line \_ argument -> toKernel machine <$> (fromKernel machine argument >>= function))

unheld :: String -> N.Value
unheld message = N.VNeutral (N.NGlobal (SymbolId RootModule message) [])

-- a kernel value as the runner holdeth it. a constructor, a fixpoint, or a
-- host operation that the kernel leaveth applied is run by the runner's own
-- entry; a type or a formal form stayeth the kernel's.
fromKernel :: Machine -> N.Value -> Either String Runtime
fromKernel machine value =
  N.forceWith normaliser value >>= \case
    N.VLiteral _ literal -> pure (RLiteral literal)
    N.VLambda _ _ closure -> pure (RFunction (across closure))
    N.VPathLambda closure -> pure (RPath (across closure))
    -- a program's interval values are points, so a composition's faces
    -- are each true or false. a formal composition with no case left is
    -- observed as its base, which its filler joineth to it.
    N.VNeutral (N.NCompose _ _ _ [] base) -> fromKernel machine base
    N.VConstant name levels arguments
      | Just Definition {definitionBody} <- Map.lookup name (N.normalGlobals normaliser),
        runnable name definitionBody,
        Just entry <- Lazy.lookup name (machineTable machine) -> do
          function <- entry levels
          foldM (\applied (_, argument) -> apply applied (delayed (fromKernel machine argument))) function arguments
    N.VConstant name _ _
      | Map.notMember name (N.normalGlobals normaliser) ->
          pure (RFailure (symbolName name))
    forced -> pure (RKernel forced)
  where
    normaliser = machineKernel machine
    across closure argument = N.instantiateWith normaliser closure (toKernel machine argument) >>= fromKernel machine
    runnable name = \case
      DataConstructor {} -> isNothing (pathEnds (N.normalGlobals normaliser) name)
      Fixpoint {} -> True
      Host key _ -> key == "sorry" || isJust (findForeignBinding key)
      Assumption -> True
      _ -> False
