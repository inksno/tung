{-# LANGUAGE BangPatterns #-}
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
-- closures, each keeping only the locals it useth. types, dictionaries, and
-- other implicit inputs that name no local are computed once where they stand,
-- and an eliminator given all its inputs is a choice of one method's body. a
-- failure is an `RFailure` value that faileth when inspected.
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
import Control.Monad (join, unless, void, when, (>=>))
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import Data.Bifunctor (first)
import Data.IORef (atomicModifyIORef', newIORef, readIORef)
import Data.IntSet qualified as IntSet
import Data.List (elemIndex, intercalate)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing, listToMaybe)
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
  = -- a function with the number of inputs it taketh at once.
    RFunction Int ([Runtime] -> Runtime)
  | -- a path, a function of an interval point.
    RPath (Runtime -> Runtime)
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
    DFast Runtime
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
  value <- maybe (Left "main is missing") (Right . ($ [])) (Lazy.lookup name (machineTable (runtimeMachine globals)))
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
  case evaluate (runtimeMachine globals) (K.inferredTerm inferred) <$ K.validate environment inferred of
    Left message -> pure (Left message)
    Right value@(REffect _) -> executionOutcome "exited with status " <$> runExceptT (execute host value)
    Right value -> pure (settled value)

executionOutcome :: String -> Either Stop a -> Either String a
executionOutcome exitPrefix = \case
  Right result -> Right result
  Left (Failure message) -> Left message
  Left (Exit status) -> Left (exitPrefix ++ show status)

-- a computation faileth only where its value is inspected, just as an unused
-- argument stayeth unevaluated.
inspecting :: Runtime -> (Runtime -> Runtime) -> Runtime
inspecting value continue = case value of
  RFailure _ -> value
  _ -> continue value

-- observations compute data fully; closures and inert effects stay opaque.
settled :: Runtime -> Either String Runtime
settled =
  \case
    RFailure message -> Left message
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
  RFunction _ _ -> "<function>"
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
    DBind action continuation -> execute host action >>= execute host . apply continuation . pure
    DFast unfolded -> execute host unfolded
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
      respond request = execute host (apply handler [requestValue request]) >>= runtime . responseOf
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
    machineTable :: Lazy.Map SymbolId ([Level] -> Runtime),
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
      Transparent term -> shared (evaluate machine term)
      EliminationTarget _ term -> shared (evaluate machine term)
      Fixpoint arity term ->
        let body = evaluate machine term
         in shared (function arity \inputs -> REffect (DFast (foldr (\input -> inspecting input . const) (apply body inputs) inputs)))
      TypeConstructor _ -> kernelGlobal name
      -- number constructors work on literals.
      DataConstructor _ _
        | Just literal <- constructedLiteral name [] -> shared (RLiteral literal)
        | name `elem` [naturalSuccessorId, integerPositiveId, integerNegativeId] ->
            shared . unary $ \field -> inspecting field \case
              RLiteral number | Just literal <- constructedLiteral name [number] -> RLiteral literal
              _ -> RFailure "a number constructor of a non-literal"
      DataConstructor _ _
        -- a path constructor is the kernel's, which taketh it to its ends.
        | isJust (pathEnds globals name) -> kernelGlobal name
        | otherwise -> shared case constructorInfo globals name of
            Nothing -> RFailure "invalid runtime constructor metadata"
            Just (parameters, fields) -> function (parameters + length fields) (RConstructor name . drop parameters)
      Eliminator family -> eliminator name family
      Host key _ | key `elem` Primitive.opaqueTypeFamilyNames ++ literalTypeNames -> kernelGlobal name
      Host "sorry" _ -> shared (unary (const (RFailure "reached sorry")))
      Assumption -> shared (RFailure ("reached axiom '" ++ symbolName name ++ "'"))
      Host "literal_case" _ -> shared $ RFunction 6 \case
        [_, _, actual, expected, yes, no] ->
          inspecting actual \one -> inspecting expected \other -> case (one, other) of
            (RLiteral literal, RLiteral wanted) -> if literal == wanted then yes else no
            _ -> RFailure "invalid runtime literal case"
        _ -> RFailure "invalid runtime literal case"
      Host key _ -> shared (host key)
    kernelGlobal name levels = RKernel (N.VNeutral (N.NGlobal name levels))
    -- both evaluators execute the same checked constructor rule. runtime
    -- constructors have already discarded their original uniform parameters.
    -- a formal form, which no runtime constructor is, the kernel eliminateth.
    eliminator name family = case eliminatorCounts globals family of
      Left message -> shared (RFailure message)
      Right (info, prefixSize, total) ->
        let rules = Lazy.fromList [(constructorName, (length fields, compiled machine (map Just [0 .. prefixSize + length fields - 1]) rule)) | (constructorName, _) <- inductiveConstructorInfo info, Just (fields, rule) <- [constructorRule globals family info constructorName]]
         in \levels -> RFunction total \arguments ->
              case drop (total - 1) arguments of
                [value] -> inspecting value \scrutinee -> case literalView scrutinee of
                  RConstructor constructorName values
                    | Just (count, rule) <- Lazy.lookup constructorName rules,
                      count == length values ->
                        runCode rule (binding values (binding (take prefixSize arguments) []))
                  RKernel _ -> foldl (kernelApply machine Explicit) (RKernel (N.VNeutral (N.NGlobal name levels))) arguments
                  _ -> RFailure ("induction " ++ show name ++ " received a non-constructor")
                _ -> RFailure "invalid runtime induction arguments"
    -- type inputs arrive erased before the explicit inputs.
    host key = case findForeignBinding key of
      Nothing -> RFailure ("unknown host key '" ++ key ++ "'")
      Just binding'@HostBinding {hostSignature = HostSignature {hostVariables}} ->
        -- the operation is chosen once, not at each call.
        let run = case pureOperation key of
              Just (_, operation) -> \arguments -> either RFailure id do
                values <- traverse settled arguments
                maybe (Left ("invalid runtime host call '" ++ key ++ "'")) (pure . fromHostValue) (traverse toHostValue values >>= operation)
              Nothing -> \arguments -> REffect case (key, arguments) of
                ("effect_unit", [value]) -> DPure value
                ("effect_bind", [action, continuation]) -> DBind action continuation
                _ -> DHost key arguments
         in function (length hostVariables + Primitive.hostArity binding') (run . drop (length hostVariables))

-- a literal as the constructor that eliminators take it for.
literalView :: Runtime -> Runtime
literalView = \case
  RLiteral literal | Just (constructor, fields) <- literalConstructor literal -> RConstructor constructor (map RLiteral fields)
  value -> value

-- a function of so many inputs, or its value when it taketh none.
function :: Int -> ([Runtime] -> Runtime) -> Runtime
function arity body = if arity == 0 then body [] else RFunction arity body

unary :: (Runtime -> Runtime) -> Runtime
unary body = RFunction 1 (maybe (RFailure "a function without its input") body . listToMaybe)

-- the values of an environment, innermost first.
type Locals = [Runtime]

-- later inputs are bound within earlier ones.
binding :: [Runtime] -> Locals -> Locals
binding inputs locals = foldl' (flip (:)) locals inputs

-- a term compiled once to a function of its environment, so that running it
-- again neither walketh the term nor looketh a global up. the box keepeth
-- haskell from joining the two stages and compiling at each run.
data Code = Code {runCode :: Locals -> Runtime}

-- an input, not yet computed.
data Input = Input Runtime

gathered :: [Locals -> Input] -> Locals -> [Runtime]
gathered inputs locals = case inputs of
  [] -> []
  first' : rest -> case first' locals of
    Input value -> let !others = gathered rest locals in value : others

-- where each local of a term, by its index, lieth in the environment that its
-- code taketh. a local that the code never nameth hath no place.
type Scope = [Maybe Int]

evaluate :: Machine -> Term -> Runtime
evaluate machine term = runCode (compiled machine [] term) []

compiled :: Machine -> Scope -> Term -> Code
compiled machine = go
  where
    go scope term = case term of
      Local index -> Code (local scope index)
      Global name levels ->
        let found = global name levels
         in Code (const found)
      Lambda {} ->
        let (arity, body) = lambdas term
            used = IntSet.toAscList (IntSet.fromList (freeIndices term))
            kept = [input scope (Local index) | index <- used]
            inner = go (map Just [0 .. arity - 1] ++ [(+ arity) <$> elemIndex index used | index <- [0 .. length scope - 1]]) body
         in Code \locals ->
              let !closed = gathered kept locals
               in RFunction arity \inputs -> runCode inner (binding inputs closed)
      Apply {} ->
        let (called, inputs) = termSpine term
            code = go scope called
            given = map (input scope . snd) inputs
            formal' = kernelSpine (map fst inputs)
         in case called of
              Global name _
                | Just Definition {definitionBody = Eliminator family} <- Map.lookup name globals,
                  Right (info, prefixSize, total) <- eliminatorCounts globals family,
                  (before, (_, scrutinee) : after) <- splitAt (total - 1) inputs ->
                    let value = go scope scrutinee
                        earlier = take (total - 1) given
                        later = drop total given
                        choose = branches scope name family info (map snd (take prefixSize before)) after
                     in Code \locals ->
                          choose locals (gathered later locals) (runCode value locals) \found ->
                            applyWith formal' (runCode code locals) (gathered earlier locals ++ found : gathered later locals)
              -- a function's leading types and dictionaries that name no local
              -- are given it once, so `⊑` at `ℕ` is found once, not at each
              -- comparison. an explicit input is not kept, since it may be large.
              Global {}
                | (fixed@(_ : _), rest) <- span (\(plicity, input') -> plicity /= Explicit && null (freeIndices input')) inputs ->
                    let special = applyWith (kernelSpine (map fst fixed)) (runCode code []) (gathered (map (input [] . snd) fixed) [])
                        others = drop (length fixed) given
                     in Code \locals -> applyWith (kernelSpine (map fst rest)) special (gathered others locals)
              _ -> Code \locals -> applyWith formal' (runCode code locals) (gathered given locals)
      -- a let of a local, or of what the body never nameth, bindeth nothing.
      Let _ (Local index) body -> go (join (listToMaybe (drop index scope)) : scope) body
      Let _ _ body | 0 `notElem` freeIndices body -> go (Nothing : scope) body
      Let _ value body ->
        let bound = input scope value
            inner = go (Just 0 : map (fmap (+ 1)) scope) body
         in Code \locals -> runCode inner (gathered [bound] locals ++ locals)
      Meta {} -> Code (const (RFailure "runtime term containeth an inference hole"))
      Literal _ value ->
        let literal = RLiteral value
         in Code (const literal)
      Field index value ->
        let record = go scope value
         in Code \locals -> inspecting (runCode record locals) \case
              RConstructor _ fields | field : _ <- drop index fields -> field
              kernelValue@(RKernel _) -> kernel machine [kernelValue] (Field index (Local 0))
              _ -> RFailure "runtime field of a non-constructor"
      PathLambda body ->
        let inner = go (Just 0 : map (fmap (+ 1)) scope) body
         in Code \locals -> RPath \point -> runCode inner (point : locals)
      -- a path at an end is that end of its type, whatever the path. a program
      -- reacheth only the ends, since its interval values are points; a
      -- variable cometh only from the kernel, which computeth a path there.
      PathApply path at left right ->
        let point = go scope at
            line = go scope path
            first' = go scope left
            last' = go scope right
         in Code \locals -> inspecting (runCode point locals) \case
              RKernel (N.VIntervalValue I.Zero) -> runCode first' locals
              RKernel (N.VIntervalValue I.One) -> runCode last' locals
              place -> case runCode line locals of
                RKernel _ -> formal scope term locals
                path' -> apply path' [place]
      -- types, interval points, coercion, composition, and glue compute in the
      -- kernel, which keepeth the types that the runner would erase.
      _ -> Code (formal scope term)
    -- an eliminator given all its inputs is a choice of one method, whose
    -- lambdas bind the constructor's fields in the environment about it, so
    -- the methods not chosen cost nothing. an inductive hypothesis is the
    -- same choice made of a field. `more` are inputs that the result taketh.
    -- what is no constructor with such a rule goeth to `otherwise'`, which
    -- eliminateth it by the rule or in the kernel.
    branches scope name family info prefix after = choose
      where
        choose locals more value otherwise' = case literalView value of
          RFailure _ -> value
          RConstructor constructor fields
            | Just (count, branch) <- Lazy.lookup constructor table, count == length fields -> branch locals more fields
          _ -> otherwise' value
        table = Lazy.fromList [(constructor, (length fields, branch)) | (constructor, _) <- inductiveConstructorInfo info, Just (fields, rule) <- [constructorRule globals family info constructor], Just branch <- [chosen (length fields) rule]]
        prefixSize = length prefix
        given = map (input scope) prefix
        chosen count rule = case termSpine rule of
          (Local index, arguments)
            | index >= count,
              method : _ <- drop (prefixSize + count - 1 - index) prefix,
              (arity, _) <- lambdas method,
              bound <- length arguments,
              arity >= bound ->
                let entered = go (extended bound) (beneath bound method)
                    full = bound + length after
                    enteredFully = go (extended full) (beneath full method)
                    used = IntSet.fromList (freeIndices (beneath bound method))
                    sources = [if IntSet.member place used then source count argument else \_ _ -> Input RErased | (place, (_, argument)) <- zip [bound - 1, bound - 2 ..] arguments]
                 in Just \locals more fields ->
                      let !inner = binding (gathered [\_ -> found locals fields | found <- sources] locals) locals
                       in if null more
                            then runCode entered inner
                            else if arity >= full then runCode enteredFully (binding more inner) else apply' (runCode entered inner) more
          _ -> Nothing
        extended count = map Just [0 .. count - 1] ++ map (fmap (+ count)) scope
        apply' = applyWith (kernelSpine (map fst after))
        -- an input of the method, from the environment and the fields.
        source count argument = case termSpine argument of
          (Local index, []) | index < count -> \_ fields -> field count index fields
          (Global name' _, inputs)
            | name' == name,
              (_, Local index) : _ <- reverse inputs,
              index < count,
              and (zipWith (\place (_, input') -> input' == Local (prefixSize + count - 1 - place)) [0 .. prefixSize - 1] inputs) ->
                \locals fields -> case field count index fields of
                  Input value -> Input (choose locals [] value (const (ruled locals fields)))
          _ -> \locals fields -> Input (ruled locals fields)
          where
            code = go (map Just [0 .. prefixSize + count - 1]) argument
            ruled locals fields = runCode code (binding fields (binding (gathered given locals) []))
        field count index fields = case drop (count - 1 - index) fields of
          value : _ -> Input value
          [] -> Input (RFailure "a constructor without its field")
    globals = N.normalGlobals (machineKernel machine)
    -- an input is computed when first inspected. one that needeth no work is
    -- given as it is, so nothing pending keepeth the whole environment.
    input scope term = case term of
      Local index | Just place : _ <- drop index scope -> \locals -> case drop place locals of
        value : _ -> Input value
        [] -> Input (RFailure "unbound runtime local")
      Global name levels -> let found = global name levels in \_ -> Input found
      Lambda {} -> let code = go scope term in \locals -> let !value = runCode code locals in Input value
      _ -> let code = go scope term in \locals -> Input (runCode code locals)
    formal scope term locals = kernel machine [local scope index locals | index <- [0 .. length scope - 1]] term
    global name levels = maybe (RFailure "unknown runtime global") ($ levels) (Lazy.lookup name (machineTable machine))
    local scope index = case drop index scope of
      Just place : _ -> \locals -> case drop place locals of
        value : _ -> value
        [] -> RFailure "unbound runtime local"
      _ -> const (RFailure "unbound runtime local")
    kernelSpine plicities value inputs = foldl (\applied (plicity, argument) -> kernelApply machine plicity applied argument) value (zip (drop (length plicities - length inputs) plicities) inputs)

-- the leading lambdas of a term, counted, and what they enclose.
lambdas :: Term -> (Int, Term)
lambdas = \case
  Lambda _ _ body -> first (+ 1) (lambdas body)
  body -> (0, body)

-- a term within so many of its leading lambdas.
beneath :: Int -> Term -> Term
beneath count = \case
  Lambda _ _ body | count > 0 -> beneath (count - 1) body
  term -> term

apply :: Runtime -> [Runtime] -> Runtime
apply = applyWith (\_ _ -> RFailure "runtime application of a non-function")

-- a function given fewer inputs than it taketh waiteth for the rest, and one
-- given more giveth a function of the rest. a kernel value taketh its inputs
-- as the caller saith.
applyWith :: (Runtime -> [Runtime] -> Runtime) -> Runtime -> [Runtime] -> Runtime
applyWith formal called inputs = case (called, inputs) of
  (_, []) -> called
  (RFunction arity body, _) -> case compare given arity of
    EQ -> body inputs
    LT -> RFunction (arity - given) (body . (inputs ++))
    GT -> applyWith formal (body (take arity inputs)) (drop arity inputs)
  (RPath body, point : rest) -> applyWith formal (body point) rest
  (RKernel _, _) -> formal called inputs
  (RErased, _) -> RErased
  (RFailure _, _) -> called
  _ -> RFailure "runtime application of a non-function"
  where
    given = length inputs

-- a term evaluated by the kernel, its environment carried across.
kernel :: Machine -> [Runtime] -> Term -> Runtime
kernel machine environment term = fromKernel machine (N.evaluateWith (machineKernel machine) (map (toKernel machine) environment) term)

kernelApply :: Machine -> Plicity -> Runtime -> Runtime -> Runtime
kernelApply machine plicity function argument = fromKernel machine (N.applyValueWith (machineKernel machine) plicity (toKernel machine function) (toKernel machine argument))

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
  value@(RFunction _ _) -> N.VLambda Explicit placeholder (native (apply value . pure))
  RPath path -> N.VPathLambda (native path)
  RKernel value -> value
  RFailure message -> unheld message
  RConstructor name _ -> unheld ("the constructor '" ++ symbolName name ++ "' entered a type's computation without its metadata")
  RErased -> unheld "an erased value entered a type's computation"
  REffect _ -> unheld "an effect entered a type's computation"
  RTask _ -> unheld "a task entered a type's computation"
  where
    placeholder = N.VSort LZero
    native function = N.native \_ argument -> toKernel machine (inspecting (fromKernel machine argument) function)

unheld :: String -> N.Value
unheld message = N.VNeutral (N.NGlobal (SymbolId RootModule message) [])

-- a kernel value as the runner holdeth it. a constructor, a fixpoint, or a
-- host operation that the kernel leaveth applied is run by the runner's own
-- entry; a type or a formal form stayeth the kernel's.
fromKernel :: Machine -> N.Value -> Runtime
fromKernel machine value =
  case N.forceWith normaliser value of
    N.VLiteral _ literal -> RLiteral literal
    N.VLambda _ _ closure -> unary (across closure)
    N.VPathLambda closure -> RPath (across closure)
    -- a program's interval values are points, so a composition's faces
    -- are each true or false. a formal composition with no case left is
    -- observed as its base, which its filler joineth to it.
    N.VNeutral (N.NCompose _ _ _ [] base) -> fromKernel machine base
    N.VConstant name levels arguments
      | Just Definition {definitionBody} <- Map.lookup name (N.normalGlobals normaliser),
        runnable name definitionBody,
        Just entry <- Lazy.lookup name (machineTable machine) ->
          apply (entry levels) (map (fromKernel machine . snd) arguments)
    N.VConstant name _ _
      | Map.notMember name (N.normalGlobals normaliser) ->
          RFailure (symbolName name)
    forced -> RKernel forced
  where
    normaliser = machineKernel machine
    across closure argument = fromKernel machine (N.instantiateWith normaliser closure (toKernel machine argument))
    runnable name = \case
      DataConstructor {} -> isNothing (pathEnds (N.normalGlobals normaliser) name)
      Fixpoint {} -> True
      Host key _ -> key == "sorry" || isJust (findForeignBinding key)
      Assumption -> True
      _ -> False
