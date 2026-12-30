-- byspels and host-backed effects cross the full compiler boundary here. each
-- byspel is checked as `tung --check` checketh it.
module Test.Integration (group) where

import Control.Concurrent (forkFinally, forkIO, killThread, threadDelay)
import Control.Concurrent.MVar (MVar, newEmptyMVar, putMVar, tryReadMVar)
import Control.Exception (IOException, SomeException, bracket, finally, try)
import Control.Monad (filterM, when)
import Data.ByteString qualified as ByteString
import Data.ByteString.Char8 qualified as Char8
import Data.List (isInfixOf, sort)
import Data.Map.Strict qualified as Map
import Network.Socket qualified as Socket
import Network.Socket.ByteString qualified as SocketBytes
import System.Directory (doesFileExist, getTemporaryDirectory, removeFile)
import System.FilePath (takeExtension)
import System.IO.Error (isDoesNotExistError)
import System.Process (readProcess)
import System.Timeout qualified as Timeout
import Test.Harness (Test, checkFileSource, evalOkWith, expectEq, expectFailure, runMainSource)
import Tung (readLibraryImports)

group :: IO [Test]
group = do
  imports <- readLibraryImports "." >>= either fail pure
  byspels <- byspelFiles
  benchmarks <- benchmarkFiles
  pure $
    map (runnableFileCase imports) (byspels ++ benchmarks)
      ++ [mainEntry imports, rejectedMain imports, fibonacciSampleResult imports, fileRoundTrip imports, webServerRoundTrip imports]

-- a byspel in a folder bringeth its siblings, which only the runner's own
-- project loading findeth; `tool/byspel.test.mjs` checketh those.
byspelFiles :: IO [FilePath]
byspelFiles = filter ((== 2) . length . filter (== '/')) <$> tungFiles "../byspel"

benchmarkFiles :: IO [FilePath]
benchmarkFiles = tungFiles "../benchmark"

tungFiles :: FilePath -> IO [FilePath]
tungFiles directory = do
  -- the working tree may contain drafts without a runnable main entry.
  entries <- lines <$> readProcess "git" ["ls-files", "--cached", "--", directory] ""
  sort <$> filterM doesFileExist [entry | entry <- entries, takeExtension entry == ".tung"]

runnableFileCase :: Imports -> FilePath -> Test
runnableFileCase imports path = do
  source <- readFile path
  expectEq ("byspel " ++ path) "type ok" (checkFileSource source imports)

mainEntry :: Imports -> Test
mainEntry imports = runMainSource "bring often.tung let main:𝟙 effect ^ only unit" imports >>= expectEq "main entry" "ok 0"

rejectedMain :: Imports -> Test
rejectedMain imports = runMainSource "bring often.tung let main:𝟙 effect ^ missing" imports >>= expectFailure "rejected main" "type error:" "unknown name 'missing'"

fibonacciSampleResult :: Imports -> Test
fibonacciSampleResult imports = do
  source <- readFile "../benchmark/fibonacci.tung"
  evalOkWith "fibonacci 20" (source ++ "\nyield 20 fibonacci") imports "eval ok: 6765"

fileRoundTrip :: Imports -> Test
fileRoundTrip imports = do
  directory <- getTemporaryDirectory
  let path = directory ++ "/tung-file-effect-test~txt"
      -- a windows path's separators are escapes in a string literal.
      file = "'" ++ concatMap (\character -> if character == '\\' then "\\\\" else [character]) path ++ "'"
      -- `each` appendeth in list order.
      source =
        "bring often.tung bring effect/file.tung bring collection/list.tung yield >{then, "
          ++ (file ++ " file~write 'hello', ")
          ++ ("(' ' ‥ ('world' ‥ ∅)) each { part ^ " ++ file ++ " file~append part $ void }, ")
          ++ (file ++ " file~read}")
  removeIfPresent path
  evalOkWith "file round trip" source imports "eval ok: ('hello world' inject₁)" `finally` removeIfPresent path

webServerRoundTrip :: Imports -> Test
webServerRoundTrip imports = do
  port <- unusedPort
  let source =
        """
        bring often.tung
        bring effect/clock.tung
        bring type/option.tung
        bring collection/table.tung
        bring web/request.tung
        bring web/server.tung

        let route:[incoming: request; response effect] ^ unix_time ¨ { _ ^
          match (incoming.method ≍ 'POST') ⊓ (incoming.target ≍ '/echo') {
            yea ^ match (incoming.headers table~lookup 'Host') {
              host option~some ^ match host ≍ 'localhost' {
                yea ^ (((incoming.body ok) with_header 'Transfer-Encoding' 'chunked') with_header 'X-Tung' 'old') with_header 'X-Tung' 'yea',
                nay ^ 'not found\\n' not_found
              },
              _ ^ 'not found\\n' not_found
            },
            nay ^ 'not found\\n' not_found
          }
        }

        let main:𝟙 effect ^
        """
          ++ " "
          ++ show port
          ++ " serve route $ void"
  completed <- newEmptyMVar
  server <- forkFinally (runMainSource source imports) (putMVar completed)
  -- type checking and evaluator startup share this budget with the round trip.
  -- on windows a thread waiting for a connection heareth no exception, and
  -- `killThread` would wait for it without end, so nobody waiteth for that.
  response <- Timeout.timeout 30000000 (requestEventually completed port) `finally` forkIO (killThread server)
  pure case response of
    Nothing -> Just "web server round trip timed out"
    Just (Left message) -> Just message
    Just (Right bytes)
      | all ((`ByteString.isInfixOf` bytes) . Char8.pack) ["HTTP/1.1 200 OK", "Content-Length: 16", "X-Tung: yea", "\r\n\r\nhello from tung\n"]
          && not (any ((`ByteString.isInfixOf` bytes) . Char8.pack) ["Transfer-Encoding:", "X-Tung: old"]) ->
          Nothing
      | otherwise -> Just ("web server returned " ++ show bytes)

unusedPort :: IO Integer
unusedPort = withSocket \listener -> do
  Socket.bind listener (Socket.SockAddrInet 0 loopback)
  Socket.getSocketName listener >>= \case
    Socket.SockAddrInet port _ -> pure (toInteger port)
    _ -> fail "expected an ipv4 test socket"

requestEventually :: MVar (Either SomeException String) -> Integer -> IO (Either String ByteString.ByteString)
requestEventually completed port =
  tryIOException (requestOnce port) >>= \case
    Right response -> pure (Right response)
    Left exception
      | refused exception ->
          tryReadMVar completed >>= \case
            Just (Left failure) -> pure (Left ("web server crashed before accepting a connection: " ++ show failure))
            Just (Right result) -> pure (Left ("web server exited before accepting a connection: " ++ result))
            Nothing -> threadDelay 20000 >> requestEventually completed port
      | otherwise -> pure (Left ("web server request failed: " ++ show exception))

-- a port that nobody heareth yet. windows giveth this error no class of its own.
refused :: IOException -> Bool
refused exception = isDoesNotExistError exception || "WSAECONNREFUSED" `isInfixOf` show exception

requestOnce :: Integer -> IO ByteString.ByteString
requestOnce port = withSocket \connection -> do
  Socket.connect connection (Socket.SockAddrInet (fromInteger port) loopback)
  SocketBytes.sendAll connection (Char8.pack "POST /echo HTTP/1.1\r\nHost: localhost\r\nContent-Length: 16\r\n\r\nhello from tung\n")
  receiveAll connection ByteString.empty

withSocket :: (Socket.Socket -> IO a) -> IO a
withSocket = Socket.withSocketsDo . bracket (Socket.socket Socket.AF_INET Socket.Stream Socket.defaultProtocol) Socket.close

receiveAll :: Socket.Socket -> ByteString.ByteString -> IO ByteString.ByteString
receiveAll connection received =
  SocketBytes.recv connection 4096 >>= \chunk ->
    if ByteString.null chunk
      then pure received
      else receiveAll connection (received <> chunk)

loopback :: Socket.HostAddress
loopback = Socket.tupleToHostAddress (127, 0, 0, 1)

tryIOException :: IO a -> IO (Either IOException a)
tryIOException = try

removeIfPresent :: FilePath -> IO ()
removeIfPresent path = doesFileExist path >>= \present -> when present (removeFile path)

type Imports = Map.Map String String
