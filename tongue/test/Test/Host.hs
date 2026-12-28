{-# LANGUAGE OverloadedStrings #-}

-- runner effects beyond the console: files, arguments, environment, exit,
-- processes, tasks, and the web server, against a simulated world.
module Test.Host (group) where

import Control.Exception (IOException, displayException, try)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Test.Harness (Test, expectEq)
import Test.Support
import Tung.Run (parseHead, serve)
import Tung.Source (SourceProgram)

group :: IO [Test]
group = do
  example <- fixtureSource "host_effects.tung"
  library <- loadLibrary ["_foreign.tung", "effect/file.tung", "finite/one.tung", "type/option.tung", "logic/and.tung", "logic/or.tung"]
  pure (tests (compileWith library "dependent_host.tung") example ++ requestCases ++ [portCase])

tests :: (String -> Either String SourceProgram) -> String -> [Test]
tests compiled example =
  [ expectEq "the host example runneth every effect in order" (Right (Right 0, "saved\nno file absent.txt\nfrom a task\nung\n", Map.fromList [("note.txt", "saved")])) do
      (status, after) <- run example world
      pure (status, worldOutput after, worldFiles after),
    expectEq "an environment variable is an option" (Right (Right 0, "hello\nabsent\n")) $
      output
        ( host
            ++ "let environment:[string; (string option) effect] ^ 'environment' foreign "
            ++ "let lookup:[string; 𝟙 effect] ^ {name ^ (name environment) effect_bind {none ^ 'absent' line, value some ^ value line}} "
            ++ "let main:𝟙 effect ^ ('GREETING' lookup) then ('OTHER' lookup) "
        )
        world {worldEnvironment = [("GREETING", "hello")]},
    expectEq "exit endeth the run with its status" (Right (Right 3, "before\n")) $
      fmap worldOutput <$> run (host ++ "let exit:[@a:*; ℕ; a effect] ^ 'exit' foreign let main:𝟙 effect ^ ('before' line) then (3 exit) ") world,
    expectEq "a failed task hath no outcome" (Right (Right 0, "no outcome\n")) $
      output (host ++ "let exit:[@a:*; ℕ; a effect] ^ 'exit' foreign let main:𝟙 effect ^ (3 exit) fork $ await ") world
  ]
  where
    host = unlines (takeWhile (not . isPrefixOf "let main:") (lines example))
    run source start = compiled source >>= runWorld start
    output source start = fmap worldOutput <$> run source start

-- a port is one of 65,536; a greater number would wrap into another port,
-- so it is refused before any socket openeth.
portCase :: Test
portCase =
  expectEq "a port above 65,535 is refused" (Left "user error (no port 65536)") . either (\problem -> Left (displayException (problem :: IOException))) Right
    =<< try (serve 65536 (\_ -> pure (Left ())))

-- the web server readeth a request line and headers; any other head is a bad
-- request.
requestCases :: [Test]
requestCases =
  expectEq "a request head yieldeth its line, headers, and body length" (Right ("POST", "/a", [("Host", "x"), ("Transfer-Encoding", "identity"), ("Content-Length", "3")], 3)) (parseHead "POST /a HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: identity\r\nContent-Length: 3")
    : [ expectEq label (Left message) (parseHead head')
      | (label, head', message) <-
          [ ("an empty head hath no request line", "", "http request hath no request line"),
            ("a request line hath three words", "GET /", "malformed http request line"),
            ("only http 1.0 and 1.1 are read", "GET / HTTP/2", "unsupported http version"),
            ("a target is utf-8", "GET /\xff HTTP/1.1", "http target is not valid utf-8"),
            ("a header hath a colon", "GET / HTTP/1.1\r\nHost", "malformed http header"),
            ("a header name is a token", "GET / HTTP/1.1\r\nBad Name: x", "invalid http header"),
            ("a transfer encoding is refused", "GET / HTTP/1.1\r\nTransfer-Encoding: chunked", "transfer-encoded requests are unsupported"),
            ("a content length is not negative", "GET / HTTP/1.1\r\nContent-Length: -1", "invalid or excessive http content length"),
            ("a content length is at most 8 MiB", "GET / HTTP/1.1\r\nContent-Length: 8388609", "invalid or excessive http content length"),
            ("a content length is given once", "GET / HTTP/1.1\r\nContent-Length: 1\r\ncontent-length: 1", "duplicate http content length")
          ]
      ]
