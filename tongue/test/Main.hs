-- the compiler test groups. a group is named once, here; its module exporteth
-- only the action that buildeth its tests. `TUNG_TEST_GROUP` rejecteth unknown
-- names and an empty explicit selection.
--
-- - a full run checketh the library once in the parent process and saveth its
--   interfaces in `dist-newstyle/test-interfaces`; each group process
--   beginneth from them, and a single selected group reuseth what is there,
--   checketh what else it needeth, and saveth that.
--   their keys hash the compiler library's sources rather than the test
--   executable, so a later run reuseth every interface whose module and
--   library are unchanged, and overwriteth the rest. a module whose private
--   names a test readeth is checked again from source.
-- - a run of several groups starteth one process per processor, slowest groups
--   first. each process hath a bounded heap, so a runaway case faileth with a
--   heap overflow instead of exhausting the machine.
--   `TUNG_TEST_JOBS` boundeth that count: the `standard` group peaketh near 6
--   GB, so ci runneth two on ubuntu runners and one on macos runners.
-- - the runner forceth each outcome before the next test, so checks keep no
--   deferred work.
-- - successful evaluation cases assert exact results; rejected cases exercise
--   the compiler before execution.
-- - `Test.Program` compareth generated checked programs with independent host
--   results; the `core` groups test kernel rules directly and the groups after
--   them source rules.
module Main where

import GHC.IO.Encoding (setLocaleEncoding, utf8)
import System.IO (hSetEncoding, hSetNewlineMode, noNewlineTranslation, stderr, stdin, stdout)
import Test.Class qualified as Class
import Test.Core qualified as Core
import Test.CoreInductive qualified as CoreInductive
import Test.Diagnostic qualified as Diagnostic
import Test.Effect qualified as Effect
import Test.Evaluate qualified as Evaluate
import Test.Field qualified as Field
import Test.Format qualified as Format
import Test.Harness (runGroups)
import Test.HarnessTests qualified as HarnessTests
import Test.Host qualified as Host
import Test.Inductive qualified as Inductive
import Test.Integration qualified as Integration
import Test.Layering qualified as Layering
import Test.Library qualified as Library
import Test.List qualified as List
import Test.Literal qualified as Literal
import Test.Match qualified as Match
import Test.Module qualified as Module
import Test.Name qualified as Name
import Test.Parse qualified as Parse
import Test.Path qualified as Path
import Test.Program qualified as Program
import Test.Project qualified as Project
import Test.Recursion qualified as Recursion
import Test.Replay qualified as Replay
import Test.Source qualified as Source
import Test.Standard qualified as Standard
import Test.Token qualified as Token
import Test.Type qualified as Type
import Test.Validate qualified as Validate

-- each group's name selecteth it in `TUNG_TEST_GROUP` and prefixeth its
-- failures. core groups check kernel terms directly; the groups after
-- them check source declarations through elaboration.
main :: IO ()
main = do
  -- library sources are utf-8 whatever the locale saith.
  setLocaleEncoding utf8
  mapM_ (\handle -> hSetEncoding handle utf8 >> hSetNewlineMode handle noNewlineTranslation) [stdin, stdout, stderr]
  runGroups
    [ ("harness", HarnessTests.group),
      ("layering", Layering.group),
      ("token", Token.group),
      ("parse", Parse.group),
      ("format", Format.group),
      ("validate", Validate.group),
      ("project", Project.group),
      ("library", Library.group),
      ("type", Type.group),
      ("name", Name.group),
      ("evaluate", Evaluate.group),
      ("standard", Standard.group),
      ("program", Program.group),
      ("core", Core.group),
      ("core-inductive", CoreInductive.group),
      ("replay", Replay.group),
      ("inductive", Inductive.group),
      ("effect", Effect.group),
      ("class", Class.group),
      ("host", Host.group),
      ("list", List.group),
      ("literal", Literal.group),
      ("match", Match.group),
      ("module", Module.group),
      ("field", Field.group),
      ("recursion", Recursion.group),
      ("source", Source.group),
      ("path", Path.group),
      ("diagnostic", Diagnostic.group),
      ("integration", Integration.group)
    ]
