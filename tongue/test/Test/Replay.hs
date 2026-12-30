{-# LANGUAGE ViewPatterns #-}

-- checked programs are built again by the kernel alone, and forged core is
-- refused. forged definitions are written as the lines of `tung --core`, so no
-- elaborator standeth between them and the kernel.
module Test.Replay (group) where

import Data.Char (isDigit)
import Data.List (isInfixOf, isPrefixOf)
import Data.Map.Strict qualified as Map
import Test.Harness (Test, expect, expectEq, propertyTest)
import Test.QuickCheck qualified as QuickCheck
import Test.Support
import Tung (outlineCore, outlineReplay)
import Tung.Core
import Tung.Source (SourceProgram, sourceDefinitions, sourceEnvironment)

group :: IO [Test]
group = do
  library <- loadLibrary modules
  fixtures <- traverse (\name -> (name,) . compileWith library name <$> fixtureSource name) ["match.tung", "classes.tung", "fields.tung", "list_family.tung", "mutual.tung", "mutual_recursion.tung", "nested.tung"]
  let programs = fixtures ++ [(path, libraryModule library path) | path <- modules]
      families = coreText <$> compileWith library "families.tung" familySource
  pure (concatMap (uncurry honest) programs ++ map (uncurry normal) fixtures ++ map forged forgeries ++ [readingTest, familyTest families])
  where
    modules = ["collection/tree.tung", "homotopy/circle.tung", "homotopy/equivalent.tung", "effect/fallible.tung"]

coreText :: SourceProgram -> String
coreText program = unlines (outlineCore (sourceEnvironment program) (case sourceDefinitions program of (symbol, _) : _ -> symbolModule symbol; [] -> RootModule))

honest :: String -> Either String SourceProgram -> [Test]
honest name program =
  [ expectEq (name ++ ": the kernel buildeth the environment again") (Right []) $
      program >>= \checked -> pure [(symbolName symbol, problem) | (symbol, Left problem) <- replay (sourceEnvironment checked)],
    expectEq (name ++ ": the lines of its core read back as the same core") (Right True) $
      program >>= \checked -> pure (let verdicts = outlineReplay (coreText checked) in length verdicts > 5 && all ("accepted" `isInfixOf`) verdicts)
  ]

-- subject reduction, tried on what the elaborator made. only fixtures are
-- small enough to normalise whole.
normal :: String -> Either String SourceProgram -> Test
normal name program =
  expectEq (name ++ ": a normal form is normal and hath its term's type") (Right []) $
    program >>= \checked -> do
      let environment = sourceEnvironment checked
          check' (symbol, definition) = do
            reduced <- normalise environment (inferredTerm definition)
            again <- normalise environment reduced
            validate environment definition {inferredTerm = reduced}
            pure [symbolName symbol | again /= reduced]
      concat <$> traverse check' (sourceDefinitions checked)

-- each forgery's lines, with the verdict on the definition numbered zero.
forged :: (String, String, [String]) -> Test
forged (label, reason, written) = expect (label ++ ": " ++ show verdicts) (any (\verdict -> take 2 verdict == "0 " && ("refused: " `isInfixOf` verdict) && (reason `isInfixOf` verdict)) verdicts)
  where
    verdicts = outlineReplay (unlines written)

forgeries :: [(String, String, [String])]
forgeries =
  [ ("a definition cannot prove a falsehood by itself", "reacheth itself", ["definition 0 0 0 " ++ falsehood ++ " transparent global 0 0"]),
    ("two definitions cannot prove a falsehood by each other", "reacheth itself", ["definition 0 0 0 " ++ falsehood ++ " transparent global 1 0", "definition 1 0 0 " ++ falsehood ++ " transparent global 0 0"]),
    ("a body hath its definition's type", "inconsistent universe constraints", ["definition 0 0 0 sort zero transparent sort zero"]),
    ("a fixpoint endeth in an effect", "must end in an effect", ["definition 0 0 0 " ++ falsehood ++ " fixpoint 0 global 0 0"]),
    ("a host operation hath its catalogued type", "requireth a different type", ["definition 0 0 0 " ++ falsehood ++ " host equal_natural without"]),
    ("`sorry` is no host operation", "unknown host key", ["definition 0 0 0 " ++ falsehood ++ " host sorry without"]),
    ("an axiom is a type", "annotation is not a type", ["definition 0 0 0 lambda explicit sort zero local 0 assumption"]),
    ("contradictory levels assume nothing", "inconsistent universe constraints", ["definition 0 1 1 equal parameter 0 next parameter 0 " ++ falsehood ++ " assumption"]),
    ("a needed constraint is stated", "unproved universe constraint", ["definition 0 2 0 sort parameter 1 transparent sort parameter 0"]),
    ("a level hole is refused", "unresolved universe inference hole", ["definition 0 0 0 sort next hole 0 transparent sort hole 0"]),
    ("a term hole is refused", "unresolved term inference hole", ["definition 0 0 0 " ++ falsehood ++ " transparent meta 0 0"]),
    ("a term hole in an axiom is refused", "unresolved term inference hole", ["definition 0 0 0 meta 0 0 assumption"]),
    ("a recursor cometh with its family", "only with its family", ["definition 0 0 0 " ++ falsehood ++ " eliminator 1"]),
    ("a constructor cometh with its family", "only with its family", ["definition 0 0 0 " ++ falsehood ++ " constructor 1 0"]),
    ("a primitive stayeth what it is", "not what its declaration maketh", ["known_natural 0", "definition 0 0 0 sort zero assumption"]),
    ("what nameth a refused definition is refused", "unknown definition", ["definition 0 0 0 " ++ falsehood ++ " transparent global 1 0", "definition 1 0 0 " ++ falsehood ++ " transparent sort zero"]),
    -- `bad` hath one constructor from `bad → bad`.
    ("a family is strictly positive", "strictly positive", negative "0"),
    ("a family's metadata cannot hide a recursive field", "strictly positive", negative "without")
  ]
  where
    -- `[A: *; A]`, which nothing inhabiteth.
    falsehood = "pi explicit sort zero local 0"
    negative recursive =
      [ "definition 0 0 0 sort zero family metadata 1 0 0 0 0 1 made 1 1 input explicit " ++ recursive ++ " " ++ loop ++ " 0",
        "definition 1 0 0 pi explicit " ++ loop ++ " global 0 0 constructor 0 0"
      ]
    loop = "pi explicit global 0 0 global 0 0"

readingTest :: Test
readingTest =
  expectEq
    "a line that is no core is refused whole"
    ["no core: a line endeth too soon", "no core: a word too many: zero", "no core: not a number: -1", "no core: no term: sorry", "no core: two definitions have one name"]
    (concatMap (outlineReplay . unlines) [["definition 0 0 0 sort"], ["definition 0 0 0 sort zero assumption zero"], ["definition 0 0 0 local -1 assumption"], ["definition 0 0 0 sorry assumption"], replicate 2 "definition 0 0 0 sort zero assumption"])

-- one parameterised, one indexed, one mutual, and one nested group, and one
-- with a path constructor.
familySource :: String
familySource =
  """
  bring homotopy/path.tung
  type count: * { none: count, more: [count; count] }
  type row: [A: *; *] { end: A row, step: [A; A row; A row] }
  type sized: [A: *; count; *] { bare: A sized none, grown: [@n: count; A; A sized n; A sized (n more)] }
  type rose: * { grow: [rose row; rose] }
  type even: * { zero_even: even, from_odd: [odd; even] }
  type odd: * { from_even: [even; odd] }
  type circle: * { base: circle, loop: base ≡ base }
  """

-- whatever single word of a family's, constructor's, or recursor's line is
-- changed, the kernel refuseth something. an implicit input that no call
-- writeth is the same input, so that change is no change.
familyTest :: Either String String -> Test
familyTest (Left problem) = expect ("a family's core: " ++ problem) False
familyTest (Right (lines -> written)) =
  propertyTest "a family's core cannot be changed in one word" $
    QuickCheck.forAll changed \(before, after, text) ->
      let verdicts = outlineReplay text
       in -- a changed count may leave no line to read, which proveth nothing.
          not (any ("no core" `isPrefixOf`) verdicts) QuickCheck.==> QuickCheck.counterexample (before ++ "\n" ++ after) (any ("refused" `isInfixOf`) verdicts)
  where
    numbered = Map.fromList (zip [0 :: Int ..] written)
    fixed = [index | (index, line) <- Map.toList numbered, take 1 (words line) == ["definition"], any (`elem` words line) ["family", "constructor", "eliminator", "target"]]
    changed = do
      index <- QuickCheck.elements fixed
      let wordsHere = words (numbered Map.! index)
      position <- QuickCheck.elements [position | (position, word) <- drop 2 (zip [0 ..] wordsHere), not (null (others word))]
      let old = wordsHere !! position
      new <- QuickCheck.elements (others old)
      let line = unwords (take position wordsHere ++ [new] ++ drop (position + 1) wordsHere)
      pure (numbered Map.! index, line, unlines (Map.elems (Map.insert index line numbered)))
    others old = filter (/= old) case old of
      "explicit" -> ["implicit"]
      "implicit" -> ["explicit"]
      "searched" -> ["explicit"]
      "zero" -> ["parameter 0", "next zero"]
      "pi" -> ["lambda"]
      "lambda" -> ["pi"]
      _ | all isDigit old -> map show [read old + 1 :: Int, max 0 (read old - 1), 0, 1, 2]
      _ -> []
