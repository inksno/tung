-- modules: `bring`, `show`, qualification, ambiguity, and cycles.
module Test.Module (group) where

import Data.Bifunctor (first)
import Data.List (intercalate, sortOn)
import Data.Map.Strict qualified as Map
import Test.Compile (compileProject, compileProjectDetailed, compileProjectWith)
import Test.Harness (Test, expectEq)
import Test.Support
import Tung (SourceSpan (..))
import Tung.Core
import Tung.Source (CompileFailure (..), DependencyKind (..), FailureKind (..), ProofDependency (..), SourceProgram, Unused (..), auditDependencies, auditProof, compileImports, compileSnapshot, parseSource, sourceNames, sourceSnapshot, typeOfName, unusedIn, verifyProof)

group :: IO [Test]
group = do
  files <- traverse (\name -> (name,) <$> repositorySource ("byspel/modules/" ++ name)) ["host.tung", "natural.tung", "main.tung"]
  library <- loadLibrary ["_foreign.tung", "finite/one.tung"]
  pure (exampleRun library files : replacedFixture library : resolvedNames : unusedTests ++ tests ++ mutualModuleTests ++ proofAuditTests ++ cachedTests ++ map generatedGraph graphs)

-- the example's main useth bare and qualified imports, imported recursion, and
-- library modules.
exampleRun :: Library -> [(String, String)] -> Test
exampleRun library files = expectEq "a multi-module program runneth" (Right (Right 0, "tung tung tung tung \n")) do
  main <- maybe (Left "missing main.tung") Right (lookup "main.tung" files)
  program <- compileWith (withModules files library) "main.tung" main
  runSimulated program []

-- each written global, with its span: bare and qualified names, constructors
-- in patterns, a call, a field read by its receiver's type, and a call of a
-- mutual let. locals and
-- binders are not globals.
resolvedNames :: Test
resolvedNames =
  expectEq
    "checking recordeth the global each written name resolveth to, and whether it nameth a type"
    ( Right
        [ ("two", "dep.tung", "two", True),
          ("two", "dep.tung", "two", True),
          ("yea", "dep.tung", "yea", False),
          ("nay", "dep.tung", "nay", False),
          ("nay", "dep.tung", "nay", False),
          ("d~yea", "dep.tung", "yea", False),
          ("pair", "dep.tung", "pair", True),
          ("two", "dep.tung", "two", True),
          ("left", "dep.tung", "pair.left", False),
          ("flip", "main.tung", "flip", False),
          ("line", "main.tung", "line", True),
          ("line", "main.tung", "line", True),
          ("line", "main.tung", "line", True),
          ("line", "main.tung", "line", True),
          ("two", "dep.tung", "two", True),
          ("end", "main.tung", "end", False),
          ("yea", "dep.tung", "yea", False),
          ("more", "main.tung", "more", False),
          ("odd", "main.tung", "odd", False),
          ("line", "main.tung", "line", True),
          ("two", "dep.tung", "two", True),
          ("end", "main.tung", "end", False),
          ("nay", "dep.tung", "nay", False),
          ("more", "main.tung", "more", False),
          ("even", "main.tung", "even", False)
        ]
    )
    do
      program <- compileProject (SourceModule "main.tung") source (Map.fromList [("dep.tung", dependency)])
      pure [(slice span, path, name, namesType) | (span, SymbolId (SourceModule path) name, namesType) <- sortOn (\(span, _, _) -> spanStart span) (sourceNames program)]
  where
    dependency = "show type two: * { yea: two, nay: two } show bundle pair: * { left: two, right: two } "
    source = "bring dep.tung d let flip: [two; two] ^ {yea ^ nay, nay ^ d~yea} let first: [p: pair; two] ^ p.left flip type line: * { end: line, more: [line; line] } let even: [line; two] ^ {end ^ yea, l more ^ l odd} let odd: [line; two] ^ {end ^ nay, l more ^ l even} "
    slice (SourceSpan start end) = take (end - start) (drop start source)

-- what the editor fadeth in a root, each as its source text.
unusedTests :: [Test]
unusedTests =
  [ expectEq ("unused: " ++ name) (Right expected) (first failureText (unused source))
  | (name, source, expected) <-
      [ ("a bring that nothing useth, with its alias", "bring two.tung bring box.tung b show let a: two ^ yea ", ["bring box.tung b"]),
        ("a qualified name useth its bring", "bring two.tung t show let a: t~two ^ t~yea ", []),
        ("a pattern's constructor useth its bring", "bring two.tung show let a: [two; two] ^ {yea ^ nay, nay ^ yea} ", []),
        ("a re-shown name useth its bring", "bring two.tung show yea ", []),
        ("a yielded name useth its bring", "bring two.tung yield yea ", []),
        ("a chosen bizen useth its bring", "bring two.tung bring turning.tung bring turning_two.tung show let a: two ^ yea turn ", []),
        ("a bizen that is not chosen doth not", "bring two.tung bring turning_two.tung show let a: two ^ yea ", ["bring turning_two.tung"]),
        ("a module that re-showeth names passeth bizens on", "bring two.tung bring turning_two.tung show yea ", []),
        ("one of two brings that show one name sufficeth", "bring two.tung bring again.tung show let a: two ^ yea ", ["bring again.tung"]),
        ("a bring that sheweth more than another replaceth it", "bring two.tung bring again.tung show let a: [two box] ^ yea wrap ", ["bring two.tung"]),
        ("a private let", "bring two.tung let a: two ^ yea show let b: two ^ nay ", ["a"]),
        ("a let that another useth is used", "bring two.tung let a: two ^ yea show let b: two ^ a ", []),
        ("a yielded let is used", "bring two.tung let a: two ^ yea yield a ", []),
        ("a re-shown let is used", "bring two.tung let a: two ^ yea show a ", []),
        ("recursion alone is not a use", "type n: * { zero: n, next: [n; n] } let f: [n; n] ^ {zero ^ zero, a next ^ a f} ", ["f"]),
        ("a call from a peer is a use", "type n: * { zero: n, next: [n; n] } let f: [n; n] ^ {zero ^ zero, a next ^ a g} let g: [n; n] ^ {zero ^ zero, a next ^ a f} show let h: [n; n] ^ g ", []),
        ("a type and a class", "type a: * { make_a: a } class c: [t: *; *] { m: t } ", ["a", "c"]),
        ("a type is used by its constructor", "type a: * { make_a: a } show let b ^ make_a ", []),
        ("a class is used by its member or its bizen", "type a: * { make_a: a } class c: [t: *; *] { m: t } bizen: a c { m ^ make_a } ", []),
        ("a bundle is used by its field", "bring two.tung bundle p: * { left: two } show let f: [@_: two; two] ^ sorry let g: [p; two] ^ {a ^ a.left} ", ["g"]),
        ("a field's receiver is used", "bring two.tung bundle p: * { left: two } let a: p ^ comatch {left ^ yea} show let b: two ^ a.left ", []),
        ("offsets are utf-16", "bring two.tung # 𝟙𝟙\nlet a: two ^ yea ", ["a"])
      ]
  ]
  where
    unused source = do
      let snapshot = sourceSnapshot source
          owner = SourceModule "main.tung"
      compiled <- compileImports Map.empty dependencies (Map.keys dependencies)
      (program, yielded) <- compileSnapshot compiled owner snapshot dependencies
      pure [slice source span | found <- unusedIn compiled owner snapshot program yielded, let span = case found of UnusedBring span _ -> span; UnusedName span _ -> span]
    -- these sources hold astral letters only in the last case.
    slice source (SourceSpan start end) = map snd (takeWhile ((< end) . fst) (dropWhile ((< start) . fst) (zip (scanl (+) 0 (map (\character -> if character > '\xFFFF' then 2 else 1) source)) source)))
    dependencies =
      Map.map
        sourceSnapshot
        ( Map.fromList
            [ ("two.tung", "show type two: * { yea: two, nay: two } "),
              ("box.tung", "show type box: [*; *] { wrap: [@a: *; a; a box] } "),
              ("again.tung", "bring two.tung bring box.tung show two, yea, nay, box, wrap "),
              ("turning.tung", "show class turning: [a: *; *] { turn: [a; a] } "),
              ("turning_two.tung", "bring two.tung bring turning.tung bizen: two turning { a turn ^ a } ")
            ]
        )

replacedFixture :: Library -> Test
replacedFixture library =
  rejectContaining "a replaced fixture cannot retain a cached constructor" "unknown name 'only'" $
    compileWith
      (withModules [("finite/one.tung", "show type 𝟙:* {} ")] library)
      "replaced_fixture.tung"
      """
      bring finite/one.tung
      let value:𝟙 ^ only

      """

tests :: [Test]
tests =
  [ expectEq "shown names are visible bare and qualified" (Right True) $
      checked "bring bool.tung let a:bool ^ yes let b:bool~bool ^ bool~no " [bool],
    expectEq "an alias replaceth the default namespace" (Right True) $
      checked "bring bool.tung truth let a:truth~bool ^ truth~yes " [bool],
    rejectContaining "the default namespace is gone after an alias" "unknown name 'bool~yes'" $
      compile "bring bool.tung truth let a ^ bool~yes " [bool],
    rejectContaining "unshown names stay private" "unknown name 'secret'" $
      compile "bring bool.tung let a ^ secret " [bool],
    rejectContaining "a bare name shown by two modules is ambiguous" "ambiguous name 'yes'" $
      compile "bring bool.tung bring other.tung let a ^ yes " [bool, other],
    rejectContaining "re-export ambiguity nameth visible aliases" "right~yes and left~yes" $
      compile "bring first.tung left bring second.tung right let a ^ yes" [bool, other, ("first.tung", "bring bool.tung show bool~yes"), ("second.tung", "bring other.tung show other~yes")],
    expectEq "qualification resolveth an ambiguous name" (Right True) $
      checked "bring bool.tung bring other.tung let a:bool~bool ^ bool~yes " [bool, other],
    expectEq "a local definition shadoweth a bare import" (Right True) $
      checked "bring bool.tung type mine:* { yes: mine } let a:mine ^ yes " [bool],
    rejectContaining "local names still cannot repeat" "top-level name repeateth" $
      compile "let a ^ * let a ^ * " [],
    expectEq "one module imported twice keepeth one identity" (Right True) $
      checked "bring bool.tung bring wrap.tung let a:bool ^ yes keep " [bool, ("wrap.tung", "bring bool.tung show let keep:[bool; bool] ^ {x ^ x} ")],
    expectEq "a forward assumption is scheduled before its users" (Right True) $
      checked (equalitySource ++ "let proved:[x:T;x = x] ^ =1 axiom T:*") [],
    normalisesTo "later lambda annotations seeth earlier binders" (compile "let shadow ^ identity let identity ^ {shadow:*, x:shadow ^ x}" []) "* shadow *" "*",
    normalisesTo "a later local let doth not hide an earlier global use" (compile "let before ^ (let x ^ later let later ^ +0 yield x) let later ^ +1" []) "before" "+1",
    expectEq "a bizen may precede a helper that useth its class at another type" (Right True) $
      checked "class keeps: [A: *; *] { keep: [A; A] } type a: * { x: a } type b: * { y: b } bizen: b keeps { keep ^ helper } let helper: [b; b] ^ {v ^ match x keep { x ^ v }} bizen: a keeps { v keep ^ v } " [],
    expectEq "an ambiguous name that is no constructor still bindeth a recursive input" (Right True) $
      checked "bring a.tung bring b.tung type nat:* { z: nat, s: [nat; nat] } let count: [n: nat; same: nat; nat] ^ match n { z ^ same, m s ^ m count same } " [("a.tung", "show let same ^ * "), ("b.tung", "show let same ^ * ")],
    rejectContaining "an ambiguous constructor in a pattern is rejected" "ambiguous name 'yes'" $
      compile "bring bool.tung bring other.tung let pick: [bool; bool] ^ { yes ^ no, x ^ x } " [bool, other],
    rejectContaining "a use cycle is rejected" "bring cycle: a.tung -> b.tung -> a.tung" $
      compile "bring a.tung " [("a.tung", "bring b.tung "), ("b.tung", "bring a.tung ")],
    rejectContaining "a missing module is reported" "missing bring" $
      compile "bring missing.tung " [],
    rejectContaining "errors name the module" "in bring 'broken.tung'" $
      compile "bring broken.tung " [("broken.tung", "let bad ^ unknown ")],
    rejectContaining "of two modules that fail, the one brought first is reported" "in bring 'broken.tung'" $
      compile "bring fine.tung bring broken.tung bring worse.tung " [("fine.tung", "show let good ^ *"), ("broken.tung", "bring fine.tung let bad ^ unknown "), ("worse.tung", "let bad ^ unknown ")],
    rejectContaining "show precedeth a declaration" "show must precede" $
      parseSource "show bring bool.tung ",
    rejectContaining "use identity top-level" "bring and show must be top-level" $
      parseSource "let a ^ (bring bool.tung yield *) "
  ]
  where
    bool = ("bool.tung", "show type bool:* { no: bool, yes: bool } let secret ^ * ")
    other = ("other.tung", "show type answer:* { yes: answer } ")

mutualModuleTests :: [Test]
mutualModuleTests =
  [ normalisesTo "shown mutual families retain their own constructors and imported matches" (compile "bring mutual.tung" [mutual]) "mutual~sample parent" "zero_even",
    rejectContaining "an unshown sibling family remaineth private" "unknown name 'odd'" $
      compile "bring mutual.tung let bad ^ odd" [mutual],
    expectEq "declaration cycle diagnostics retain the first name's span" (Right expected) $
      case compileProjectDetailed Map.empty (SourceModule "cycle.tung") "let a:b ^ b let b:* ^ a" Map.empty of
        Left failure -> Right failure
        Right _ -> Left "accepted a declaration cycle",
    -- `helper` meeteth its use of `other` with its own requirement, so its
    -- wait for the module's `child` bizen giveth way to the cycle it closeth.
    accepts "a member use met by its own requirement doth not wait in a cycle" $
      compile
        """
        class parent:[A:*; *] { tag:A }
        class child:[A:*; *] A parent { other:A }
        type box:[A:*; *] { wrap:[A; A box] }
        let helper:[@A:*; @:A child; A box] ^ (other @A) wrap
        bizen:[@A:*; @:A child; (A box) parent] { tag ^ helper }
        bizen:[@A:*; @:A child; (A box) child] { other ^ (tag @A) wrap }
        """
        []
  ]
    ++ [ rejectContaining label "declaration cycle" (compile source [])
       | (label, source) <-
           [ ("a type alias cannot join an inductive cycle", "type a:* { make:[t; a] } let t:* ^ a"),
             ("a class cannot join an inductive cycle", "type a:* { make:[a c; a] } class c:[A:*; *] { witness:a }")
           ]
       ]
  where
    expected = CompileFailure CheckFailure Nothing (Just (SourceSpan 4 5)) "declaration cycle: a -> b" []
    mutual =
      ( "mutual.tung",
        """
        show type even:* { zero_even:even, from_odd:[odd; even] }
        type odd:* { from_even:[even; odd] }
        show let sample:even ^ (zero_even from_even) from_odd
        show let parent:[even; even] ^ {
          zero_even ^ zero_even,
          o from_odd ^ match o { e from_even ^ e }
        }

        """
      )

proofAuditTests :: [Test]
proofAuditTests =
  [ expectEq "proof auditing followeth imported private and re-exported axioms" (Right expected) do
      program <- base
      audited <- auditProof program "proved"
      pure (sortOn fst [(dependencySymbol, dependencyKind) | ProofDependency {..} <- auditDependencies audited]),
    accepts "an axiom policy resolveth a re-export by its visible alias" do
      program <- base
      auditProof program "public_proof" >>= verifyProof program True (Just ["shared~visible"]),
    rejectContaining "allowing a re-exported axiom doth not allow a private dependency" "axiom is not allowed: base.tung::hidden" do
      program <- base
      auditProof program "proved" >>= verifyProof program True (Just ["shared~visible"])
  ]
  where
    base = compile source modules
    expected = sortOn fst [(SymbolId (SourceModule "base.tung") name, AxiomDependency) | name <- ["hidden", "visible"]]
    source =
      """
      bring forward.tung shared
      let proved:ℕ ^ shared~visible shared~exposed
      let public_proof:ℕ ^ shared~visible
      """
    modules =
      [ ( "base.tung",
          """
          axiom hidden:ℕ
          show axiom visible:ℕ
          axiom unused:ℕ
          let helper:ℕ ^ hidden
          show let exposed:[ℕ;ℕ] ^ {_ ^ helper}
          """
        ),
        ("forward.tung", "bring base.tung source show source~exposed show source~visible")
      ]

cachedTests :: [Test]
cachedTests =
  [ expectEq "conflicting cached dependencies cannot prove an empty type" (Right expected) do
      cached <- cache "show type tag:* {}" "show type empty:* {} show let explode:[tag;empty] ^ {}"
      case compileProjectDetailed cached RootModule "bring a.tung bring b.tung let impossible:b~empty ^ a~value b~explode" Map.empty of
        Left failure -> Right failure
        Right _ -> Left "accepted conflicting cached dependencies",
    expectEq "an identical cached diamond keepeth its checked identities" (Right True) do
      cached <- cache inhabited "show let keep:[tag;tag] ^ {x ^ x}"
      program <- compileProjectWith cached RootModule "bring a.tung bring b.tung let answer ^ a~value b~keep" Map.empty
      sameNormalIn program "answer" "a~value"
  ]
  where
    expected = CompileFailure CheckFailure Nothing (Just (SourceSpan 19 20)) "conflicting definition of 'tag' in bring 'b.tung'" []
    inhabited = "show type tag:* { only:tag }"
    cache dependency source = do
      left <- compileProject (SourceModule "a.tung") "bring dep.tung show let value:tag ^ only" (Map.singleton "dep.tung" inhabited)
      right <- compileProject (SourceModule "b.tung") ("bring dep.tung " ++ source) (Map.singleton "dep.tung" dependency)
      pure (Map.fromList [("a.tung", left), ("b.tung", right)])

compile :: String -> [(String, String)] -> Either String SourceProgram
compile source modules = compileProject (SourceModule "root.tung") source (Map.fromList modules)

checked :: String -> [(String, String)] -> Either String Bool
checked source modules = True <$ compile source modules

-- every acyclic import graph over three modules, as the edges `(importer,
-- imported)` with the importer later.
graphs :: [[(Int, Int)]]
graphs = foldr (\edge rest -> rest ++ map (edge :) rest) [[]] [(1, 0), (2, 0), (2, 1)]

-- each module declareth a type, a class and its bizen, a shown value, a
-- private name every module shareth, and a qualified re-export of each
-- import's value. the root useth every module. declarations and imports are
-- written forward and reversed; every qualified chain must still normalise
-- to its source, and the root's types must render alike.
generatedGraph :: [(Int, Int)] -> Test
generatedGraph edges = expectEq ("generated module graph " ++ show edges) (Right True) do
  -- rendered types name modules by the root's namespaces, so orderings are
  -- compared within one aliasing.
  outcomes <- traverse (\aliased -> traverse build [(declarations, imports, aliased) | declarations <- [id, reverse], imports <- [id, reverse]]) [False, True]
  if all agree outcomes then Right True else Left ("orderings disagree: " ++ show outcomes)
  where
    name index = "m" ++ show index
    path index = name index ++ ".tung"
    imported index = [target | (importer, target) <- edges, importer == index]
    module' order index =
      let declarations =
            [ "show type t" ++ show index ++ ": * { c" ++ show index ++ ": t" ++ show index ++ " }",
              "show class h" ++ show index ++ ": [A: *; *] { pick" ++ show index ++ ": [A; A] }",
              "bizen: t" ++ show index ++ " h" ++ show index ++ " { x pick" ++ show index ++ " ^ x }",
              "show let v" ++ show index ++ ": t" ++ show index ++ " ^ c" ++ show index ++ " pick" ++ show index,
              "let secret ^ *"
            ]
              ++ ["show let r" ++ show target ++ ": " ++ name target ++ "~t" ++ show target ++ " ^ " ++ name target ++ "~v" ++ show target | target <- imported index]
       in intercalate "\n" (["bring " ++ path target | target <- imported index] ++ order declarations)
    agree = \case
      first : rest -> all (== first) rest
      [] -> True
    -- an aliased root nameth each module by another namespace.
    space aliased index = if aliased then "a" ++ show index else name index
    build (declarationOrder, importOrder, aliased) = do
      let modules = [(path index, module' declarationOrder index) | index <- [0 :: Int .. 2]]
          value index = space aliased index ++ "~v" ++ show (index :: Int)
          root = intercalate "\n" (importOrder ["bring " ++ path index ++ (if aliased then " " ++ space aliased index else "") | index <- [0 :: Int .. 2]] ++ ["let answer ^ (" ++ value 0 ++ " both " ++ value 1 ++ ") both " ++ value 2])
          chains = [(space aliased importer ++ "~r" ++ show target, space aliased target ++ "~v" ++ show target) | (importer, target) <- edges]
      program <- compile (root ++ "\ntype pair: [A: *; B: *; *] { both: [A; B; A pair B] }") modules
      same <- traverse (uncurry (sameNormalIn program)) chains
      if and same then traverse (typeOfName program) ["answer"] else Left ("a re-export lost its identity in " ++ show edges)
