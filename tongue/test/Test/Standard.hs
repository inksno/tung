-- library registry, dependency, ownership, export, and type-checking invariants.
-- the graph must be acyclic, dependencies may not import ground, and each source
-- owneth at most one algebraic data declaration.
module Test.Standard (group) where

import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import System.FilePath (normalise, takeBaseName, takeDirectory)
import Test.Harness (Test, expectEq, filesWithExtension, typeErrWith, typeOkWith)
import Test.Harness qualified as Harness
import Test.QuickCheck qualified as QuickCheck
import Test.Support (Library, accepts, auditingModule, axiomFree, axiomFreeIn, compileWith, eraseLevels, libraryModule, loadLibrary, normalisesAll, normalisesTo, rejectContaining, sameNormalIn)
import Tung
import Tung.Core qualified as Core
import Tung.Source qualified as Source

group :: IO [Test]
group = do
  files <- readLibraryImportFiles "." >>= either fail pure
  imports <- readLibraryImports "." >>= either fail pure
  registry <- registryCase files
  loaded <- loadedSourcesCase files imports
  -- every module is checked once, including disconnected cycles and private bodies.
  library <- loadLibrary (Map.keys imports)
  pure $
    registry
      : loaded
      : noUmbrellaDependencyCase files
      : groundEffectExportsCase imports
      : systemExplicitCase imports
      : runnerEffectsCase imports
      : primitiveCatalogueCase imports
      : classLayoutCase files
      : inheritedMembersCase files
      : classicalImportCase files
      : equalityCases library
      ++ soundnessCases library
      ++ accessibleCases library
      ++ yonedaCases library
      ++ truncateCases library
      ++ raiseCases library
      ++ quotientCases library
      ++ topologyCases library
      ++ lawCases library
      ++ categoryCases library
      ++ concreteCases library
      ++ moduleCases library
      ++ carrierCases library
      ++ groupCases library
      ++ classicalCases library
      ++ polynomialCases library
      ++ calculusCases library
      ++ ruleCases library
      ++ functionCases library
      ++ orderCases library
      ++ moduloCases library
      ++ linearCases library
      ++ setCases library
      ++ rationalCases library
      ++ realCases library
      ++ numberCases library
      ++ [oneDataTypeCase files]

equalityCases :: Library -> [Test]
equalityCases library =
  [ expectEq "is helpers compute on reflection" (Right [True, True, True]) do
      program <- compile "let same:[x:ℤ; ℤ] ^ x"
      traverse
        (\expression -> sameNormalIn program expression "=1 @ℤ @+1")
        [ "(=1 @ℤ @+1) =¨ same",
          "(=1 @ℤ @+1) =/",
          "(=1 @ℤ @+1) =· (=1 @ℤ @+1)"
        ],
    accepts "library identity supporteth arbitrary types and dependent transport" $
      compile
        """
        let reflect_value:[@A:*; x:A; x = x] ^ =1
        let reflect_type:[@A:*; A = A] ^ =1
        let shift_type:[@A:*; @B:*; =1:A = B; A; B] ^ {x ^ x}
        let shift_value:[@A:*; @a:A; @b:A; @P:[A;*]; p:a = b; value:a P; b P] ^ p rewrite value
        """,
    rejectContaining "transit requireth matching middle endpoints" "cannot unify" $
      compile "let bad ^ (=1 @ℤ @+1) =· (=1 @ℤ @+2)"
  ]
  where
    compile source = compileWith library "is_test.tung" ("bring equal.tung " ++ source)

-- classical laws use the axiom `peirce` alone, and the refutation of the
-- unrestricted law useth none.
classicalCases :: Library -> [Test]
classicalCases library =
  [ expectEq "every classical theorem resteth on peirce's law alone" (replicate (length theorems) (Right ["peirce"])) (map axioms theorems),
    axiomFree "double negation of every type is refuted with no axiom" program ["¬_¬_type_¬"],
    rejectContaining "peirce's law needeth a proposition" "unify" $
      compileWith library "classical_test.tung" "bring finite/two.tung bring homotopy/path.tung bring equal.tung bring logic/classical.tung let bad: [((𝟚 ¬) ¬); 𝟚] ^ {f ^ {a, _ ^ a ≡1} ¬_¬ f}"
  ]
  where
    program = libraryModule library "logic/classical.tung"
    axioms name = do
      checked <- program
      map Source.dependencyName . Source.auditDependencies <$> Source.auditProof checked name
    theorems = ["clavius", "¬_¬", "∨_¬", "contrapose", "→_∨", "¬_→_∧", "¬_∧_∨", "→_∨_→", "¬_all", "drinker", "=_decide"]

-- canonical finite sets prove their laws in identity, with no added assumptions.
setCases :: Library -> [Test]
setCases library =
  [ axiomFree "finite set laws have no holes or axioms" (compile laws) ["join_commute", "meet_commute", "join_associate", "distribute", "least", "equal_sound"],
    normalisesAll
      "finite sets normalise order, repetition, and empty joins"
      (compile values)
      [ ("left", "right"),
        ("left to @(𝟚 list)", "nay ‥ (yea ‥ list~∅)"),
        ("left ⊔ right", "left"),
        ("left ⊓ right", "left"),
        ("⟂ ⊔ left", "left"),
        ("(left set~∖ (yea set~singleton)) to @(𝟚 list)", "nay ‥ list~∅")
      ],
    rejectContaining "finite sets need a lawful element order" "order_total_decidable" $
      compile "type token:* { only:token } let bad:token set ^ ⟂",
    rejectContaining "the raw finite set constructor stayeth private" "unknown name 'ordered'" $
      compile "let bad ^ list~∅ ordered",
    rejectContaining "distinct finite sets cannot be proved identical" "cannot unify" $
      compile "let bad:(yea set~singleton) = (nay set~singleton) ^ =1"
  ]
  where
    compile source = compileWith library "set_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring collection/set.tung
      bring collection/list.tung
      bring finite/two.tung
      bring class/hath_contain.tung
      bring class/hath_equal_computed.tung
      bring class/hath_to.tung
      bring order/hath_bottom.tung
      bring order/hath_join.tung
      bring order/hath_meet.tung
      bring order/order_total_decidable.tung
      bring order/semilattice_lower.tung
      bring order/semilattice_upper.tung
      bring order/semilattice_upper_bounded.tung
      bring order/lattice_distributive.tung
      bring class/equal_computed_to_equal.tung
      bring equal.tung
      """
    values =
      """
      let left ^ (yea ‥ (nay ‥ (yea ‥ list~∅))) to @(𝟚 set)
      let right ^ (⟂ set~put nay) set~put yea
      """
    laws =
      """
      let join_commute:[@A:*; @:A order_total_decidable; a:A set; b:A set; (a ⊔ b) = (b ⊔ a)] ^ a ⊔_commute b
      let meet_commute:[@A:*; @:A order_total_decidable; a:A set; b:A set; (a ⊓ b) = (b ⊓ a)] ^ a ⊓_commute b
      let join_associate:[@A:*; @:A order_total_decidable; a:A set; b:A set; c:A set; ((a ⊔ b) ⊔ c) = (a ⊔ (b ⊔ c))] ^ a ⊔_⊔ b c
      let distribute:[@A:*; @:A order_total_decidable; a:A set; b:A set; c:A set; (a ⊓ (b ⊔ c)) = ((a ⊓ b) ⊔ (a ⊓ c))] ^ a ⊓_⊔ b c
      let least:[@A:*; @:A order_total_decidable; a:A set; (⟂ ⊔ a) = a] ^ a ⟂_⊔
      let equal_sound:[@A:*; @:A order_total_decidable; a:A set; b:A set; (a ≍ b) = yea; a = b] ^ a ≍_= b
      """

-- canonical rationals prove their field, order, and metric laws with no axioms.
rationalCases :: Library -> [Test]
rationalCases library =
  [ axiomFree "rational field, order, and margin laws have no holes or axioms" (compile laws) ["add_associate", "distribute", "reciprocate_back", "order_sound", "equal_sound", "margin"],
    normalisesAll
      "rationals reduce to lowest terms and compute field and floor operations"
      (compile "")
      [ ("+6 ratio 7", "+3 ratio 3"),
        ("((-6) ratio 7) numerator", "-3"),
        ("((-6) ratio 7) denominator", "4"),
        ("(+1 ratio 1) + (+1 ratio 2)", "+5 ratio 5"),
        ("(+4 ratio 8) /· (+2 ratio 2)", "+3 ratio 1"),
        ("zero /· (+2 ratio 2)", "+0 ratio 0"),
        ("((-7) ratio 2) ⌊", "-3"),
        ("2.5 ⌊", "+2 some"),
        ("((-7) ratio 2) ⌈", "-2"),
        ("(+7 ratio 2) ⌈", "+3"),
        ("(+6 ratio 2) ⌈", "+2"),
        ("(+1 ratio 1) ‖_⌈", "1"),
        ("(+6 ratio 2) to @(ℤ option)", "+2 some"),
        ("((-5) ratio 3) to @string", "'-5/4'")
      ],
    rejectContaining "the raw rational constructor stayeth private" "unknown name 'reduced'" $
      compile "let bad ^ +1 reduced 0 only",
    rejectContaining "distinct reduced rationals cannot be proved identical" "cannot unify" $
      compile "let bad: (+1 ratio 1) = (+1 ratio 2) ^ =1",
    rejectContaining "zero hath no reciprocal" "cannot unify" $
      compile "let bad: ((zero /) · zero) = (one @ℚ) ^ zero /_· =1"
  ]
  where
    compile source = compileWith library "rational_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring algebra/ring_division.tung
      bring algebra/field.tung
      bring algebra/hath_add.tung
      bring algebra/hath_divide.tung
      bring algebra/hath_multiply.tung
      bring algebra/hath_one.tung
      bring algebra/hath_reciprocate.tung
      bring algebra/hath_zero.tung
      bring algebra/monoid_add.tung
      bring algebra/semigroup_add.tung
      bring algebra/semiring.tung
      bring class/equal_computed_to_equal.tung
      bring class/hath_equal_computed.tung
      bring class/hath_to.tung
      bring order/hath_order_computed.tung
      bring order/order_decidable.tung
      bring equal.tung
      bring number/integer.tung
      bring number/natural.tung
      bring type/option.tung
      bring algebra/hath_ceiling.tung
      bring algebra/hath_floor.tung
      bring number/rational.tung
      bring type/string/building.tung
      bring finite/two.tung
      """
    laws =
      """
      let add_associate: [a: ℚ; b: ℚ; c: ℚ; ((a + b) + c) = (a + (b + c))] ^ a +_+ b c
      let distribute: [a: ℚ; b: ℚ; c: ℚ; (a · (b + c)) = ((a · b) + (a · c))] ^ a ·_+ b c
      let reciprocate_back: [a: ℚ; p: a ≠ zero; ((a /) · a) = one] ^ a /_· p
      let reciprocate_zero: (zero /) = (zero @ℚ) ^ zero_/
      let order_sound: [a: ℚ; b: ℚ; (a ⊑ b) = yea; (b ⊑ a) = yea; a = b] ^ a ⊑_= b
      let equal_sound: [a: ℚ; b: ℚ; (a ≍ b) = yea; a = b] ^ a ≍_= b
      let margin: [a: ℚ; b: ℚ; [k: ℕ; (a ⊑ (b + (k unit))) = yea]; (a ⊑ b) = yea] ^ a ⊑_by_margin b
      """

-- regular cauchy reals prove constructive order, apartness, field, limit, and
-- distributive-lattice laws with no axioms; the lattice laws use `extend`,
-- which paths prove.
realCases :: Library -> [Test]
realCases library =
  [ axiomFree "constructive real ring, apartness, field, and limit theorems use no axioms" (compile laws) ["order_transit", "add_associate", "distribute", "cotransitive", "tight", "reciprocal", "archimedean_bound", "completeness"],
    axiomFree "real sequence extensionality and lattice laws use no axioms" (compile latticeLaws) ["join_commute", "distribute_lattice", "multiply_commute"],
    normalisesAll
      "real and complex operations compute rational approximations"
      (compile "")
      [ ("(((+1 ratio 1) to @ℝ) + ((+1 ratio 2) to @ℝ)) approximate 0", "+5 ratio 5"),
        ("(((+2 ratio 2) to @ℝ) · ((+3 ratio 3) to @ℝ)) approximate 0", "+1 ratio 1"),
        ("((+2 to @ℝ) reciprocate (comatch { step ^ 1, gap ^ =1 } inject₁)) approximate 0", "+1 ratio 1"),
        ("((2 to @ℝ) ⊓ (3 to @ℝ)) approximate 0", "2 to @ℚ"),
        ("((2 to @ℝ) ⊔ (3 to @ℝ)) approximate 0", "3 to @ℚ"),
        ("(((3 to @ℝ) +i (4 to @ℝ)) ‖) approximate 0", "25 to @ℚ")
      ],
    rejectContaining "the raw real constructor stayeth private" "unknown name 'real_sequence~make'" $
      compile "bring number/real_sequence.tung let bad ^ {_: ℕ ^ zero} real_sequence~make",
    rejectContaining "reals claim no decidable partial order" "order_decidable" $
      compile "let need_order: [@A: *; @: A order_decidable; A; A] ^ {a ^ a} let bad ^ need_order @ℝ (zero @ℝ)",
    rejectContaining "reals have `⊓` but claim no semilattice" "semilattice_lower" $
      compile "let need_laws: [@A: *; @: A semilattice_lower; A; A] ^ {a ^ a} let bad ^ need_laws @ℝ (zero @ℝ)",
    rejectContaining "reals claim no unguarded total reciprocal" "hath_/" $
      compile "let bad ^ (zero @ℝ) /",
    rejectContaining "a real reciprocal requireth apartness from zero" "cannot unify" $
      compile "let bad: (zero @ℝ) < zero ^ comatch { step ^ 0, gap ^ =1 }",
    rejectContaining "a non-regular sequence cannot build a real" "cannot unify" $
      compile "let bad: ℝ ^ {n: ℕ ^ n to @ℚ} from_sequence {_, _ ^ =1}",
    axiomFree "the real quotient's ring laws hold in = and use no axioms" (compile quotientLaws) ["add_commute", "negate_multiply", "inside_add"],
    normalisesAll
      "rational distance and inner product compute"
      (compile spaces)
      [ ("(1 to @ℚ) distance (4 to @ℚ)", "3 to @ℚ"),
        ("(4 to @ℚ) distance (1 to @ℚ)", "3 to @ℚ"),
        ("(2 to @ℚ) inner (3 to @ℚ)", "6 to @ℚ")
      ],
    axiomFree "rational normed, distance, and inner product laws use no axioms" (compile (spaces ++ spaceLaws)) ["distance_unique", "inner_unique", "norm_scale", "banach_distance"],
    rejectContaining "the rationals have no banach instance" "no bizen" $
      compile (spaces ++ "let bad: [s: [ℕ; ℚ]; ok: s banach~cauchy @ℚ; ℚ] ^ s banach~limit ok")
  ]
  where
    compile source = compileWith library "real_test.tung" (imports ++ "\n" ++ source)
    spaces = "bring algebra/banach.tung\nbring algebra/hath_inner.tung\nbring algebra/module.tung\nbring class/hath_distance.tung\nbring algebra/normed.tung\n"
    spaceLaws =
      """
      let distance_unique: [a: ℚ; b: ℚ; at_zero: (a distance b) = zero; a = b] ^ a distance_zero b at_zero
      let inner_unique: [a: ℚ; at_zero: (a inner a) = zero; a = zero] ^ a inner_zero at_zero
      let norm_scale: [r: ℚ; a: ℚ; ((r ∘ a) ‖) = ((r ‖) · (a ‖))] ^ r ∘_‖ a
      let banach_distance: [@R: *; @M: *; @: R banach M; a: M; b: M; (a distance b) = (b distance a)] ^ a distance_commute b
      let metric_cauchy: [@M: *; @: M hath_distance ℚ; s: [ℕ; M]; *] ^ s banach~cauchy @ℚ
      """
    -- `+_commute` and `-_·` reach the quotient's `ring` bizen; `inside_add`
    -- computeth through `map₂`.
    quotientLaws =
      """
      bring algebra/ring.tung
      bring algebra/semiring.tung
      bring homotopy/quotient.tung
      bring number/real_quotient.tung
      let add_commute: [a: ℝ quotient ≈; b: ℝ quotient ≈; (a + b) = (b + a)] ^ a semiring~+_commute b
      let negate_multiply: [a: ℝ quotient ≈; b: ℝ quotient ≈; ((a -) · b) = ((a · b) -)] ^ a -_· b
      let inside_add: [a: ℝ; b: ℝ; ((a inside) + (b inside)) = ((a + b) inside)] ^ =1
      """
    imports =
      """
      bring algebra/hath_add.tung
      bring algebra/hath_multiply.tung
      bring algebra/hath_one.tung
      bring algebra/hath_negate.tung
      bring algebra/hath_reciprocate.tung
      bring algebra/hath_zero.tung
      bring algebra/hath_norm.tung
      bring class/hath_to.tung
      bring order/hath_join.tung
      bring order/hath_meet.tung
      bring order/lattice_distributive.tung
      bring order/order_decidable.tung
      bring order/preorder.tung
      bring order/semilattice_lower.tung
      bring order/semilattice_upper.tung
      bring equal.tung
      bring number/complex.tung
      bring number/integer.tung
      bring logic/or.tung
      bring number/rational.tung
      bring number/real_sequence.tung
      bring number/real.tung
      bring finite/two.tung
      """
    laws =
      """
      let order_transit: [a: ℝ; b: ℝ; c: ℝ; a ≤ b; b ≤ c; a ≤ c] ^ {ab, bc ^ ab ≤· @ @ @a @b @c bc}
      let add_associate: [a: ℝ; b: ℝ; c: ℝ; ((a + b) + c) ≈ (a + (b + c))] ^ a +_+_≈ b c
      let distribute: [a: ℝ; b: ℝ; c: ℝ; (a · (b + c)) ≈ ((a · b) + (a · c))] ^ a ·_+_≈ b c
      let cotransitive: [a: ℝ; b: ℝ; c: ℝ; a real~< c; (a real~< b) ∨ (b real~< c)] ^ a <_split b c
      let tight: [a: ℝ; b: ℝ; (a apart b) ¬; a ≈ b] ^ a apart_tight b
      let reciprocal: [a: ℝ; p: a apart zero; (a · (a reciprocate p)) ≈ one] ^ a ·_reciprocate_≈ p
      let archimedean_bound: [a: ℝ; (a ‖) ≤ ((a cap) to @ℝ)] ^ a archimedean
      let completeness: [s: [ℕ; ℝ]; ok: s cauchy; n: ℕ; (((n s) -+ (s limit ok)) ‖) ≤ ((n rational~unit) to @ℝ)] ^ s limit_converge ok n
      """
    latticeLaws =
      """
      let join_commute: [a: ℝ; b: ℝ; (a ⊔ b) = (b ⊔ a)] ^ a real_sequence~⊔_commute b
      let distribute_lattice: [a: ℝ; b: ℝ; c: ℝ; (a ⊓ (b ⊔ c)) = ((a ⊓ b) ⊔ (a ⊓ c))] ^ a real_sequence~⊓_⊔ b c
      let multiply_commute: [a: ℝ; b: ℝ; (a · b) = (b · a)] ^ a ·_commute b
      """

-- each ℕ host operation computeth natively on literals and unfoldeth its
-- structural model otherwise; the two must agree, and proofs may use the model.
numberCases :: Library -> [Test]
numberCases library =
  [ agreement "ℕ" (libraryModule library "number/natural.tung") ["equal_computed", "at_most_computed", "add", "subtract", "multiply", "divide_remainder"] (0, 12) (show :: Int -> String),
    agreement "ℤ" (libraryModule library "number/integer.tung") ["equal_computed", "at_most_computed", "add", "subtract", "multiply", "divide_remainder"] (-12, 12) signed,
    agreement "unicode" (libraryModule library "type/unicode.tung") ["equal_computed", "at_most_computed"] (0, 3) (\index -> ['`', characters !! index]),
    agreement "string" (libraryModule library "type/string/building.tung") ["equal_string", "at_most_string", "join_string"] (0, 40) (\index -> "'" ++ spelled index ++ "'"),
    accepts "a modelled operation is proved by computation and by induction" $
      compileWith library "natural_proof.tung" proofs,
    normalisesAll
      "sums, powers, choices, and least divisors compute on literals"
      (counted "")
      [("5 Σ {i ^ i}", "10"), ("10 ↑ 2", "1024"), ("5 !", "120"), ("5 choose 2", "10"), ("91 divisor_least", "7"), ("3 prime_above", "7")],
    accepts "the counting, prime, and diagonal theorems apply at concrete values" $
      counted theorems,
    normalisesAll
      "prime factors compute in increasing order"
      (factored "")
      [("360 factors", "2 ‥ (2 ‥ (2 ‥ (3 ‥ (3 ‥ (5 ‥ list~∅)))))"), ("97 factors", "97 ‥ list~∅"), ("1 factors", "list~∅ @ℕ"), ("0 factors", "list~∅ @ℕ")],
    axiomFree "the fundamental theorem of arithmetic useth no axiom" (factored factorings) ["whole", "ordered", "other"],
    rejectContaining "zero is no product of primes" "cannot unify" $
      factored "let bad ^ 0 fundamental_theorem =1",
    rejectContaining "factors with another product are not the same primes" "cannot unify" $
      factored "let bad: [l₀, l₁: ℕ list; l₀ are_prime; l₁ are_prime; (l₀ to @(ℕ bag)) = (l₁ to @(ℕ bag))] ^ {l₀, l₁, p, q ^ l₀ unique l₁ p q =1}",
    rejectContaining "a wrong sum is rejected" "cannot unify" $
      counted "let bad: (4 Σ {i ^ i}) = 7 ^ =1",
    rejectContaining "no number reacheth the diagonal subset" "cannot unify" $
      counted "let bad: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) = (f diagonal ∁)] ^ =1",
    axiomFreeIn library "products over the numbers below a bound use no axiom" "finite/natural_below_product.tung" ["∏_agree", "∏_one", "∏_·", "∏_map"],
    accepts "a product below a bound computeth" $
      below "let factorial: (4 ∏ {i: 4 natural_below ^ (i to @ℕ) natural~next}) = 24 ^ =1",
    rejectContaining "a wrong product below a bound is rejected" "cannot unify" $
      below "let bad: (4 ∏ {i: 4 natural_below ^ (i to @ℕ) natural~next}) = 23 ^ =1"
  ]
  where
    agreement label models operations range literal =
      Harness.propertyTest ("property: each " ++ label ++ " model agreeth with its native operation") $
        QuickCheck.forAll ((,,) <$> QuickCheck.elements operations <*> QuickCheck.choose range <*> QuickCheck.choose range) \(operation, left, right) ->
          let native = literal left ++ " " ++ operation ++ " " ++ literal right
           in QuickCheck.counterexample native ((models >>= \program -> agrees program operation (literal left) (literal right) native) QuickCheck.=== Right True)
    signed :: Int -> String
    signed value = (if value < 0 then "" else "+") ++ show value
    -- scalars from several planes, so code-point order is exercised.
    characters = "zλ😀a"
    spelled 0 = ""
    spelled index = characters !! ((index - 1) `mod` 4) : spelled ((index - 1) `div` 4)
    -- on literals, source checking computeth natively, so the hidden model is
    -- applied in the kernel.
    agrees program operation left right native = do
      -- a host binding and its model share universe parameters.
      (symbol, levels) <-
        Source.normaliseSourceExpression program operation >>= \case
          Core.Global symbol levels -> Right (symbol, levels)
          other -> Left ("not a global: " ++ show other)
      m <- Source.normaliseSourceExpression program left
      n <- Source.normaliseSourceExpression program right
      modelled <- Core.normalise (Source.sourceEnvironment program) (Core.Apply Core.Explicit (Core.Apply Core.Explicit (Core.Global (modelSymbol symbol) levels) m) n)
      expected <- Source.normaliseSourceExpression program native
      pure (eraseLevels modelled == eraseLevels expected)
    proofs =
      """
      bring number/natural.tung
      bring algebra/hath_add.tung
      bring equal.tung
      let right_zero: [n: ℕ; (n + 0) = n] ^ =1
      let left_zero: [n: ℕ; (0 + n) = n] ^
        match n {
          0 ^ =1,
          k next ^ (k left_zero) =¨ {x: ℕ ^ x next}
        }
      """
    below = bringing library ["class/hath_to", "equal", "finite/natural_below", "finite/natural_below_product", "number/natural"]
    counted source = compileWith library "counting_test.tung" (counting ++ source)
    factored source = compileWith library "arithmetic_test.tung" (counting ++ "bring class/hath_to.tung bring collection/bag.tung bring collection/list.tung bring logic/and.tung bring number/arithmetic.tung bring class/functor/catamorphism.tung " ++ source)
    factorings =
      """
      let whole: [n: ℕ; 0<: 0 < n; ((n factors) …·) = n] ^ n factors_…· 0<
      let ordered: [b: ℕ bag; ((b bag~put 2) bag~put 3) = ((b bag~put 3) bag~put 2)] ^ b put_put 2 3
      let other: [n: ℕ; 0<: 0 < n; l: ℕ list; l_are_prime: l are_prime; equal: (l …·) = n; (l to @(ℕ bag)) = ((n factors) to @(ℕ bag))] ^
        l (((n fundamental_theorem 0<) project₁) project₁) l_are_prime equal
      """
    counting =
      """
      bring algebra/hath_add.tung
      bring algebra/hath_multiply.tung
      bring order/complement.tung
      bring logic/diagonal.tung
      bring equal.tung
      bring number/natural.tung
      bring finite/natural_below.tung
      bring algebra/power.tung
      bring number/natural_binomial.tung
      bring number/natural_division.tung
      bring number/natural_sum.tung
      bring logic/or.tung
      bring collection/powerset.tung
      bring finite/zero.tung

      """
    theorems =
      """
      let twice: ((5 Σ {i ^ i}) · 2) = (4 · 5) ^ 4 gauss
      let cube: (3 ↑ (1 + 2)) = (4 Σ {k ^ (3 choose k) · ((k ↑ 1) · ((3 ∸ k) ↑ 2))}) ^ 1 binomial 2 3
      let beyond: [n: ℕ; n < (n prime_above)] ^ n prime_above_above
      let split: [n: ℕ; a: ℕ; b: ℕ; held: (n prime_above) ∣ (a · b); ((n prime_above) ∣ a) ∨ ((n prime_above) ∣ b)] ^ (n prime_above) euclid a b (n prime_above_prime) held
      let apart: [c: ℕ; held: 9 ∣ (4 · c); 9 ∣ c] ^ 4 coprime_∣ 9 c =1 held
      let crowded: [f: [2 natural_below; 1 natural_below]; inject: [i: 2 natural_below; j: 2 natural_below; (i f) = (j f); i = j]; 𝟘] ^ 1 pigeonhole f inject
      let missed: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) ≠ (f diagonal ∁)] ^ f cantor a
      """

-- the yoneda and coyoneda round trips compute for `option`, a functor on
-- the fallback category of functions; yoneda's transformation direction
-- needeth naturality, coyoneda's other direction needeth quotients, and
-- false round trips are rejected.
yonedaCases :: Library -> [Test]
yonedaCases library =
  [ normalisesTo "lifting a value and taking it back computeth to the value" (yoneda "") "((+3 some) (lift @ @(option to_⟶))) unlift" "+3 some",
    accepts "a proved round trip computeth to =1" $
      yoneda "let back: (((+3 some) (lift @ @(option to_⟶))) unlift) = (+3 some) ^ (+3 some) (unlift_lift @ @(option to_⟶))",
    rejectContaining "a transformation without naturality is not the lift of its value" "cannot unify" $
      yoneda "let bad: [n: option yoneda ℤ; ((n unlift) (lift @ @(option to_⟶))) = @(option yoneda ℤ) n] ^ =1",
    accepts "a value's lift is a natural transformation from hom_⟶" $
      yoneda "bring oid/category/natural.tung let natural_lift: [v: ℤ option; (ℤ hom_⟶) ⟹ (option to_⟶)] ^ v lift_⟹",
    accepts "a natural transformation's components are the lift of its value" $
      yoneda "bring oid/category/natural.tung let back: [n: (ℤ hom_⟶) ⟹ (option to_⟶); ((→1 (ℤ n.main)) (lift @ @(option to_⟶))) = @(option yoneda ℤ) {@b ^ b n.main}] ^ n lift_unlift",
    rejectContaining "lifting doth not give the value under another function" "cannot unify" $
      yoneda "let bad: [v: ℤ option; ({x ^ x + +1} (v (lift @ @(option to_⟶)))) = v] ^ v (unlift_lift @ @(option to_⟶))",
    accepts "coyoneda mappeth a type that hath no functor" $
      coyoneda "type twice: [A: *; *] { twice_of: [A; A; A twice] } let changed: twice coyoneda string ^ ((+1 twice_of +2) coyoneda~lift) ¨ (to @string)",
    normalisesTo "coyoneda unlifteth after composed changes" (coyoneda "let changed ^ (((+1 some) coyoneda~lift) ¨ {x ^ x + +1}) ¨ {x ^ x + +1}") "changed (coyoneda~unlift @ @(option functor~to_⟶))" "+3 some",
    normalisesTo "a coyoneda round trip computeth to the value" (coyoneda "") "((+3 some) coyoneda~lift) (coyoneda~unlift @ @(option functor~to_⟶))" "+3 some",
    rejectContaining "a coyoneda is not the lift of its unlift without quotients" "cannot unify" $
      coyoneda "let bad: [c: option coyoneda ℤ; ((c (coyoneda~unlift @ @(option functor~to_⟶))) coyoneda~lift) = c] ^ =1"
  ]
  where
    -- both modules show `lift` and `unlift`, so a case bringeth one of them,
    -- and `coyoneda.tung`'s `to_⟶` meeteth functor's.
    yoneda = compile "yoneda"
    coyoneda = compile "coyoneda"
    compile name source = compileWith library "yoneda_test.tung" ("bring type/option.tung bring often.tung bring class/functor.tung bring oid/category.tung bring oid/category/" ++ name ++ ".tung " ++ source)

-- a truncation computeth on `inside`, joineth any two values, and giveth up
-- a value only for a type whose values are all joined.
truncateCases :: Library -> [Test]
truncateCases library =
  [ normalisesAll "a truncation mappeth and bindeth on inside" (compile "") [("(+1 inside) ¨ {a ^ a + +1}", "+2 inside"), ("(+1 inside) bind {a ^ (a + +1) inside}", "+2 inside")],
    accepts "any two truncated values are equal" $
      compile "let same: (+1 inside) = (+2 inside) ^ squash_=",
    accepts "a truncation is matched into a truncation by rows" $
      compile "let twice: [ℤ truncate; ℤ truncate] ^ {a inside ^ (a + a) inside, i (a squash b) ^ i ((a twice) squash (b twice))}",
    rejectContaining "a truncation's row keepeth no witness" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ^ {a inside ^ a, i (a squash b) ^ 0}",
    rejectContaining "a truncation is not left without joining" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ^ {t ^ t out {a, _ ^ {_ ^ a}} {a ^ a}}"
  ]
  where
    compile source = compileWith library "truncate_test.tung" ("bring often.tung bring homotopy/truncate.tung " ++ source)

-- a raise holdeth a value in any higher universe and giveth it back. its
-- written levels travel to importers, whose display nameth them.
raiseCases :: Library -> [Test]
raiseCases library =
  [ normalisesTo "a raised value unwrappeth to itself" (compile "") "(+1 make) unmake" "+1",
    accepts "a raise putteth a type beside types of a higher universe" $
      compile "let types: (* @1) list ^ >{‥, *, ℤ raise, list~∅}",
    rejectContaining "a type is not in a higher universe unraised" "inconsistent universe constraints" $
      compile "let types: (* @1) list ^ >{‥, *, ℤ, list~∅}",
    expectEq "an importer showeth a raise's written levels" (Right ["[* @u; * @(u ⊔ v)]", "[@A: * @u; A; A raise~raise]"]) do
      program <- compile ""
      traverse (Source.typeOfName program) ["raise", "make"]
  ]
  where
    compile source = compileWith library "raise_test.tung" ("bring often.tung bring collection/list.tung bring level/raise.tung " ++ source)

-- a quotient computeth on `inside`, maketh related values equal, and is left
-- only for a set by a function that respecteth the relation.
quotientCases :: Library -> [Test]
quotientCases library =
  [ normalisesAll "a quotient mappeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ^ 3 inside let moved: ℕ quotient {_, _ ^ 𝟙} ^ three quotient~map {a ^ a + 1} {_, _, _ ^ only} let four: ℕ quotient {_, _ ^ 𝟙} ^ 4 inside") [("moved", "four")],
    accepts "related values are equal in a quotient" $
      compile "let same: (3 inside) = @(ℕ quotient {_, _ ^ 𝟙}) (4 inside) ^ 3 relate_= 4 only",
    rejectContaining "a quotient's rows cover its relation and its squares" "missing" $
      compile "let first: [ℕ quotient {_, _ ^ 𝟙}; ℕ] ^ {a inside ^ a}",
    rejectContaining "a quotient is left only by a function that respecteth its relation" "cannot unify" $
      compile "let first: [s: ℕ is_set; ℕ quotient {_, _ ^ 𝟙}; ℕ] ^ {s, t ^ t out s {a ^ a} {a, _, _ ^ {_ ^ a}}}",
    normalisesAll "a binary map of quotients computeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ^ 3 inside let four: ℕ quotient {_, _ ^ 𝟙} ^ 4 inside let seven: ℕ quotient {_, _ ^ 𝟙} ^ three map₂ four {a: ℕ, b: ℕ ^ a + b} {_, _, _, _ ^ only} {_, _, _, _ ^ only} let sum: ℕ quotient {_, _ ^ 𝟙} ^ 7 inside") [("seven", "sum")],
    accepts "quotient induction joineth every value from the values brought inside" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ^ s induction_≡ squash {u ^ u} {_ ^ 0 inside} {a ^ a relate 0 only}",
    rejectContaining "quotient induction needeth a path at every value brought inside" "cannot unify" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ^ s induction_≡ squash {u ^ u} {_ ^ 0 inside} {a ^ ≡1}",
    accepts "a map out of a quotient whose equal outcomes force the relation is injective" $
      compile "let inject: [n_is_set: ℕ is_set; s: ℕ quotient =; t: ℕ quotient =; (s out n_is_set {a ^ a} {_, _, r ^ r =_to_≡}) = (t out n_is_set {a ^ a} {_, _, r ^ r =_to_≡}); s = t] ^ n_is_set out_injective {a ^ a} {_, _, r ^ r =_to_≡} {_, _, e ^ e} s t"
  ]
  where
    compile source = compileWith library "quotient_test.tung" ("bring often.tung bring equal.tung bring finite/one.tung bring homotopy/path.tung bring homotopy/quotient.tung " ++ source)

-- the group theorems hold for signs under multiplication; a monoid whose
-- values lack inverses cannot be a group. `𝟚` under exclusive or is an
-- additive group, so theorems of groups are used on `𝟚 multiplicative`.
groupCases :: Library -> [Test]
groupCases library =
  [ normalisesAll "the inverse of a product computeth for a small group and its reversed wrapper" (compile "") [("(minus · minus) /", "plus"), ("minus /· plus", "minus"), ("(minus reverse~make) /", "minus reverse~make")],
    accepts "group theorems apply to a concrete group and its reversed wrapper" $
      compile "let twice: ((minus /) /) = minus ^ minus /_/ let turned: ((plus · minus) /) = ((minus /) · (plus /)) ^ plus /_over_· minus let reversed_cancel: ((minus reverse~make) /· (minus reverse~make)) = one ^ (minus reverse~make) /·_cancel",
    accepts "the homomorphism theorems apply to a concrete homomorphism" $
      homomorphism "let trivial: 𝟚 homomorphism 𝟚 ^ comatch { _ main ^ nay, _ +_main _ ^ =1 } let sent: ((zero @𝟚) trivial.main) = zero ^ trivial zero_main let same: (nay trivial.main) = (yea trivial.main) ^ trivial kernel_fibre nay yea (trivial fibre_kernel nay yea =1)",
    accepts "an additive homomorphism is one of multiplicative groups, whose image is a subgroup" $
      homomorphism "bring algebra/group_homomorphism.tung bring algebra/hath_one.tung bring algebra/subgroup.tung bring type/multiplicative.tung let still: 𝟚 group_homomorphism_add~homomorphism 𝟚 ^ comatch { a main ^ a, _ +_main _ ^ =1 } let image: ((still to_multiplicative).main reacheth) is_subgroup ^ (still to_multiplicative) image_is_subgroup",
    axiomFreeIn library "subgroups and their cosets use no axiom" "algebra/subgroup.tung" ["whole_is_subgroup", "one_is_subgroup", "every_is_subgroup", "kernel_is_subgroup", "kernel_normal", "image_is_subgroup", "commute_normal", "coset_is_equivalence", "·_coset", "coset_·", "coset_/"],
    axiomFreeIn library "additive subgroups use no axiom" "algebra/subgroup_add.tung" ["to_multiplicative", "whole_is_subgroup", "zero_is_subgroup", "kernel_is_subgroup"],
    axiomFreeIn library "additive homomorphisms use no axiom" "algebra/group_homomorphism_add.tung" ["to_multiplicative", "zero_main", "-_main", "kernel_+", "kernel_-", "fibre_kernel", "kernel_fibre"],
    axiomFreeIn library "the group of cosets useth no axiom" "algebra/group_quotient.tung" ["group", "project"],
    axiomFreeIn library "cayley's theorem useth no axiom" "algebra/group_permutation.tung" ["permutation_group", "shift_homomorphism", "shift_injective"],
    axiomFreeIn library "group actions use no axiom" "algebra/action.tung" ["·_is_action", "conjugate_is_action", "act_/", "orbit_is_equivalence", "stabiliser_is_subgroup", "act_=_stabiliser", "stabiliser_act_="],
    axiomFreeIn library "lagrange's theorem useth no axiom" "algebra/lagrange.tung" ["index_·", "part_size_∣"],
    axiomFreeIn library "a part of a finite type is finite with no axiom" "finite/count_part.tung" ["part_agree", "part_finite"],
    normalisesAll "the parts and the cosets of a small group are counted" (counted "") [("whole part_size none", "1"), ("whole index none", "2"), ("whole index {_ ^ yea}", "1")],
    accepts "the size of a subgroup divideth the size of the group" $
      counted "let nays: {a: 𝟚 ^ ((a multiplicative~make) none) = yea} subgroup_add~is_subgroup ^ comatch { zero_in ^ =1, +_in ^ {yea, _, h, _ ^ match h {}, nay, yea, _, h ^ match h {}, nay, nay, _, _ ^ =1}, -_in ^ {yea, h ^ match h {}, nay, _ ^ =1} } let held: {a ^ (a none) = yea} subgroup~is_subgroup ^ nays to_multiplicative let divided: 1 ∣ 2 ^ whole part_size_∣ none held",
    rejectContaining "a part without `zero` is no subgroup" "cannot unify" $
      counted "let bad: {a: 𝟚 ^ a = yea} subgroup_add~is_subgroup ^ comatch { zero_in ^ =1, a +_in b in_a in_b ^ =1, _ -_in in_a ^ in_a }",
    rejectContaining "a coset of a part that is not normal is not kept on the right" "cannot unify" $
      counted "let bad: [@: carrier group_·; p: [carrier; *]; held: p subgroup~is_subgroup; a, b, c: carrier; r: p in_coset a b; p in_coset (a · c) (b · c)] ^ p ·_coset c a b r",
    rejectContaining "an image keepeth no witness" "cannot unify" $
      homomorphism "bring homotopy/truncate.tung let witness: [{_: 𝟚 ^ nay} reacheth nay; 𝟚] ^ {_ inside ^ nay, i (a squash b) ^ yea}",
    rejectContaining "a map that turneth bits is no homomorphism" "cannot unify" $
      homomorphism "let turn: [𝟚; 𝟚] ^ {yea ^ nay, nay ^ yea} let bad: 𝟚 homomorphism 𝟚 ^ comatch { main ^ turn, _ +_main _ ^ =1 }",
    rejectContaining "a value without an inverse maketh no group" "cannot unify" $
      compileWith library "group_test.tung" "bring often.tung bring equal.tung bring algebra/group_multiply.tung bring algebra/hath_reciprocate.tung bizen: 𝟚 hath_/ { a / ^ a } bizen: 𝟚 group_· { ·_/ ^ {yea ^ =1, nay ^ =1} }"
  ]
  where
    compile source = compileWith library "group_test.tung" (sign ++ source)
    counted source =
      bringing library ["algebra/group_multiply", "algebra/hath_multiply", "algebra/lagrange", "algebra/subgroup", "algebra/subgroup_add", "relation/function", "type/multiplicative", "equal", "finite/count", "finite/count_part", "finite/two", "number/natural", "number/natural_division"] $
        "let none: [𝟚 multiplicative; 𝟚] ^ {a multiplicative~make ^ match a { yea ^ nay, nay ^ yea }} let whole: (𝟚 multiplicative) finite 2 ^ unmake_⤖ ⤖· 𝟚_finite "
          ++ source
    homomorphism source = compileWith library "group_homomorphism_test.tung" ("bring algebra/hath_add.tung bring algebra/hath_negate.tung bring algebra/hath_zero.tung bring algebra/group_homomorphism_add.tung bring equal.tung bring homotopy/fibre.tung bring finite/two.tung " ++ source)
    sign =
      """
      bring algebra/group_multiply.tung
      bring algebra/hath_reciprocate.tung
      bring algebra/hath_multiply.tung
      bring algebra/hath_one.tung
      bring algebra/monoid_multiply.tung
      bring algebra/semigroup_multiply.tung
      bring equal.tung
      bring type/reverse.tung
      type sign: * { plus: sign, minus: sign }
      bizen: sign hath_· { · ^ {plus, b ^ b, minus, plus ^ minus, minus, minus ^ plus} }
      bizen: sign hath_one { one ^ plus }
      bizen: sign semigroup_· { ·_· ^ {plus, _, _; minus, plus, _; minus, minus, plus; minus, minus, minus ^ =1} }
      bizen: sign monoid_· { one_· ^ {plus; minus ^ =1}, ·_one ^ {plus; minus ^ =1} }
      bizen: sign hath_/ { a / ^ a }
      bizen: sign group_· { ·_/ ^ {plus; minus ^ =1} }

      """

-- a theorem over any category applieth to groups, rings, and modules, whose
-- morphisms form sets; functions between types need not.
concreteCases :: Library -> [Test]
concreteCases library =
  [ accepts "isomorphisms of groups, rings, and modules compose by one theorem" $
      concrete composing,
    accepts "a group homomorphism with a left inverse is monic" $
      concrete "let split_group: [@a, @b: category_group~object; f: a → b; g: b → a; p: (f →· g) = (→1 @category_group~object @ @a); f monic] ^ f split g p",
    accepts "an equality of ring homomorphisms hath one proof" $
      concrete "let one_proof: [@a, @b: category_ring~object; @f, @g: a → b; (f = g) is_proposition] ^ →_is_set truth~=_is_proposition",
    accepts "a full and faithful functor bringeth an isomorphism back" $
      faithful "let back: [@a, @b: category_group~object; i: a ≅ b; a ≅ b] ^ (⟶1 @category_group~object) ≅_unmap (comatch { full ^ ⟶1_full, faithful ^ ⟶1_faithful }) i",
    accepts "a functor that pairs a value with itself is faithful, and so is it twice" $
      faithful
        """
        bring logic/and.tung
        let twice: * ⟶ * ^ comatch {
          A main ^ A ∧ A,
          f map ^ {a ⸴ b ^ (a f) ⸴ (b f)},
          →1_map @A ^ {a ⸴ b ^ =1} extend,
          f →·_map @A @B @C g ^ {a ⸴ b ^ =1} extend
        }
        let twice_faithful: twice faithful ^ {@A, @B, f, g, agree ^ {a ^ agree =¨ {h: [A ∧ A; B ∧ B] ^ ((a ⸴ a) h) project₀}} extend}
        let four_faithful: (twice ⟶· twice) faithful ^ twice ⟶·_faithful twice twice_faithful twice_faithful
        """,
    rejectContaining "a functor that forgetteth every morphism is not faithful" "cannot unify" $
      faithful
        """
        bring finite/one.tung
        let one_⟶: * ⟶ * ^ comatch { _ main ^ 𝟙, _ map ^ {a ^ a}, →1_map ^ =1, _ →·_map _ ^ =1 }
        let bad: one_⟶ faithful ^ {@_, @_, _, _, agree ^ agree}
        """,
    rejectContaining "functions between any two types are no proven set" "category_set" $
      concrete "let one_proof: [@a, @b: *; @f, @g: a → b; (f = g) is_proposition] ^ →_is_set truth~=_is_proposition"
  ]
    ++ [ axiomFree "the categories of groups, rings, and modules use no axiom" (concrete composing) ["groups", "rings", "modules"],
         axiomFreeIn library "categories of sets with structure use no axiom" "oid/category/concrete.tung" ["morphism_is_set", "associate", "itself_compose", "compose_itself", "law_agree", "forget_faithful"]
       ]
    ++ [ accepts "isomorphic functors compose by the theorem of any category, and functors to functors have a category" $
           functors
             """
             let functors: [@F, @G, @H: category_group~object ⟶ category_ring~object; i: F ≅ G; j: G ≅ H; F ≅ H] ^ i ≅· j
             let nested: [@: A category; @: B category; @: C category_set; @F, @G, @H: A ⟶ (B ⟶ C); s: F → G; t: G → H; F → H] ^ s →· t
             let unchanged: [@F, @G: 𝟙 ⟶ (𝟙 ⟶ category_group~object); s: F → G; (s →· (→1 @(𝟙 ⟶ (𝟙 ⟶ category_group~object)))) = s] ^ s →·_→1
             """,
         accepts "natural transformations with equal components are equal" $
           functors "let same: [@F, @G: 𝟙 ⟶ category_group~object; s, t: F ⟹ G; h: (only s.main) = (only t.main); s = t] ^ {a: 𝟙 ^ match a {only ^ h}} category_functor~extend",
         accepts "an equivalence, turned around too, maketh isomorphisms of functors" $
           functors
             """
             bring oid/category/equivalent.tung
             let still: [@: A category; (⟶1 @A) equivalent ⟶1] ^ comatch {
               unit       ^ ≅1,
               counit     ^ ≅1,
               f unit_⟹   ^ (f →·_→1) =· ((f →1_→·) =/),
               f counit_⟹ ^ (f →·_→1) =· ((f →1_→·) =/)
             }
             let types: (⟶1 @(*)) equivalent ⟶1 ^ still invert
             let joined: [@: A category_set; @: B category; @F: A ⟶ B; @G: B ⟶ A; e: F equivalent G; (⟶1 @A) ≅ (F ⟶· G)] ^ e.unit ≅_extend e.unit_⟹
             """,
         rejectContaining "functors to the category of functions have no proven category" "no bizen of class 'semigroupoid~semigroupoid'" $
           functors "let bad: [@F, @G: 𝟙 ⟶ *; s: F → G; (s →· →1) = s] ^ s →·_→1",
         axiomFreeIn library "the category of functors useth no axiom" "oid/category/concrete/category_functor.tung" ["extend", "⟹_is_set", "≅_extend"]
       ]
    ++ [ accepts "a bicategory's laws serve functors, and reassociate pairs by computation" $
           bicategories
             """
             let unchanged: [@: object bicategory; @a, @b, @c: object; @f: a → b; g: b → c; @h: a → c; s: (f ○ g) ⇒ h; (((f ⇒1) ▬ (g ⇒1)) ▮ s) = s] ^ (⇒1_▬_⇒1 =¨ (_ ▮ s)) =· (s ⇒1_▮)
             let functors: [@A, @B, @C, @D: functor~object; F: A → B; G: B → C; H: C → D;] ^ F ○_○ @functor~object @ @A @B @C @D G H
             let here: ∧ deoidify unit~𝟙 ^ monoidal~only
             let pairs: (((0 ⸴ 1) ⸴ 2) (○_○ @(∧ deoidify unit~𝟙) @ @here @here @here @here ℕ ℕ ℕ)) = (0 ⸴ (1 ⸴ 2)) ^ =1
             """,
         rejectContaining "morphisms of a bicategory do not reassociate by an equality" "cannot unify" $
           bicategories "let bad: [@: object bicategory; @a, @b, @c, @d: object; f: a → b; g: b → c; h: c → d; ((f ○ g) ○ h) = (f ○ (g ○ h))] ^ =1",
         accepts "an adjunction of any bicategory hath the transposes and the monad of ordinary ones" $
           adjoints
             """
             let across: [@: object bicategory; @a, @b, @x: object; @f: a → b; @g: b → a; adjoint: f adjoint~⊣ g; h: x → a; k: x → b; s: (h ○ f) ⇒ k; h ⇒ (k ○ g)] ^ s category_adjoint~♯ @(adjoint hom_⊣ x)
             let repeated: [@: object bicategory; @a, @b: object; @f: a → b; @g: b → a; adjoint: f adjoint~⊣ g; x: object;] ^ (adjoint hom_⊣ x) ⊣_monad
             """,
         accepts "a monoidal category hath the triangle with its unit first" $
           bringing library ["equal", "oid/bicategory/coherence", "oid/bicategory/monoidal", "oid/category", "oid/category/bifunctor"] ("bring oid/category/monoidal.tung category_monoidal\n" ++ units),
         accepts "the fore functor of an adjunction keepeth colimits, and its counits are couniversal" $
           bringing
             library
             ["oid/category", "oid/category/adjoint", "oid/category/colimit", "oid/category/couniversal", "oid/category/functor"]
             """
             let kept: [@: A category; @: B category; @: C category; @F: A ⟶ B; @G: B ⟶ A; @D: C ⟶ A; adjoint: F ⊣ G; l: D colimit; (D ⟶· F) colimit] ^ adjoint keep_colimit l
             let counit: [@: A category; @: B category; @F: A ⟶ B; @G: B ⟶ A; adjoint: F ⊣ G; @b: B; b couniversal F] ^ adjoint counit_couniversal
             """,
         axiomFreeIn library "adjunctions of a bicategory use no axiom" "oid/bicategory/adjoint_hom.tung" ["hom_⊣"],
         axiomFreeIn library "adjunctions of functors are adjunctions of their bicategory without an axiom" "oid/bicategory/adjoint_functor.tung" ["to_⊣"],
         axiomFree "the bicategories of functors and of a monoidal category use no axiom" (bicategories "let functors: [a, b: functor~object;] ^ a hom b\nlet pairs: [a, b: ∧ deoidify unit~𝟙;] ^ a hom b") ["functors", "pairs"]
       ]
    ++ [ accepts "a complete category hath products, equalisers, pullbacks, and a terminal object" $
           complete
             """
             let last: [@: object category_complete; object terminal~terminal] ^ (terminal~diagram @object) hath_limit
             let pair: [@: object category_complete; a, b: object; a × b] ^ (a product~diagram b) hath_limit
             let same: [@: object category_complete; @a, @b: object; f, g: a → b; f equaliser g] ^ (f equaliser~diagram g) hath_limit
             let over: [@: object category_complete; @a, @b, @c: object; f: a → c; g: b → c; f pullback g] ^ (f pullback~diagram g) hath_limit
             """,
         accepts "the category of one object is complete" $
           complete
             """
             bizen: 𝟙 category_complete {
               F hath_limit ^ comatch {
                 cone ^ comatch {
                   apex              ^ only,
                   project @_        ^ only,
                   f natural @_ @_ ^ match f F.map { only ^ =1 }
                 },
                 _ factor                ^ only,
                 c factor_→· @a           ^ match c.project @a { only ^ =1 },
                 g factor_unique @_ h _ ^ match g, h { only, only ^ =1 }
               }
             }
             let one: 𝟙 ^ ((⟶1 @𝟙) hath_limit).cone.apex
             """,
         rejectContaining "a category is not complete by itself" "category_complete" $
           complete "let last: [@: object category; object terminal~terminal] ^ (terminal~diagram @object) hath_limit"
       ]
    ++ [ accepts "sets have a limit of every small diagram, and an initial arrow for every universal morphism" $
           structured
             """
             let pair: [a, b: set~object; a × b] ^ (a product~diagram b) hath_limit
             let lone: set~object terminal ^ (terminal~diagram @set~object) hath_limit
             let free: [@: R ring; @b: set~object; u: b universal (forget_⟶ @(R category_module~object) @set~object); (b arrow (forget_⟶ @(R category_module~object) @set~object)) initial] ^ u universal_to_initial
             """,
         accepts "the isomorphisms of a group with itself are a group, and the morphisms of any object with itself a monoid" $
           structured
             """
             let undone: [@carrier: *; @group: carrier group_·; c: carrier; (c · (c /)) = one] ^ c ·_/
             let turned: [a: category_group~object; i: a ≅ a; (i ≅· (i ≅/)) = ≅1] ^ i (undone @(a ≅ a) @(a automorphism))
             let after: [@carrier: *; @monoid: carrier monoid_·; c: carrier; (c · one) = c] ^ c ·_one
             let steps: [@: A category; @a: A; f: a → a; (f →· →1) = f] ^ f (after @(a → a) @(a endomorphism))
             """,
         accepts "a cocomplete category, as sets are, hath coproducts and an initial object" $
           cocomplete
             """
             let sum: [@: A category_cocomplete; a, b: A; a coproduct b] ^ ((a dual~make) product~diagram (b dual~make)) hath_limit
             let first: [@: A category_cocomplete; A initial] ^ (terminal~diagram @(A dual)) hath_limit
             let sets: [a, b: set~object; a coproduct b] ^ a sum b
             """,
         accepts "a function of a pair of sets is one that returneth a function" $
           cocomplete "let curried: [a, b, c: set~object; f: (a ⊗ b) → c; a → (b ⇨ c)] ^ f (curry @set~object @⊗ @set_closed~unit @⇨ @ @a @b @c)",
         rejectContaining "a category is not cocomplete by itself" "category_cocomplete" $
           cocomplete "let first: [@: A category; F: A ⟶ A; F colimit] ^ F hath_colimit",
         axiomFree "the dual of a cocomplete category is complete with no axiom" (cocomplete "let first: [@: A category_cocomplete; A initial] ^ (terminal~diagram @(A dual)) hath_limit let sets: set~object initial ^ first") ["first", "sets"],
         rejectContaining "the isomorphisms of a type with itself have no proven group" "category_set" $
           structured "let bad: [A: *; (A ≅ A) group_·] ^ A automorphism",
         accepts "a group is a groupoid with one object, and back, and isomorphisms are a groupoid" $
           grouped
             """
             let product: [@carrier: *; @group: carrier group_·; a, b: carrier; carrier] ^ a · b
             let there: [@: carrier group_·; a, b: carrier; (a →· @(carrier deoidify) @ @only @only @only b) = (a · b)] ^ =1
             let back: [@carrier: *; @G: carrier group_·; a, b: carrier; (a (product @ @((only @carrier) group_endomorphism~endomorphism)) b) = (a · b)] ^ =1
             let kept: [@: A group_·; @: B group_·; f: A homomorphism B; a: A; (a ((f homomorphism_to_⟶) ⟶_to_homomorphism).main) = (a f.main)] ^ =1
             let undone: [@: A category_set; @a, @b: A; i: a ≅ b; ((i ≅/) ≅· i) = ≅1] ^ i (→/_→· @(A core) @(a make) @(b make))
             let twice: [@: A category_set; @a: A; i, j: a ≅ a; (i (product @ @(a automorphism)) j) = (i ≅· j)] ^ =1
             """,
         rejectContaining "a monoid is a category with one object, but no groupoid" "groupoid" $
           grouped "let bad: [@: carrier monoid_·; a: carrier; carrier] ^ a (→/ @(carrier deoidify) @ @only @only)",
         rejectContaining "the isomorphisms of types have no proven groupoid" "category_set" $
           grouped "let bad: [@A, @B: *; i: A ≅ B; B ≅ A] ^ i (→/ @(* core) @ @(A make) @(B make))",
         axiomFreeIn library "a group is a groupoid with no axiom" "oid/category/concrete/deoidify.tung" ["homomorphism_to_⟶", "⟶_to_homomorphism"],
         axiomFreeIn library "the group of an object of a groupoid useth no axiom" "algebra/group_endomorphism.tung" ["endomorphism"],
         accepts "in a univalent category, as sets are, isomorphic objects and the apexes of limits are equal" $
           univalent
             """
             let moved: [@: A category_univalent; P: [A; *]; @a, @b: A; i: a ≅ b; a P; b P] ^ {held ^ {j ^ (j (i ≅_to_≡)) P} transport held}
             let last: [@: A category_univalent; l, m: A terminal; l.apex ≡ m.apex] ^ l category_univalent~limit_unique m
             let sets: [@a, @b: set~object; i: a ≅ b; a ≡ b] ^ i ≅_to_≡
             let same: [@a, @b: set~object; (a ≡ b) ≃ (a ≅ b)] ^ category_univalent~univalence
             let first: [@: A category_univalent; l, m: A initial; (l initial~apex) ≡ (m initial~apex)] ^ (l category_univalent~limit_unique m) ≡¨ unmake
             """,
         rejectContaining "a category whose morphisms form sets is not univalent by itself" "category_univalent" $
           univalent "let bad: [@: A category_set; @a, @b: A; i: a ≅ b; a ≡ b] ^ i ≅_to_≡",
         rejectContaining "the category of functions is not univalent" "category_univalent" $
           univalent "let bad: [@A, @B: *; i: A ≅ B; A ≡ B] ^ i ≅_to_≡",
         axiomFreeIn library "univalent categories use no axiom" "oid/category_univalent.tung" ["≡_to_≅_to_≡", "univalence", "limit_unique"],
         axiomFree "sets are univalent with no axiom" (univalent "let sets: [@a, @b: set~object; i: a ≅ b; ((i ≅_to_≡) ≡_to_≅).forth = i.forth] ^ i ≅_to_≡_≅") ["sets"],
         axiomFreeIn library "the category of sets useth no axiom" "oid/category/concrete/set.tung" ["⤖_to_≅", "≅_to_⤖"],
         axiomFreeIn library "universal morphisms are initial arrows with no axiom" "oid/category/concrete/category_arrow.tung" ["universal_to_initial", "initial_to_universal"],
         axiomFreeIn library "limits are terminal cones with no axiom" "oid/category/concrete/category_cone.tung" ["limit_to_terminal", "terminal_to_limit"],
         axiomFreeIn library "initial algebras are initial objects with no axiom" "oid/category/concrete/category_algebra.tung" ["algebra_to_initial", "initial_to_algebra"],
         axiomFreeIn library "automorphisms use no axiom" "algebra/group_automorphism.tung" ["automorphism"],
         axiomFreeIn library "a basis is a universal morphism with no axiom" "algebra/linear/basis_universal.tung" ["extend", "extend_member", "extend_unique", "basis_to_universal"]
       ]
    ++ [axiomFreeIn library "full and faithful functors use no axiom" "oid/category/functor_faithful.tung" ["⟶·_faithful", "⟶·_full", "monic_unmap", "map_⤖", "≅_unmap"]]
  where
    composing =
      """
      let groups: [@a, @b, @c: category_group~object; i: a ≅ b; j: b ≅ c; a ≅ c] ^ i ≅· j
      let rings: [@a, @b, @c: category_ring~object; i: a ≅ b; j: b ≅ c; a ≅ c] ^ i ≅· j
      let modules: [@: R ring; @a, @b, @c: R category_module~object; i: a ≅ b; j: b ≅ c; a ≅ c] ^ i ≅· j
      """
    faithful = bringing library ["equal", "oid/category", "oid/semigroupoid", "oid/category/functor", "oid/category/functor_faithful", "oid/category/function", "oid/category/isomorphism", "oid/category/concrete/category_group"]
    grouped = bringing library ["equal", "algebra/hath_multiply", "algebra/group_multiply", "algebra/monoid_multiply", "algebra/group_automorphism", "algebra/group_endomorphism", "algebra/group_homomorphism", "oid/category", "oid/category_set", "oid/category/isomorphism", "oid/category/concrete/core", "oid/category/concrete/deoidify", "oid/groupoid", "oid/semigroupoid"]
    univalent = bringing library ["equal", "homotopy/path", "homotopy/equivalent", "oid/category", "oid/category_set", "oid/category_univalent", "oid/category/isomorphism", "oid/category/dual", "oid/category/limit", "oid/category/limit/initial", "oid/category/limit/terminal", "oid/category/concrete/set"]
    cocomplete = bringing library ["equal", "oid/category", "oid/category_complete", "oid/category_cocomplete", "oid/category/dual", "oid/category/functor", "oid/category/closed", "oid/category/bifunctor", "oid/category/colimit", "oid/category/limit", "oid/category/limit/coproduct", "oid/category/limit/initial", "oid/category/limit/product", "oid/category/limit/terminal", "oid/category/concrete/set", "oid/category/concrete/set_closed"]
    structured = bringing library ["equal", "homotopy/quotient", "algebra/hath_multiply", "algebra/hath_one", "algebra/monoid_multiply", "algebra/group_multiply", "algebra/hath_reciprocate", "algebra/group_automorphism", "algebra/group_permutation", "algebra/monoid_endomorphism", "algebra/ring", "algebra/linear/basis", "algebra/linear/basis_universal", "finite/natural_below", "oid/category", "oid/category_set", "oid/category_complete", "oid/category/functor", "oid/category/limit", "oid/category/limit/initial", "oid/category/limit/terminal", "oid/category/limit/product", "oid/category/isomorphism", "oid/category/universal", "oid/category/concrete", "oid/category/concrete/set", "oid/category/concrete/category_group", "oid/category/concrete/category_module", "oid/category/concrete/category_arrow"]
    complete = bringing library ["equal", "oid/category", "oid/category_complete", "oid/category/functor", "oid/category/limit", "oid/category/limit/equaliser", "oid/category/limit/product", "oid/category/limit/pullback", "oid/category/limit/terminal", "oid/category/concrete/one"] . ("bring finite/one.tung unit " ++)
    adjoints = bringing library ["oid/bicategory", "oid/bicategory/adjoint", "oid/bicategory/adjoint_hom", "oid/category/monad"] . ("bring oid/category/adjoint.tung category_adjoint\n" ++)
    units =
      """
      let here: [@object: *; @⊗: [object; object; object]; @unit: object; ⊗ deoidify unit] ^ monoidal~only
      let units: [@object: *; @⊗: [object; object; object]; @unit: object; @: object category_monoidal~monoidal ⊗ unit; a, b: object;
        ((category_monoidal~⊗_⊗ @object @ @ @ @unit @a @b).forth →· (category_monoidal~unit_⊗ @object @ @ @ @(a ⊗ b)).forth) = ((category_monoidal~unit_⊗ @object @ @ @ @a).forth bimap (→1 @object @ @b))]
        ^ a triangle_fore @(⊗ deoidify unit) @here @here @here b
      """
    bicategories = bringing library ["equal", "logic/and", "number/natural", "oid/bicategory", "oid/bicategory/monoidal"] . ("bring finite/one.tung unit\nbring oid/bicategory/functor.tung functor\n" ++)
    functors = bringing library ["equal", "oid/category", "oid/category_set", "oid/semigroupoid", "oid/category/functor", "oid/category/natural", "oid/category/isomorphism", "oid/category/concrete/one", "oid/category/concrete/category_functor", "oid/category/concrete/category_group", "oid/category/concrete/category_ring"] . ("bring finite/one.tung unit " ++)
    concrete = bringing library ["algebra/ring", "homotopy/path", "homotopy/truth", "equal", "oid/category", "oid/category_set", "oid/category/concrete/category_group", "oid/category/concrete/category_module", "oid/category/concrete/category_ring", "oid/category/isomorphism", "oid/category/monic", "oid/semigroupoid"]

-- every ring is a module over itself; a module needeth a ring of scalars.
moduleCases :: Library -> [Test]
moduleCases library =
  [ normalisesTo "a ring acteth on itself by multiplication" (compile "") "+3 ∘ +4" "+12",
    accepts "the module laws of a ring over itself are proved" $
      compile "let law: [r: ℤ; s: ℤ; a: ℤ; ((r · s) ∘ a) = (r ∘ (s ∘ a))] ^ r ·_∘ s a",
    rejectContaining "floats are no ring of scalars" "no bizen" $
      compile "let bad: float ^ 2.0 ∘ 3.0"
  ]
  where
    compile source = compileWith library "module_test.tung" ("bring often.tung bring algebra/module.tung " ++ source)

-- `first` keepeth the leftmost `some`, and `reverse` swappeth a product's sides,
-- so a reversed `first` keepeth the rightmost; `first` is no commutative product.
carrierCases :: Library -> [Test]
carrierCases library =
  [ normalisesAll
      "first and reversed carriers combine"
      (compile "")
      [ ("((none first~make) · ((+1 some) first~make)) · ((+2 some) first~make)", "(+1 some) first~make"),
        ("(((+1 some) first~make) reverse~make) · ((((+2 some) first~make) reverse~make) · ((none first~make) reverse~make))", "((+2 some) first~make) reverse~make"),
        ("((+1 ‥ ∅) reverse~make) · ((+2 ‥ ∅) reverse~make)", "(+2 ‥ (+1 ‥ ∅)) reverse~make"),
        ("((+1 ‥ ∅) reverse~make) · one", "(+1 ‥ ∅) reverse~make"),
        ("(((+3 multiplicative~make) · (+4 multiplicative~make)) /) unmake", "-7")
      ],
    -- a bag keepeth canonical entries, so how it was built is unseen.
    normalisesAll
      "a bag is the same however its values were added"
      (bagCompile "")
      [ ("((+2 ‥ (+1 ‥ (+2 ‥ list~∅))) to @(ℤ bag)) to @string", "'{1, 2, 2}'"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~∅))) to @(ℤ bag)) ≍ ((+1 ‥ (+2 ‥ (+2 ‥ list~∅))) to @(ℤ bag))", "yea"),
        ("((+1 ‥ (+1 ‥ list~∅)) to @(ℤ bag)) ≍ ((+1 ‥ list~∅) to @(ℤ bag))", "nay"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~∅))) to @(ℤ bag)) bag~count +2", "2"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~∅))) to @(ℤ bag)) cardinality", "3")
      ],
    rejectContaining "the bag's raw constructor stayeth private" "unknown name 'counted'" $
      bagCompile "let bad: ℤ bag ^ list~∅ counted only",
    rejectContaining "the first carrier doth not swap" "cannot unify" $
      compile "let bad: (((+1 some) first~make) · ((+2 some) first~make)) = (((+2 some) first~make) · ((+1 some) first~make)) ^ =1",
    rejectContaining "a reversed monoid without inverses is no group" "no bizen" $
      compile "let bad: (ℤ list) reverse~reverse ^ ((+1 ‥ ∅) reverse~make) /",
    rejectContaining "a multiplicative monoid without negation is no group" "no bizen" $
      compile "let bad: ℕ multiplicative ^ (3 multiplicative~make) /"
  ]
  where
    compile source = compileWith library "carrier_test.tung" ("bring often.tung bring algebra/group_add.tung bring algebra/group_multiply.tung bring type/first.tung bring collection/list.tung bring type/multiplicative.tung bring type/option.tung bring type/reverse.tung " ++ source)
    bagCompile source = compileWith library "bag_test.tung" ("bring often.tung bring class/hath_cardinality.tung bring collection/bag.tung bring collection/list.tung bring finite/one.tung " ++ source)

-- the discrete topology satisfieth every law, so every function out of it is
-- continuous, also after another; a bizen whose whole part is not open is rejected.
-- lying under goeth through meets, but a part lieth not under its meet.
topologyCases :: Library -> [Test]
topologyCases library =
  [ accepts "the discrete topology maketh every function continuous" $
      compile discrete,
    rejectContaining "a topology must open the whole part" "cannot unify one~𝟙 with zero~𝟘" $
      compile
        """
        type point: * { lone: point }
        bizen: point topology {
          _ open ^ 𝟘,
          ⊤_open ^ only,
          _ ⊓_open _ _ _ ^ only,
          _ ⨆_open _ ^ only
        }
        """,
    accepts "parts obey the laws of a lattice" $
      compile
        """
        let left_twice: [@A: *; u, v, w: [A; truth]; ((u ⊓ v) ⊓ w) ≤ u]
          ^ ((u ⊓ v) ⊓_≤_fore w) ≤· @ @ @((u ⊓ v) ⊓ w) @(u ⊓ v) @u (u ⊓_≤_fore v)
        let commute: [@A: *; u, v: [A; truth]; (u ⊓ v) = (v ⊓ u)]
          ^ (u ⊓ v) ≤_= (v ⊓ u) ((u ⊓ v) ≤_⊓ v u (u ⊓_≤_hind v) (u ⊓_≤_fore v)) ((v ⊓ u) ≤_⊓ u v (v ⊓_≤_hind u) (v ⊓_≤_fore u))
        """,
    axiomFree "separation and compactness use no axiom" (compile (discrete ++ "\n" ++ spaces)) ["discrete_hausdorff", "discrete_kolmogorov", "blurred", "finite_compact", "carried"],
    rejectContaining "a frechet space need not be hausdorff" "cannot unify" $
      compile "let bad: [@: A topology; apart: A frechet; A hausdorff] ^ {a, b, near ^ a apart b near}",
    rejectContaining "a kolmogorov space need not be frechet" "cannot unify" $
      compile "let bad: [@: A topology; apart: A kolmogorov; A frechet] ^ {a, b, within ^ a apart b within within}",
    rejectContaining "a compact space is shown by a choice of parts" "cannot unify" $
      compile "let bad: [@: A topology; A compact] ^ {_, _, covered ^ (comatch { size ^ 1, _ choice ^ covered, a covered _ ^ a covered only }) truncate~inside}",
    rejectContaining "a part lieth not under its meet" "cannot unify" $
      compile "let bad: [@A: *; u, v: [A; truth]; u ≤ (u ⊓ v)] ^ {_, held ^ held}"
  ]
  where
    compile source = compileWith library "topology_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring class/topology.tung
      bring class/topology/compact.tung
      bring class/topology/separation.tung
      bring combinator.tung
      bring equal.tung
      bring finite/natural_below.tung
      bring homotopy/quotient.tung
      bring homotopy/truncate.tung
      bring homotopy/truth.tung
      bring homotopy/truth_lattice.tung
      bring logic/and.tung
      bring order/lattice_complete.tung
      bring relation/function.tung
      bring finite/zero.tung
      bring finite/one.tung
      bring oid/semigroupoid.tung
      """
    spaces =
      """
      let discrete_hausdorff: [A: *; A_is_set: (A discrete) is_set; (A discrete) hausdorff] ^ {a, b, near ^ (
        let only_at: [A discrete; A discrete; truth] ^ {c, x ^ comatch { main ^ x = c, main_is_proposition ^ A_is_set =_is_proposition }}
        let shared ^ (a only_at) near (b only_at) only only =1 =1
        yield ((shared.held project₀) =/) =· (shared.held project₁)
      )}
      let discrete_kolmogorov: [A: *; A_is_set: (A discrete) is_set; (A discrete) kolmogorov] ^ ((A discrete_hausdorff A_is_set) hausdorff_to_frechet) frechet_to_kolmogorov
      type blur: * { left: blur, right: blur }
      bizen: blur topology {
        f open ^ [a, b: blur; (a f).main; (b f).main],
        ⊤_open ^ {_, _, _ ^ only},
        f ⊓_open g f_open g_open ^ {a, b, held ^ (a f_open b (held project₀)) ⸴ (a g_open b (held project₁))},
        f ⨆_open each_open ^ {a, b, held ^ held truncate~out truncate~squash {
          s: {i ^ a (i f)} some_held ^ (comatch { index ^ s.index, held ^ a (s.index each_open) b s.held }) truncate~inside
        }}
      }
      let blurred: [apart: blur kolmogorov; 𝟘] ^ match (left apart right {f, f_open, held ^ left f_open right held} {f, f_open, held ^ right f_open left held}) {}
      let finite_compact: [@: (3 natural_below) topology; (3 natural_below) compact] ^ 3 natural_below_compact
      let carried: [@: A topology; whole: A compact; A compact] ^ {a: A ^ a} image_compact {_, f_open ^ f_open} →1_surjective whole
      """
    discrete =
      """
      type discrete: [A: *; *] { lay: [A; A discrete] }
      bizen: [@A: *; (A discrete) topology] {
        _ open ^ 𝟙,
        ⊤_open ^ only,
        _ ⊓_open _ _ _ ^ only,
        _ ⨆_open _ ^ only
      }
      let discrete_continuous: [@A: *; @B: *; @: B topology; f: [A discrete; B]; f continuous] ^ {_, _ ^ only}
      let both: [@A: *; @B: *; @C: *; @: C topology; f: [A discrete; B discrete]; g: [B discrete; C]; (f →· g) continuous]
        ^ f →·_continuous g (f discrete_continuous) (g discrete_continuous)
      """

-- class laws must rule out lax bizens: euclidean division yieldeth an outcome
-- for every divisor but zero, and a partial order is antisymmetry in `=`, so
-- a preorder with an equality that holdeth everywhere is not one.
lawCases :: Library -> [Test]
lawCases library =
  [ -- as in lean, dividing by zero giveth the quotient zero and the dividend
    -- as remainder, and only the remainder's bounds need a nonzero divisor.
    accepts "dividing by zero giveth zero and the dividend" $
      euclideanTest
        """
        let by_zero: (+7 % +0) = (+0 ⸴ +7) ^ +7 %_zero
        let rebuilt ^ -7 %_·_+ +0
        let kept ^ -7 %_0≤ -2 {k ^ match k {}}
        """,
    rejectContaining "dividing by zero keepeth the dividend" "cannot unify" $
      euclideanTest "let bad: (+7 % +0) = (+0 ⸴ +0) ^ +7 %_zero",
    rejectContaining "the remainder's bounds need a nonzero divisor" "not exhaustive" $
      euclideanTest "let bad ^ -7 %_0≤ +0 {k ^ match k {}}",
    -- `⊑`'s inputs are unified while its dictionary waiteth on the carrier,
    -- which only its type input fixeth; instance search then filleth it.
    accepts "a law over a member is unified while the member's dictionary waiteth" $
      compileWith
        library
        "order_member_test.tung"
        """
        bring algebra/hath_one.tung
        bring class/equal_computed_to_equal.tung
        bring order/hath_order_computed.tung
        bring order/order_decidable.tung
        bring number/integer.tung
        bring finite/two.tung
        bring equal.tung
        let own: ((one @ℤ) ⊑ one) = yea ^ one ⊑1
        """,
    rejectContaining "an empty vector hath no head" "cannot unify" $
      compileWith library "vector_test.tung" "bring collection/vector.tung m let bad: ℤ ^ m~∅ m~head",
    rejectContaining "a lax identity maketh no partial order" "cannot unify" $
      compileWith
        library
        "order_decidable_test.tung"
        """
        bring class/equal_computed_to_equal.tung
        bring class/hath_equal_computed.tung
        bring order/hath_order_computed.tung
        bring order/order_decidable.tung
        bring finite/two.tung
        bring equal.tung
        type rank: * { lesser: rank, greater: rank }
        bizen: rank hath_≍ { _ ≍ _ ^ yea }
        bizen: rank ≍_to_= { _ ≍_= _ _ ^ sorry, _ ≍1 ^ =1 }
        bizen: rank order_decidable {
          _ ⊑ _ ^ yea,
          _ ⊑1 ^ =1,
          _ ⊑· _ ^ =1,
          _ ⊑_= _ _ _ ^ =1
        }
        """,
    rejectContaining "a partial order needeth a boolean equality that agreeth with =" "≍_to_=" $
      compileWith
        library
        "order_decidable_test.tung"
        """
        bring class/hath_equal_computed.tung
        bring order/hath_order_computed.tung
        bring order/order_decidable.tung
        bring finite/two.tung
        bring equal.tung
        type rank: * { lesser: rank, greater: rank }
        bizen: rank hath_≍ { _ ≍ _ ^ yea }
        bizen: rank hath_⊑ { _ ⊑ _ ^ yea }
        bizen: rank order_decidable { _ ⊑1 ^ =1, _ ⊑· _ ^ =1, _ ⊑_= _ _ _ ^ sorry }
        """,
    -- `𝟚` with each value its own reciprocal is the two-element field; a
    -- reciprocal that undoeth no multiplying is no division ring, nor is one
    -- that giveth `zero` other than `zero`.
    accepts "𝟚 is a division ring and a field" $
      compileWith library "field_test.tung" (twoField "a / ^ a"),
    rejectContaining "a lax reciprocal maketh no division ring" "cannot unify" $
      compileWith library "ring_division_test.tung" (twoField "_ / ^ nay"),
    rejectContaining "the reciprocal of zero must be zero" "cannot unify" $
      compileWith library "ring_division_test.tung" (twoField "_ / ^ yea"),
    -- `zero` alone is an ideal of `ℤ`; a part without `zero` is none.
    accepts "zero alone is an ideal of the integers" $
      compileWith library "ideal_test.tung" (integerIdeal "let zeros: {a: ℤ ^ a = +0} is_ideal ^ zero_is_ideal"),
    rejectContaining "a part without zero is no ideal" "cannot unify" $
      compileWith library "ideal_test.tung" (integerIdeal "let ones: {a: ℤ ^ a = +1} is_ideal ^ comatch { zero_in ^ =1, +_in ^ sorry, -_in ^ sorry, ·_in ^ sorry, in_· ^ sorry }"),
    -- the identity keepeth sums and products, so its kernel is an ideal; a
    -- shift keepeth no sum.
    accepts "the kernel of a ring homomorphism is an ideal" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "{a ^ a}" ++ "let ideal_kernel: (f kernel) is_ideal ^ f kernel_is_ideal "),
    rejectContaining "a shift is no ring homomorphism" "cannot unify" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "_ + +1")
  ]
    -- a class leaveth out a law that its others prove, and its module proveth it.
    ++ [ axiomFreeIn library ("a class need not state its law " ++ name) path [name]
       | (path, name) <- [("algebra/group_add.tung", "-_+"), ("algebra/group_multiply.tung", "/_·"), ("algebra/ring_division.tung", "/_·"), ("oid/groupoid.tung", "→/_→·"), ("class/topology.tung", "⟂_open")]
       ]
  where
    euclideanTest source =
      compileWith
        library
        "euclidean_test.tung"
        ( """
          bring algebra/euclidean.tung
          bring algebra/hath_divide_remainder.tung
          bring logic/and.tung
          bring number/integer.tung
          bring equal.tung

          """
            ++ source
        )
    integerHomomorphism function =
      "bring often.tung bring algebra/ideal.tung bring algebra/ring_homomorphism.tung bring equal.tung "
        ++ ("let map: [ℤ; ℤ] ^ " ++ function ++ "\n")
        ++ "let f: ℤ homomorphism ℤ ^ comatch { main ^ map, _ +_main _ ^ =1, _ ·_main _ ^ =1 } "
    integerIdeal declaration = "bring often.tung bring algebra/ideal.tung bring equal.tung " ++ declaration
    twoField reciprocal = "bizen: 𝟚 hath_/ { " ++ reciprocal ++ " }\n" ++ twoFieldLaws
    twoFieldLaws =
      """
      bring algebra/ring_division.tung
      bring algebra/field.tung
      bring algebra/hath_reciprocate.tung
      bring finite/two.tung
      bring equal.tung
      bizen: 𝟚 ring_division {
        equal one_≠_zero ^ match equal {},
        zero_/ ^ =1,
        a ·_/ nonzero ^ match a {
          yea ^ =1,
          nay ^ match =1 nonzero {}
        }
      }
      bizen: 𝟚 field {
        a ·_commute b ^ match a, b {
          yea, yea ^ =1,
          yea, nay ^ =1,
          nay, yea ^ =1,
          nay, nay ^ =1
        }
      }
      """

-- functors, natural transformations, limits, adjunctions, and duals reach
-- their laws on types; each structure that breaketh a law is rejected.
categoryCases :: Library -> [Test]
categoryCases library =
  [ -- a box keepeth identity and composition, and taking identity is
    -- natural; a pair whose map swappeth its sides keepeth no identity.
    accepts "a box is a functor with a natural identity that composeth" $
      functorTest
        """
        type box: [A: *; *] { wrap: [A; A box] }
        let box_⟶: * ⟶ *
          ^ comatch {
            main ^ box,
            f map ^ {a wrap ^ (a f) wrap},
            →1_map @A ^ {c: A box ^ match c { a wrap ^ =1 }} extend,
            f →·_map @A @B @C g ^ {c: A box ^ match c { a wrap ^ =1 }} extend
          }
        let same: box_⟶ ⟹ box_⟶ ^ box_⟶ ⟹1
        let twice: box_⟶ ⟹ box_⟶ ^ same ▮ same
        """,
    rejectContaining "a map that swappeth sides keepeth no identity" "cannot unify" $
      functorTest
        """
        type pair: [A: *; *] { both: [A; A; A pair] }
        let pair_⟶: * ⟶ *
          ^ comatch {
            main ^ pair,
            f map ^ {a both b ^ (b f) both (a f)},
            →1_map @A ^ {c: A pair ^ match c { a both b ^ =1 }} extend,
            f →·_map @A @B @C g ^ {c: A pair ^ match c { a both b ^ =1 }} extend
          }
        """,
    accepts "a functor on types is a functor of the category of functions" $
      functorTest
        """
        bring class/functor.tung
        bring type/option.tung
        let same: (option to_⟶) ⟹ (option to_⟶) ^ (option to_⟶) ⟹1
        """,
    -- an isomorphism is undone on both sides; a pair's swap is one, and a
    -- map undone on one side only is none.
    accepts "isomorphisms turn around and compose" $
      categoryTest
        [category "isomorphism"]
        """
        let swapped: [@A, @B: *; (A ∧ B) ≅ (B ∧ A)]
          ^ comatch { (a ⸴ b) forth ^ b ⸴ a, back ^ swap, forth_back ^ =1, back_forth ^ =1 }
        let twice: (ℤ ∧ 𝟚) ≅ (ℤ ∧ 𝟚) ^ swapped ≅· (swapped ≅/)
        """,
    rejectContaining "a map undone on one side only is no isomorphism" "cannot unify" $
      categoryTest [category "isomorphism"] "let bad: 𝟚 ≅ 𝟙 ^ comatch { _ forth ^ only, _ back ^ yea, forth_back ^ =1, back_forth ^ =1 }",
    -- a product is a limit of two objects: pairs factor a fan of two
    -- functions by pairing their outcomes and sums by `either`, and
    -- projections that both take the first side make no product.
    normalisesTo
      "the pair product's factor pairth outcomes"
      (categoryTest productPaths "let answer: ℤ ^ (+3 (({n: ℤ ^ n + +1} fan {n: ℤ ^ n · +2}) (∧_× @ℤ @ℤ).factor)) project₁")
      "answer"
      "+6",
    normalisesTo
      "the sum coproduct's factor taketh either side"
      (categoryTest (productPaths ++ [category "dual", "logic/or.tung"]) "let answer: ℤ ^ (+3 inject₀) (({n: ℤ ^ n + +1} fan @ @ @ @(ℤ dual~make) {_: 𝟚 ^ +0}) (∨_coproduct @ℤ @𝟚).factor)")
      "answer"
      "+4",
    rejectContaining "projections that both take the first side make no product" "cannot unify" $
      categoryTest
        [category "limit/product"]
        "let bad: ℤ × ℤ ^ (ℤ ∧ ℤ) product~make project₀ project₀ {f₀, f₁ ^ {c ^ (c f₀) ⸴ (c f₁)}} {_, _ ^ =1} {_, _ ^ =1} {@C, g, h, agree₀, agree₁ ^ sorry}",
    -- a terminal object is a limit of the empty diagram: two are isomorphic,
    -- and a type with two values hath two functions to it from any other.
    accepts "the terminal objects of types are isomorphic" $
      categoryTest (productPaths ++ [category "isomorphism"]) "let same: 𝟙 ≅ 𝟙 ^ 𝟙_terminal unique 𝟙_terminal",
    rejectContaining "a type with two values is not terminal" "cannot unify" $
      categoryTest [category "limit/terminal"] "let bad: * terminal~terminal ^ 𝟚 terminal~make {@A ^ {_ ^ yea}} {@A, f ^ =1}",
    -- a function equaliseth itself by `→1`, through which a fork
    -- factoreth as it is; so doth its coequaliser. a function and another
    -- that addeth one more are not equalised by `→1`.
    normalisesTo
      "a function's equaliser with itself factoreth a fork as it is"
      (categoryTest (limitPaths ++ map category ["limit/equaliser", "limit/coequaliser", "colimit", "dual", "isomorphism"]) equaliserSource)
      "answer"
      "+6",
    rejectContaining "two different functions are not equalised by identity" "cannot unify" $
      categoryTest
        [category "limit/equaliser"]
        "let bad: {n: ℤ ^ n + +1} equaliser {n: ℤ ^ n + +2} ^ ℤ equaliser~make {n: ℤ ^ n} =1 {h, _ ^ h} {_, _ ^ =1} {_, _, agree ^ agree}",
    -- the pullback of a function along `→1` is its domain, projected
    -- by `→1` and the function; so is the pushout. projecting by
    -- `→1` on both sides doth not commute.
    normalisesTo
      "a pullback along identity factoreth a square by its first side"
      (categoryTest (limitPaths ++ map category ["limit/pullback", "limit/pushout", "colimit", "dual", "isomorphism"]) pullbackSource)
      "answer"
      "+6",
    rejectContaining "projections that skip the function do not commute" "cannot unify" $
      categoryTest
        [category "limit/pullback"]
        "let f: [ℤ; ℤ] ^ {n ^ n + +1} let bad: f pullback {n: ℤ ^ n} ^ ℤ pullback~make {n: ℤ ^ n} {n: ℤ ^ n} =1 {h₀, _, _ ^ h₀} {_, _, _ ^ =1} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}",
    -- search findeth that `→1` and its composites are monic and epic;
    -- `split` buildeth a dictionary for a function with a retraction or a
    -- section. a function from `𝟘` is monic and one onto `𝟙` epic, each
    -- proved through its morphisms as functions; a constant function is not
    -- monic.
    accepts "identity and its composites are monic and epic, and split builds dictionaries" $
      categoryTest monicPaths monicSource,
    accepts "a function from the empty type is monic and one onto the unit type epic" $
      categoryTest
        monicPaths
        """
        bizen: (initial @ℤ) monic { g cancel @C h _ ^ {c: C ^ match c g {}} extend }
        bizen: ({_: 𝟚 ^ only}) epic { g cancel h agree ^ {u: 𝟙 ^ match u { only ^ agree =¨ {e ^ yea e} }} extend }
        """,
    rejectContaining "a constant function is not monic" "cannot unify" $
      categoryTest monicPaths "bizen: ({_: 𝟚 ^ yea}) monic { g cancel h agree ^ agree }",
    -- `𝟘` is the limit of the identity functor on types: a cone factoreth
    -- through its component at `𝟘`, which agreeth with each projection by
    -- the cone's naturality and not by computation.
    accepts "the empty type is the limit of the identity functor" $
      categoryTest limitPaths (emptyLimit "initial c.natural"),
    rejectContaining "a limit's factoring agreeth by naturality, not by computation" "cannot unify" $
      categoryTest limitPaths (emptyLimit "=1"),
    -- currying is an adjunction whose transpose curryeth; a counit that
    -- forgetteth the paired value breaketh a triangle.
    normalisesTo
      "the currying adjunction's transpose curryeth"
      (categoryTest (map category ["adjoint", "function"]) "let answer: ℤ ^ +3 ({p ^ match p { r ⸴ a ^ (r · +10) + a }} ♯ @∧_⊣_→) +1")
      "answer"
      "+13",
    rejectContaining "a counit that forgetteth its pair is no adjunction" "cannot unify" $
      categoryTest
        [category "adjoint", category "natural", category "functor" ++ " category_functor", "class/functor.tung"]
        """
        let bad: ((𝟚 ∧) to_⟶) ⊣ ((𝟚 →) to_⟶)
          ^ comatch {
            unit ^ comatch { _ main ^ {a, r ^ r ⸴ a}, _ natural ^ =1 },
            counit ^ comatch { _ main ^ {_ ⸴ f ^ yea f}, _ natural ^ =1 },
            triangle₀ @A ^ {p: 𝟚 ∧ A ^ match p { _ ⸴ _ ^ =1 }} extend,
            triangle₁ @B ^ {f: 𝟚 → B ^ =1} extend
          }
        """,
    -- with two categories in scope, each `→·` and `→1` taketh the category
    -- of its morphisms, even when the back triangle followeth the forth.
    accepts "an adjunction's triangles infer their categories" $
      categoryTest
        [category "functor"]
        """
        bundle adjoint: [@: A category; @: B category; F: A ⟶ B; G: B ⟶ A; *] {
          unit: [@a: A; a → ((a F.main) G.main)],
          counit: [@b: B; ((b G.main) F.main) → b],
          triangle₀: [@a: A;
            (((unit @a) F.map) →· (counit @(a F.main))) = →1],
          triangle₁: [@b: B;
            ((unit @(b G.main)) →· ((counit @b) G.map)) = →1]
        }
        """,
    -- the dual of functions composeth the other way round. a dual morphism is
    -- its base morphism, so the call nameth the dual objects.
    normalisesTo "dual morphisms compose the other way round" (categoryTest [category "dual"] (dualSource "let answer: ℤ ^ " "")) "answer" "+3",
    rejectContaining "a dual morphism doth not compose forwards" "cannot unify +3 with +4" $
      categoryTest [category "dual"] (dualSource "let bad: (" ") = +4 ^ =1"),
    -- a composite of functors mappeth inside both, and a functor search that
    -- faileth still faileth with the composite in scope.
    normalisesTo
      "a composite of functors mappeth inside both"
      (categoryTest ["type/composite.tung"] "let answer: (ℤ option) option ^ ((((+1 some) some) make: ℤ (option ⨾ option)) ¨ {a ^ a + +1}) unmake")
      "answer"
      "(+2 some) some",
    rejectContaining "a composite leaveth a failed functor search failing" "no bizen of class" $
      categoryTest ["type/composite.tung"] "type box: [A: *; *] { box_of: [A; A box] } let bad: [ℤ box; ℤ box] ^ {b ^ (¨ @box b {a: ℤ ^ a})}",
    -- pairs of objects have the product category: a morphism is a pair of
    -- morphisms, composed side by side, and one function is none.
    normalisesTo
      "product morphisms compose side by side"
      ( categoryTest
          [category "product"]
          """
          let step: (ℤ ⸴ ℤ) → (ℤ ⸴ ℤ) ^ {n: ℤ ^ n + +1} ⸴ {n: ℤ ^ n · +2}
          let twice: (ℤ ⸴ ℤ) → (ℤ ⸴ ℤ) ^ step →· @(* ∧ *) @ @(ℤ ⸴ ℤ) @(ℤ ⸴ ℤ) @(ℤ ⸴ ℤ) step
          let answer: ℤ ∧ ℤ ^ (+1 (twice project₀)) ⸴ (+1 (twice project₁))
          """
      )
      "answer"
      "+3 ⸴ +4",
    rejectContaining "one function is no product morphism" "cannot unify" $
      categoryTest [category "product"] "let bad: (ℤ ⸴ ℤ) → (ℤ ⸴ ℤ) ^ {n: ℤ ^ n}",
    -- a bifunctor on types is a bifunctor of the category of functions; a
    -- bimap that turneth a flag over keepeth no identity.
    normalisesTo
      "a bifunctor on types is a bifunctor of functions"
      (categoryTest bifunctorPaths "let answer: ℤ ∧ ℤ ^ (+1 ⸴ +2) ({a ^ a + +1} (category_bifunctor~bimap @* @* @* @∧) {b ^ b · +3})")
      "answer"
      "+2 ⸴ +6",
    rejectContaining "a bimap that turneth a flag over keepeth no identity" "cannot unify" $
      categoryTest
        bifunctorPaths
        """
        type flag: [A: *; B: *; *] { flag_of: [𝟚; A flag B] }
        bizen: flag category_bifunctor~bifunctor {
          _ map c ^ match c { yea flag_of ^ nay flag_of, nay flag_of ^ yea flag_of },
          →1_map @A @B ^ {c: A flag B ^ match c { _ flag_of ^ =1 }} extend,
          _ →·_map @A₀ @_ @_ @B₀ _ ^ {c: A₀ flag B₀ ^ match c { _ flag_of ^ =1 }} extend
        }
        """,
    -- contravariant functors and profunctors on types give a functor and a
    -- bifunctor from the dual of functions, and `contramap` composeth morphisms
    -- backwards.
    accepts "contravariant functors and profunctors reach categorical laws on dual functions" $
      categoryTest
        [ category "dual",
          category "functor" ++ " category_functor",
          category "bifunctor" ++ " category_bifunctor",
          category "yoneda",
          "class/functor/contravariant.tung",
          "class/functor/profunctor.tung"
        ]
        """
        let predicate_⟶ ^ (_ → 𝟚) contravariant~to_⟶
        let mapped: (+2 ({n: ℤ ^ +2 ⊑ n} ({n: ℤ ^ n + +1} (predicate_⟶.map @(ℤ dual~make) @(ℤ dual~make))))) = yea ^ =1
        let yoneda_back: (({n: ℤ ^ +2 ⊑ n} (lift @ @predicate_⟶ @(ℤ dual~make))) unlift) = {n: ℤ ^ +2 ⊑ n}
          ^ {n: ℤ ^ +2 ⊑ n} (unlift_lift @ @predicate_⟶ @(ℤ dual~make))
        let bimapped: (+2 ({n: ℤ ^ n + +4} (({n: ℤ ^ n + +1} ⸴ {n: ℤ ^ n · +3}) (category_bifunctor~map @{A, B ^ (A unmake) → B} @((→ @(*)) profunctor~to_bifunctor) @(ℤ dual~make) @(ℤ dual~make) @ℤ @ℤ)))) = +21 ^ =1
        """,
    accepts "couniversal and its unique witness dual universal morphisms" $
      categoryTest
        universalPaths
        """
        let bare_universal: ℤ couniversal (bare to_⟶)
          ^ comatch {
            object ^ ℤ dual~make,
            morphism ^ bare~unmake @ℤ,
            f factor ^ {b ^ (b bare~make) f},
            f factor_through @B ^ {a: (B dual~unmake) bare ^ match a { _ bare~make ^ =1 }} extend,
            f factor_unique @B g factoring ^ {b: B dual~unmake ^ factoring =¨ {e ^ (b bare~make) e}} extend
          }
        let bare_iso: ℤ ≅ ℤ ^ bare_universal couniversal~unique bare_universal
        """,
    rejectContaining "a constant map is not dual universal for bare" "cannot unify" $
      categoryTest
        universalPaths
        """
        let bad: ℤ couniversal (bare to_⟶)
          ^ comatch {
            object ^ ℤ dual~make,
            morphism ^ ({_: ℤ bare ^ +0}: (ℤ bare) → ℤ),
            f factor ^ {b ^ (b bare~make) f},
            _ factor_through ^ =1,
            factor_unique ^ sorry
          }
        """,
    rejectContaining "contramap doth not compose morphisms forwards" "cannot unify +3 with +4" $
      categoryTest
        ["class/functor/contravariant.tung"]
        """
        let bad: (+1 (<{contramap @(_ → ℤ), {n: ℤ ^ n}, {n: ℤ ^ n + +1}, {n: ℤ ^ n · +2}})) = (+1 (contramap @(_ → ℤ) {n: ℤ ^ n} ({n: ℤ ^ n + +1} →· {n: ℤ ^ n · +2}))) ^ =1
        """
  ]
  where
    category name = "oid/category/" ++ name ++ ".tung"
    bifunctorPaths = [category "bifunctor" ++ " category_bifunctor"]
    limitPaths = map category ["limit", "functor"]
    productPaths = map category ["function", "limit", "limit/product"]
    monicPaths = map category ["monic", "epic"]
    universalPaths = map category ["universal", "couniversal", "dual", "isomorphism"] ++ ["class/functor.tung", "type/bare.tung"]
    equaliserSource =
      """
      let f: [ℤ; ℤ] ^ {n ^ n + +1}
      let same: f equaliser f ^ ℤ equaliser~make {n: ℤ ^ n} =1 {h, _ ^ h} {_, _ ^ =1} {_, _, agree ^ agree}
      let answer: ℤ ^ +3 (({n: ℤ ^ n · +2} equaliser~fork =1) same.factor)
      let same_co: f coequaliser f ^ (ℤ dual~make) equaliser~make {n: ℤ ^ n} =1 {h, _ ^ h} {_, _ ^ =1} {_, _, agree ^ agree}
      let iso_co: ℤ ≅ ℤ ^ same_co colimit~unique same_co
      """
    pullbackSource =
      """
      let f: [ℤ; ℤ] ^ {n ^ n + +1}
      let along: f pullback {n: ℤ ^ n} ^ ℤ pullback~make {n: ℤ ^ n} f =1 {h₀, _, _ ^ h₀} {_, _, _ ^ =1} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}
      let agree: ({n: ℤ ^ n · +2} →· f) = ({n: ℤ ^ (n · +2) + +1} →· {n: ℤ ^ n}) ^ =1
      let answer: ℤ ^ +3 (({n: ℤ ^ n · +2} square {n: ℤ ^ (n · +2) + +1} agree) along.factor)
      let along_co: f pushout {n: ℤ ^ n} ^ (ℤ dual~make) pullback~make {n: ℤ ^ n} f =1 {h₀, _, _ ^ h₀} {_, _, _ ^ =1} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}
      let iso_co: ℤ ≅ ℤ ^ along_co colimit~unique along_co
      """
    monicSource =
      """
      let twice_monic: [@C: *; g, h: [C; ℤ]; agree: (g →· (→1 →· →1)) = (h →· (→1 →· →1)); g = h] ^ g monic~cancel h agree
      let twice_epic: [@C: *; g, h: [ℤ; C]; agree: ((→1 →· →1) →· g) = ((→1 →· →1) →· h); g = h] ^ g epic~cancel h agree
      let pair: [ℤ; ℤ ∧ ℤ] ^ {n ^ n ⸴ n}
      let pair_monic: pair monic ^ pair monic~split project₀ =1
      let project_epic: project₀ epic ^ project₀ epic~split pair =1
      let pair_cancel: [@C: *; g, h: [C; ℤ]; agree: (g →· pair) = (h →· pair); g = h] ^ g (monic~cancel @ @pair_monic) h agree
      """
    emptyLimit agree =
      "let empty_limit: (⟶1 @*) limit ^ comatch { cone ^ comatch { apex ^ 𝟘, project ^ initial, _ natural ^ {a: 𝟘 ^ match a {}} extend }, c factor ^ c.project @𝟘, c factor_→· @A ^ "
        ++ agree
        ++ ", g factor_unique @B h _ ^ {b: B ^ match b g {}} extend }"
    -- a test bringeth these modules and its own, each with any alias.
    categoryTest paths source =
      compileWith library "category_test.tung" $
        concatMap
          (\path -> "bring " ++ path ++ "\n")
          (["often.tung", "oid/category.tung", "oid/semigroupoid.tung", "combinator.tung", "equal.tung", "logic/and.tung", "number/integer.tung", "finite/one.tung", "type/option.tung", "finite/two.tung"] ++ paths)
          ++ source
    dualSource before after =
      "let f: [ℤ; ℤ] ^ {a ^ a + +1} let g: [ℤ; ℤ] ^ {a ^ a · +2} "
        ++ before
        ++ "+1 (f (→· @ @ @(ℤ dual~make) @(ℤ dual~make) @(ℤ dual~make)) g)"
        ++ after
    functorTest source = compileWith library "functor_test.tung" (functorPrelude ++ source)
    functorPrelude =
      """
      bring oid/category.tung
      bring oid/category/functor.tung category_functor
      bring oid/category/natural.tung
      bring combinator.tung
      bring equal.tung

      """

-- a relation with nothing smaller is well-founded, and recursion on it runneth
-- the step once.
accessibleCases :: Library -> [Test]
accessibleCases library =
  [normalisesTo "well-founded recursion computeth its step" (compileWith library "accessible_test.tung" source) "answer" "4"]
  where
    source =
      """
      bring type/accessible.tung
      bring finite/zero.tung
      let never: [_: ℕ; _: ℕ; *] ^ 𝟘
      let founded: ℕ wellfounded never ^ {x ^ {y, impossible ^ impossible ({}: [𝟘; ℕ accessible never y])} access}
      let answer: ℕ ^ 3 wellfounded_recur founded {x, _ ^ x next}
      """

-- a closed instance of a proved list theorem computeth to =1, while a
-- false theorem's recursive proof and function extensionality are rejected.
soundnessCases :: Library -> [Test]
soundnessCases library =
  [ normalisesTo
      "a closed instance of a proved theorem computeth to =1"
      ( compile
          """
          let closed: ((1 ‥ (2 ‥ ∅)) reverse $ reverse) = (1 ‥ (2 ‥ ∅)) ^ (1 ‥ (2 ‥ ∅)) reverse_reverse
          let direct: ((1 ‥ (2 ‥ ∅)) reverse $ reverse) = (1 ‥ (2 ‥ ∅)) ^ =1
          """
      )
      "closed"
      "direct",
    rejectContaining "appending is not commutative" "cannot unify" $
      compile "let bad: [a: ℕ list; b: ℕ list; (a · b) = (b · a)] ^ match a { ∅ ^ (b ·_∅) =/, first ‥ leftover ^ (leftover bad b) =¨ (first ‥) }",
    rejectContaining "pointwise same functions are not provably same" "cannot unify" $
      compile "let bad: [f: [ℕ; ℕ]; g: [ℕ; ℕ]; [n: ℕ; (n f) = (n g)]; f = g] ^ {_ ^ =1}"
  ]
  where
    compile source =
      compileWith library "soundness_test.tung" $
        unlines
          [ "bring equal.tung",
            "bring algebra/hath_multiply.tung",
            "bring collection/list.tung",
            "bring collection/list_theorem.tung",
            "bring number/natural.tung",
            "bring finite/two.tung",
            "bring finite/zero.tung"
          ]
          ++ source

loadedSourcesCase :: [(FilePath, String)] -> Map.Map String String -> IO Test
loadedSourcesCase files imports = do
  differences <- traverse differs files
  pure . pure $ listToMaybe (catMaybes differences)
  where
    differs (path, name) = do
      source <- readFile path
      pure $ case Map.lookup name imports of
        Just loaded | loaded == source -> Nothing
        _ -> Just ("loaded library source differs from " ++ path)

registryCase :: [(FilePath, String)] -> IO Test
registryCase registeredFiles = case lookup "often.tung" [(name, path) | (path, name) <- registeredFiles] of
  Nothing -> pure (pure (Just "the declared library lacks often.tung"))
  Just groundPath -> do
    files <- filesWithExtension ".tung" (takeDirectory groundPath)
    -- windows writeth one path with either separator.
    let registered = sort (nub (map (normalise . fst) registeredFiles))
        actual = sort (map normalise files)
    pure . pure $
      if registered == actual
        then Nothing
        else Just ("library registry differs from source tree: " ++ intercalate ", " (registered `symmetricDifference` actual))

symmetricDifference :: (Eq a) => [a] -> [a] -> [a]
symmetricDifference left right = filter (`notElem` right) left ++ filter (`notElem` left) right

-- the first fault that a check findeth in a library module's declarations,
-- each unwrapped from `show`.
firstModuleFault :: [(FilePath, String)] -> (FilePath -> String -> [Source.Declaration] -> Maybe String) -> Test
firstModuleFault files check = firstWrittenFault files \path name -> check path name . map Source.unshown

-- the same with each declaration as written.
firstWrittenFault :: [(FilePath, String)] -> (FilePath -> String -> [Source.Declaration] -> Maybe String) -> Test
firstWrittenFault files check = listToMaybe . catMaybes <$> traverse inspect files
  where
    inspect (path, name) = do
      source <- readFile path
      pure $ case Source.parseSource source of
        Left message -> Just ("parse " ++ path ++ ": " ++ message)
        Right declarations -> check path name declarations

noUmbrellaDependencyCase :: [(FilePath, String)] -> Test
noUmbrellaDependencyCase files = firstModuleFault files \path name declarations ->
  if name /= "often.tung" && "often.tung" `elem` [imported | Source.ImportDeclaration imported _ <- declarations]
    then Just (path ++ " imports the ground umbrella")
    else Nothing

groundEffectExportsCase :: Map.Map String String -> Test
groundEffectExportsCase =
  typeOkWith
    "ground effect exports"
    ( "bring often.tung "
        ++ "let echo:𝟙 effect ^ read bind { _ ^ >{then, 'a' write_line, random, 0 sleep, only unit} } "
        ++ "let task:(ℤ task) effect ^ (+1 unit) fork"
    )

systemExplicitCase :: Map.Map String String -> Test
systemExplicitCase = typeErrWith "ground doth not export system effects" "unknown name 'arguments'" "bring often.tung let args ^ arguments"

runnerEffectsCase :: Map.Map String String -> Test
runnerEffectsCase imports =
  expectEq "runner effects" "type ok" (Harness.checkSource True source imports)
  where
    source =
      "bring often.tung bring effect/clock.tung bring effect/process.tung bring effect/system.tung bring web/server.tung bring collection/list.tung bring type/option.tung "
        ++ "let route:[_: request; response effect] ^ 'ok' ok $ unit "
        ++ "let main:𝟙 effect ^ >{then, arguments, 'TUNG_SETTING' environment, unix_time, 'true' process~run ∅, 8080 serve route $ void}"

primitiveCatalogueCase :: Map.Map String String -> Test
primitiveCatalogueCase imports = pure $ case traverse Source.parseSource (Map.elems imports) of
  Left message -> Just ("primitive catalogue parse: " ++ message)
  Right programs
    | Set.size catalogued /= length hostBindings -> Just "host catalogue repeateth a key"
    | catalogued /= declared -> Just "host catalogue and foreign declarations differ"
    -- the evaluator performeth an argumentless binding as an effect.
    | any (argumentless . hostSignature) hostBindings -> Just "host catalogue containeth an argumentless binding that is not an effect"
    | otherwise -> Nothing
    where
      declared = Set.fromList [hostKey | Source.HostDeclaration {Source.hostKey} <- map Source.unshown (concat programs)]
  where
    catalogued = Set.fromList [hostName | HostBinding {hostName} <- hostBindings]
    argumentless HostSignature {hostArguments, hostResult} = null hostArguments && not (isEffect hostResult)
    isEffect (HostApp "effect" _) = True
    isEffect _ = False

-- a module showeth at most one data type; those a proof keepeth to itself are
-- free.
oneDataTypeCase :: [(FilePath, String)] -> Test
oneDataTypeCase files = firstWrittenFault files \path _ declarations ->
  case length [() | Source.ShownDeclaration (Source.InductiveDeclaration {}) <- declarations] of
    count | count > 1 -> Just (path ++ " showeth " ++ show count ++ " data types")
    _ -> Nothing

-- classical logic is only for who bringeth it: no library module may, but
-- those of the classical real line, its calculus, the roots of polynomials over
-- it, and the complete lattice of booleans, and nothing else may bring those.
classicalImportCase :: [(FilePath, String)] -> Test
classicalImportCase files = firstModuleFault files \path name declarations ->
  if not (classical name) && any classical [imported | Source.ImportDeclaration imported _ <- declarations]
    then Just (path ++ " imports classical logic")
    else Nothing
  where
    classical name =
      name
        `elem` [ "calculus/cauchy.tung",
                 "calculus/ceiling.tung",
                 "calculus/compact_interval.tung",
                 "calculus/constant.tung",
                 "calculus/convergent.tung",
                 "calculus/exponent.tung",
                 "calculus/extreme.tung",
                 "calculus/halving.tung",
                 "calculus/integral.tung",
                 "calculus/intermediate.tung",
                 "calculus/mean.tung",
                 "calculus/rolle.tung",
                 "calculus/series.tung",
                 "calculus/series_power.tung",
                 "calculus/sine.tung",
                 "calculus/term.tung",
                 "logic/classical.tung",
                 "number/continuum_real.tung",
                 "number/polynomial/root.tung",
                 "order/lattice_complete_classical.tung"
               ]

-- a proof in a library module resteth on `peirce` and on no hole or other
-- axiom. a module that bringeth not the axiom itself nameth it by its file.
peirceAlone :: Library -> String -> String -> String -> Test
peirceAlone library label path name = expectEq label (Right [True]) do
  checked <- auditingModule library path [name]
  audit <- Source.auditProof checked name
  pure [any (`isSuffixOf` Source.dependencyName used) ["::peirce", "~peirce"] | used <- Source.auditDependencies audit, Source.dependencyKind used `elem` [Source.AxiomDependency, Source.SorryDependency]]

-- both parts of the fundamental theorem of calculus use `peirce` alone and hold
-- of the real line. the second needeth its ends in order, and the rise of the
-- function from the first end to the second.
calculusCases :: Library -> [Test]
calculusCases library =
  [ peirceAlone library (name ++ " resteth on peirce's law alone") "calculus/integral.tung" name
  | name <- ["∫_∂", "∂_∫"]
  ]
    ++ [ peirceAlone library (name ++ " resteth on peirce's law alone") path name
       | (path, name) <- [("calculus/extreme.tung", "make"), ("calculus/intermediate.tung", "intermediate"), ("calculus/compact_interval.tung", "interval_compact"), ("calculus/mean.tung", "make"), ("calculus/cauchy.tung", "converge"), ("calculus/series_power.tung", "∂_power"), ("calculus/exponent.tung", "exponent_+"), ("calculus/sine.tung", "sine_cosine")]
       ]
    ++ [ axiomFreeIn library "the laws of limits use no axiom" "calculus/limit.tung" ["limit_unique", "limit_+", "limit_scale", "limit_within"],
         axiomFreeIn library "the topology of the line useth no axiom" "calculus/topology_line.tung" ["topology_part", "above_open", "below_open", "continuous_to_open", "open_to_continuous", "topology_part_hausdorff"],
         accepts "a continuous function on the real line hath a greatest value and taketh every one between" $
           shaped "let most: [f: [line; line]; a, b: line; order: a continuum~≤ b; law: f continuous a b; (f greatest a b) truncate] ^ f extreme~make a b order law let met: [f: [line; line]; a, b, w: line; order: a continuum~≤ b; law: f continuous a b; low: (a f) continuum~≤ w; high: w continuum~≤ (b f); (f reached a b w) truncate] ^ f intermediate a b w order law low high",
         accepts "an interval of the real line is compact" $
           shaped "let whole: [@: R continuum; a, b: R; compact_in @((a interval b) member) @((a interval b) topology_part)] ^ a interval_compact b let real ^ whole @line let apart ^ topology_part_hausdorff @line",
         accepts "the exponent, the sine, and the cosine of a real number obey their laws" $
           series "let sum: [x, y: ℝ quotient ≈; ((x + y) exponent) = ((x exponent) · (y exponent))] ^ x exponent_+ y let round: [x: ℝ quotient ≈; (((x sine) · (x sine)) + ((x cosine) · (x cosine))) = one] ^ x sine_cosine",
         rejectContaining "the derivative of the cosine is not the sine" "unify" $
           series "let bad: [@: R continuum; a, b: R; {x: R ^ x sine} ∂ cosine a b] ^ a ∂_cosine b",
         accepts "the exponent hath a mean value" $
           series "let steep: [@: R continuum; a, b: R; gap: (b + (a -)) 0<; ((exponent @R) mean exponent a b) truncate] ^ (exponent @R) mean~make (exponent @R) a b gap (a ∂_exponent b)",
         rejectContaining "a mean value needeth its ends in order" "unify" $
           series "let bad: [@: R continuum; a, b: R; gap: (a + (b -)) 0<; ((exponent @R) mean exponent a b) truncate] ^ (exponent @R) mean~make (exponent @R) a b gap (a ∂_exponent b)",
         rejectContaining "a greatest value needeth an interval that is not empty" "unify" $
           shaped "let bad: [f: [line; line]; a, b: line; order: b continuum~≤ a; law: f continuous a b; (f greatest a b) truncate] ^ f extreme~make a b order law",
         rejectContaining "a function taketh not each value above its own" "unify" $
           shaped "let bad: [f: [line; line]; a, b, w: line; order: a continuum~≤ b; law: f continuous a b; low: (a f) continuum~≤ w; high: (b f) continuum~≤ w; (f reached a b w) truncate] ^ f intermediate a b w order law low high"
       ]
    ++ [ accepts "an integral over the real line hath its function for derivative" $
           calculus "let first:[f:[line; line]; a, b:line; f continuous a b; f ∂ (f ∫ a) a b] ^ f ∫_∂ a b",
         accepts "the integral of a derivative over the real line is a rise" $
           calculus (second "a continuum~≤ b" "((b f) + ((a f) -))"),
         rejectContaining "an integral needeth its ends in order" "unify" $
           calculus (second "b continuum~≤ a" "((b f) + ((a f) -))"),
         rejectContaining "the rise goeth from the first end to the second" "unify" $
           calculus (second "a continuum~≤ b" "((a f) + ((b f) -))")
       ]
  where
    second order rise =
      "let second:[f, g:[line; line]; a, b:line; order:" ++ order ++ "; law:g ∂ f a b; smooth:g continuous a b; (g ∫ a b) = " ++ rise ++ "] ^ f ∂_∫ g a b order law smooth"
    series = bringing library ["algebra/continuum", "algebra/hath_add", "algebra/hath_multiply", "algebra/hath_negate", "algebra/hath_one", "calculus/bound", "calculus/derivative", "calculus/exponent", "calculus/mean", "calculus/sine", "equal", "homotopy/quotient", "homotopy/truncate", "number/continuum_real", "number/real", "number/real_quotient"]
    shaped source =
      bringing library ["algebra/continuum", "calculus/compact_interval", "calculus/derivative", "calculus/extreme", "calculus/intermediate", "calculus/topology_line", "class/topology/separation", "homotopy/quotient", "homotopy/truncate", "number/continuum_real", "number/real", "number/real_quotient"] $
        "let line:* ^ ℝ quotient ≈ " ++ source
    calculus source =
      compileWith library "calculus_test.tung" $
        unwords ["bring " ++ path ++ ".tung" | path <- ["algebra/continuum", "algebra/hath_add", "algebra/hath_negate", "calculus/derivative", "calculus/integral", "homotopy/quotient", "equal", "number/continuum_real", "number/real", "number/real_quotient"]]
          ++ " let line:* ^ ℝ quotient ≈ "
          ++ source

-- the fundamental theorem of algebra useth `peirce` alone, holdeth of every
-- polynomial that is not constant, and needeth its leading coefficient.
polynomialCases :: Library -> [Test]
polynomialCases library =
  [ peirceAlone library "the fundamental theorem of algebra resteth on peirce's law alone" "number/polynomial/root.tung" "fundamental_theorem_real",
    accepts "a cubic over the real line hath a root" $
      root "let cubic:[a, b, c, d:plane; apart:d ≠ zero; ((a ‥ (b ‥ (c ‥ list~∅))) value d _) root] ^ a fundamental_theorem_real (b ‥ (c ‥ list~∅)) d apart",
    rejectContaining "a polynomial with no leading coefficient hath no promised root" "unify" $
      root "let bad:[a, b, d:plane; apart:b ≠ zero; ((a ‥ (b ‥ list~∅)) value d _) root] ^ a fundamental_theorem_real (b ‥ list~∅) d apart",
    rejectContaining "a constant hath no promised root" "unify" $
      root "let bad:[d:plane; apart:d ≠ zero; (list~∅ value d _) root] ^ d fundamental_theorem_real list~∅ d apart",
    accepts "the solver proveth an identity of commutative rings" $
      solver "(v₀ · v₀) + (v₁ · v₁)",
    rejectContaining "the solver rejecteth a false identity" "unify" $
      solver "(v₀ · v₀) + (v₁ · v₀)"
  ]
  where
    root source =
      compileWith library "root_test.tung" $
        unwords ["bring " ++ path ++ ".tung" | path <- ["algebra/hath_zero", "algebra/ring_commutative", "collection/list", "homotopy/quotient", "equal", "number/complex", "number/complex_real", "number/ring_complex", "number/polynomial", "number/polynomial/root", "number/real", "number/continuum_real", "number/real_quotient"]]
          ++ " let plane:* ^ ℂ "
          ++ source
    solver value =
      compileWith library "solve_test.tung" $
        "bring algebra/hath_add.tung bring algebra/hath_multiply.tung bring algebra/hath_negate.tung bring algebra/ring_commutative.tung bring algebra/ring_solve.tung bring collection/list.tung bring equal.tung "
          ++ "let same:[@:A ring_commutative; a, b:A; (((a + b) · (a + (b -))) + ((b · b) + (b · b))) = ((a · a) + (b · b))] ^ (a ‥ (b ‥ list~∅)) solve (((v₀ + v₁) · (v₀ + (v₁ -))) + ((v₁ · v₁) + (v₁ · v₁))) ("
          ++ value
          ++ ") =1"

-- a derivative rule taketh the derivatives of the parts, and none needeth an
-- axiom.
ruleCases :: Library -> [Test]
ruleCases library =
  [ axiomFreeIn library (name ++ " useth no axiom") ("calculus/" ++ path ++ ".tung") [name]
  | (path, name) <- [("derivative_rule", "∂_+"), ("derivative_rule", "∂_continuous"), ("derivative_product", "∂_·"), ("derivative_chain", "∂_→·"), ("derivative_power", "∂_↑")]
  ]
    ++ [ accepts "a cube hath three squares for derivative" $
           rule "let cube:[@:R continuum; a, b:R; {x ^ (3 times one) · (2 ↑ x)} ∂ {x ^ 3 ↑ x} a b] ^ 2 ∂_↑ a b",
         rejectContaining "the derivative of a product is not the product of the derivatives" "cannot unify" $
           rule "let bad:[@:R continuum; g₀, f₀, g₁, f₁:[R; R]; a, b:R; first:g₀ ∂ f₀ a b; other:g₁ ∂ f₁ a b; {x ^ (x g₀) · (x g₁)} ∂ {x ^ (x f₀) · (x f₁)} a b] ^ g₀ ∂_· f₀ g₁ f₁ a b first other"
       ]
  where
    rule = bringing library ["algebra/continuum", "algebra/hath_multiply", "algebra/hath_one", "algebra/power", "algebra/ring_commutative", "calculus/derivative", "calculus/derivative_power", "calculus/derivative_product"]

-- counting is by bijections, so a type hath one count.
functionCases :: Library -> [Test]
functionCases library =
  [ accepts "the functions from two values to two values are four" $
      counted "let four:[𝟚; 𝟚] finite 4 ^ 𝟚_finite function_finite 𝟚_finite",
    rejectContaining "the functions from two values to two values are not three" "cannot unify 4 with 3" $
      counted "let bad:[𝟚; 𝟚] finite 3 ^ 𝟚_finite function_finite 𝟚_finite",
    accepts "a type hath one count" $
      counted "let one:[n:ℕ; other:𝟚 finite n; n = 2] ^ other finite_unique 𝟚_finite",
    rejectContaining "a constant function is not injective" "cannot unify" $
      counted "let bad:({_:𝟚 ^ yea}) injective ^ {_, _, same ^ same}",
    accepts "no injection goeth from three values to two" $
      counted "let crowded:[A:*; three:A finite 3; f:A ↣ 𝟚; 𝟘] ^ three count~pigeonhole 𝟚_finite =1 f",
    rejectContaining "a constant function is no injection" "cannot unify" $
      counted "let bad:𝟚 ↣ 𝟚 ^ comatch { _ main ^ yea, _ main_injective _ same ^ same }",
    rejectContaining "a constant function is no surjection" "cannot unify" $
      counted "let bad:𝟚 ↠ 𝟚 ^ comatch { _ main ^ yea, main_surjective ^ →1_surjective }"
  ]
  where
    counted = bringing library ["finite/count", "finite/two", "finite/zero", "equal", "number/natural", "relation/function", "relation/injection", "relation/surjection"]

-- `≤` is a proposition and `⊑` a boolean, each defined by itself, and `⊑_to_≤`
-- relateth them.
orderCases :: Library -> [Test]
orderCases library =
  [ axiomFree "inclusion and the bounds of a lattice use no axiom" (ordered laws) ["included", "included_same", "least"],
    axiomFree "the order of the real line useth no axiom" (real "let same: [s, t: ℝ quotient ≈; st: s ≤ t; ts: t ≤ s; s = t] ^ s ≤_= t st ts") ["same"],
    axiomFreeIn library "the equations of a semilattice use no axiom" "order/semilattice_lower.tung" ["⊓_swallow", "⊓_commute", "⊓_⊓", "≤_to_⊓", "⊓_to_≤", "from_⊓"],
    axiomFreeIn library "the equations of a lattice use no axiom" "order/lattice.tung" ["⊓_⊔_swallow", "⊔_⊓_swallow", "from_⊓_⊔"],
    accepts "the order of a continuum is a partial order" $
      ordered "bring algebra/continuum.tung bring calculus/order_continuum.tung let line: [@: R continuum; R order] ^ order_continuum~to_order",
    axiomFree "`⊑` and `≤` agree on numbers, lists, and sets with no axiom" (ordered agreeing) ["natural", "integer", "rational", "listed", "set_of"],
    accepts "a boolean comparison proveth a bound of large literals" $
      ordered "let below: 1000000 ≤ 2000000 ^ 1000000 ⊑_≤ 2000000 =1",
    accepts "a bound on naturals is a sum" $
      ordered "let below: 1 ≤ 3 ^ comatch { preimage ^ 2, reach ^ =1 }",
    rejectContaining "a boolean comparison proveth no wrong bound" "cannot unify" $
      ordered "let bad: 2 ≤ 1 ^ 2 ⊑_≤ 1 =1",
    axiomFreeIn library "complete lattices use no axiom" "order/lattice_complete.tung" ["from_⨆"],
    axiomFree "subsets have every union and intersection with no axiom" (complete families) ["union", "intersection", "subset_least", "lattice_of", "agreeing", "both", "bounded", "full", "none"],
    rejectContaining "booleans are no complete lattice" "no bizen of class 'lattice_complete~lattice_complete'" $
      complete "let bad: [f: [𝟚; 𝟚]; 𝟚] ^ f ⨆",
    rejectContaining "one of two truth values doth not tell which" "cannot unify" $
      complete "let bad: [a, b: truth; held: (a ⊔ b).main; a.main] ^ held project₀",
    rejectContaining "the greatest truth value is not at most the least" "cannot unify" $
      complete "let bad: (⊤ @truth) ≤ (⟂ @truth) ^ {held ^ held}",
    rejectContaining "a join is not at most a meet" "cannot unify" $
      complete "let bad: [@A: *; f: [A; truth]; (f ⨆) ≤ (f ⨅)] ^ {held ^ {a ^ held}}",
    axiomFreeIn library "heyting algebras use no axiom" "order/heyting.tung" ["⇨_apply", "≤_to_⇨", "⇨_to_≤", "≤_⇨_⇨", "to_distributive"],
    accepts "truth values, subsets, and bounded total orders have an implication" $
      implication
        """
        let denied: [@A: *; p: [A; truth]; p ≤ ((p ⇨ ⟂) ⇨ ⟂)] ^ p ≤_⇨_⇨ ⟂
        let applied: [a, b: truth; held: (a ⇨ b).main; given: a.main; b.main] ^ given held
        let computed: (yea ⇨ nay) = nay ^ =1
        let middle: (mid ⊔ (mid ⇨ ⟂)) = mid ^ =1
        """,
    rejectContaining "a value joined to its denial need not be the greatest" "cannot unify" $
      implication "let bad: (mid ⊔ (mid ⇨ ⟂)) = ⊤ ^ =1",
    rejectContaining "an implication giveth nothing without its premise" "cannot unify" $
      implication "let bad: [a, b: truth; held: (a ⇨ b).main; b.main] ^ held",
    rejectContaining "a bounded lattice need have no implication" "no bizen of class 'heyting~heyting'" $
      implication "let bad: [@: A lattice_bounded; a, b: A; A] ^ a ⇨ b",
    axiomFreeIn library "complete heyting algebras use no axiom" "order/heyting_complete.tung" ["⊓_⨆", "⨆_⇨"],
    accepts "a subset's meet distributeth over any union" $
      frame "let spread: [@A, @I: *; p: [A; truth]; f: [I; A; truth]; (p ⊓ (f ⨆)) = ({i ^ p ⊓ (i f)} ⨆)] ^ p ⊓_⨆ f",
    rejectContaining "a join doth not distribute over any meet" "cannot unify" $
      frame "let bad: [@: A heyting_complete; @I: *; a: A; f: [I; A]; (a ⊔ (f ⨅)) = ({i ^ a ⊔ (i f)} ⨅)] ^ a ⊓_⨆ f",
    axiomFreeIn library "boolean algebras use no axiom" "order/boole.tung" ["∁_unique", "∁_∁", "∁_≤", "∁_⊔", "∁_⊓", "to_heyting", "⇨_="],
    accepts "powersets obey de morgan's law" $
      boolean "let morgan: [@A: *; p, q: A powerset; ((p ⊓ q) ∁) = ((p ∁) ⊔ (q ∁))] ^ p ∁_⊓ q",
    accepts "a boolean algebra's implication is made of its complement" $
      boolean "let sets: [@A: *; p, q: A powerset; (p ⇨ q) = ((p ∁) ⊔ q)] ^ p ⇨_= q",
    rejectContaining "an implication is not made of the wrong complement" "cannot unify" $
      boolean "let bad: [@: carrier boole; a, b: carrier; (a ⇨ b) = ((b ∁) ⊔ a)] ^ a ⇨_= b",
    rejectContaining "a complement of a meet is not a meet" "cannot unify" $
      boolean "let bad: [@A: *; p, q: A powerset; ((p ⊓ q) ∁) = ((p ∁) ⊓ (q ∁))] ^ p ∁_⊓ q",
    axiomFreeIn library "monotone functions use no axiom" "order/monotone.tung" ["monotone_is_proposition", "→1_monotone", "→·_monotone", "monotone_⊓", "monotone_⊔"],
    axiomFreeIn library "galois connections use no axiom" "order/galois.tung" ["unit", "counit", "fore_monotone", "hind_monotone", "⊣1", "⊣·", "fore_hind_fore", "hind_fore_hind", "fore_unique", "hind_unique", "fore_⊔", "hind_⊓", "fore_⨆", "hind_⨅", "⊓_⊣_⇨", "image_⊣_preimage", "preimage_⊣_image_only"],
    accepts "an implication into a meet is a meet of implications" $
      connected "let spread: [@: carrier heyting; a, b, c: carrier; (a ⇨ (b ⊓ c)) = ((a ⇨ b) ⊓ (a ⇨ c))] ^ (a ⊓_⊣_⇨) hind_⊓ b c",
    accepts "a preimage keepeth every union" $
      connected "let kept: [@A, @B, @I: *; f: [A; B]; q: [I; B; truth]; ((q ⨆) preimage f) = ({i ^ (i q) preimage f} ⨆)] ^ (f preimage_⊣_image_only) fore_⨆ q",
    rejectContaining "a fore function need not keep meets" "cannot unify" $
      connected "let bad: [@: A lattice; @: B lattice; @f: [A; B]; @g: [B; A]; adjoint: f ⊣ g; a, b: A; ((a ⊓ b) f) = ((a f) ⊓ (b f))] ^ adjoint fore_⊔ a b",
    axiomFreeIn library "knaster and tarski's fixed points use no axiom" "order/fixed.tung" ["least_≤", "≤_greatest", "least_fixed", "greatest_fixed", "least_≤_fixed", "fixed_≤_greatest"],
    accepts "a monotone function of a powerset hath a least fixed point" $
      fixing "let kept: [@A: *; f: [A powerset; A powerset]; keep: f monotone; ((f least) f) = (f least)] ^ f least_fixed keep",
    rejectContaining "a function that is not monotone need have no fixed point" "cannot unify" $
      fixing "let bad: [@_: A lattice_complete; f: [A; A]; ((f least) f) = (f least)] ^ f least_fixed (→1_monotone @A)",
    expectEq "the join of a family of subsets resteth on peirce's law alone" (Right ["logic/classical.tung::peirce"]) do
      checked <- joined
      audit <- Source.auditProof checked "union"
      pure [Source.dependencyName used | used <- Source.auditDependencies audit, Source.dependencyKind used `elem` [Source.AxiomDependency, Source.SorryDependency]],
    axiomFree "beside the classical lattice, joins of two booleans and of truth values use no axiom" joined ["pair", "truths", "general"],
    rejectContaining "without the classical lattice, a family of booleans hath no join" "no bizen of class" $
      bringing library ["finite/two", "order/lattice_complete"] "let bad: [@I: *; f: [I; 𝟚]; 𝟚] ^ f ⨆",
    rejectContaining "truth values are no boolean algebra without an axiom" "no bizen of class" $
      boolean "let bad: [a: truth; ((a ∁) ∁) = a] ^ ∁_∁",
    axiomFreeIn library "the lattice of bags useth no axiom" "collection/bag.tung" ["extend", "count_⊓", "count_⊔"],
    axiomFree "bags and unempty lists have the laws of their orders with no axiom" (gathered lawful) ["bag_order", "bag_agree", "bag_lattice", "bag_least", "unempty_order", "unempty_agree"],
    normalisesAll
      "bags are ordered by how often they hold each value"
      (gathered few_many)
      [ ("(few ⊓ many) to @string", "'{2}'"),
        ("(few ⊔ many) to @string", "'{1, 2, 2, 3}'"),
        ("few ⊑ (few ⊔ many)", "yea"),
        ("(few ⊓ many) ⊑ many", "yea"),
        ("few ⊑ many", "nay"),
        ("many ⊑ few", "nay"),
        ("(+2 ‥′ list~∅) ⊑ (+2 ‥′ (+0 ‥ list~∅))", "yea"),
        ("(+2 ‥′ list~∅) ⊑ (+1 ‥′ (+3 ‥ list~∅))", "nay")
      ],
    rejectContaining "a bag holding a value twice is not within one holding it once" "cannot unify" $
      gathered (few_many ++ "let bad: few ≤ many ^ few ⊑_≤ many =1"),
    rejectContaining "an unempty list is not at most its beginning" "cannot unify" $
      gathered "let bad: (1 ‥′ (0 ‥ list~∅)) ≤ (1 ‥′ list~∅) ^ (1 ‥′ (0 ‥ list~∅)) ⊑_≤ (1 ‥′ list~∅) =1",
    rejectContaining "a type with `⊑` alone hath no `≤`" "no bizen of class 'preorder~preorder'" $
      ordered "let bad: [@: A order_total_decidable; a: A; a ≤ a] ^ a ≤1",
    rejectContaining "a total order whose `≤` is unknown is no lattice" "no bizen of class" $
      ordered "let bad: [@: A order_total_decidable; a, b: A; A] ^ a ⊓ b",
    rejectContaining "the sequences behind the reals have no order in `=`" "no bizen of class 'order~order'" $
      real "let bad: [a, b: ℝ; ab: a ≤ b; ba: b ≤ a; a = b] ^ a ≤_= b ab ba",
    axiomFree "the sequences behind the reals are a prelattice with no axiom" (real "let lesser: [a, b, c: ℝ; ab: a ≤ b; (a ⊓ c) ≤ (b ⊔ c)] ^ (a ⊓_≤_fore c) ≤· @ @ @(a ⊓ c) @a @(b ⊔ c) (ab ≤· @ @ @a @b @(b ⊔ c) (b ≤_⊔_fore c)) let greatest: [a, b, c: ℝ; ca: c ≤ a; cb: c ≤ b; c ≤ (a ⊓ b)] ^ c ≤_⊓ a b ca cb") ["lesser", "greatest"],
    rejectContaining "a prelattice hath no antisymmetry" "no bizen of class 'order~order'" $
      real "let bad: [@: A prelattice; a, b: A; (a ⊓ b) = (b ⊓ a)] ^ (a ⊓ b) ≤_= (b ⊓ a) (b ≤_⊓ a (a ⊓ b) (a ⊓_≤_hind b) (a ⊓_≤_fore b)) (a ≤_⊓ b (b ⊓ a) (b ⊓_≤_hind a) (b ⊓_≤_fore a))"
  ]
  where
    ordered = bringing library ["collection/list", "collection/list_order", "collection/set", "finite/two", "homotopy/fibre", "homotopy/quotient", "homotopy/truth", "equal", "number/integer", "number/natural", "number/rational", "order/hath_join", "order/hath_meet", "order/order_computed_to_order", "order/hath_order_computed", "order/lattice", "order/order", "order/preorder", "order/presemilattice_lower", "order/presemilattice_upper", "order/order_total_decidable", "order/semilattice_lower", "order/semilattice_upper"]
    real = bringing library ["algebra/hath_zero", "homotopy/quotient", "equal", "number/real", "number/real_quotient", "order/hath_join", "order/hath_meet", "order/order", "order/prelattice", "order/preorder", "order/presemilattice_lower", "order/presemilattice_upper"]
    complete = bringing library ["equal", "finite/one", "finite/two", "finite/zero", "homotopy/truth", "homotopy/truth_lattice", "logic/and", "order/hath_bottom", "order/hath_join", "order/hath_meet", "order/hath_top", "order/lattice", "order/lattice_complete", "order/order", "order/preorder", "order/presemilattice_lower", "order/presemilattice_upper", "order/semilattice_lower", "order/semilattice_lower_bounded", "order/semilattice_upper", "order/semilattice_upper_bounded"]
    frame = bringing library ["equal", "homotopy/truth", "homotopy/truth_lattice", "order/heyting_complete"]
    connected = bringing library ["equal", "homotopy/truth", "homotopy/truth_lattice", "order/galois", "order/heyting", "order/lattice", "order/lattice_complete", "order/preimage"]
    fixing = bringing library ["collection/powerset", "equal", "order/fixed", "order/lattice_complete", "order/lattice_complete_classical", "order/monotone"]
    joined =
      bringing
        library
        ["collection/powerset", "equal", "finite/two", "homotopy/truth", "order/lattice", "order/lattice_complete", "order/lattice_complete_classical"]
        """
        let union: [@A, @I: *; f: [I; A powerset]; A powerset] ^ f ⨆
        let pair: (yea ⊔ nay) = yea ^ =1
        let truths: [@I: *; f: [I; truth]; truth] ^ f ⨆
        let general: [@: carrier lattice_complete; @I: *; f: [I; carrier]; carrier] ^ f ⨆
        """
    boolean = bringing library ["collection/powerset", "equal", "homotopy/truth", "homotopy/truth_lattice", "order/boole"]
    implication = bringing library ["equal", "finite/three", "finite/two", "homotopy/truth", "homotopy/truth_lattice", "order/heyting", "order/lattice_bounded"]
    families =
      """
      let union: [@A, @I: *; f: [I; A; truth]; i: I; a: A; held: (i f a).main; (a (f ⨆)).main] ^ held (a (f ≤_⨆ i))
      let intersection: [@A, @I: *; f: [I; A; truth]; a: A; all: [i: I; (i f a).main]; (a (f ⨅)).main] ^ all
      let subset_least: [@A, @I: *; f: [I; A; truth]; p: [A; truth]; each: [i: I; (i f) ≤ p]; (f ⨆) ≤ p] ^ f ⨆_≤ p each
      let lattice_of: [@: A lattice_complete; a, b: A; (a ⊓ (a ⊔ b)) = a] ^ a ⊓_⊔_swallow b
      let agreeing: [@: A lattice_complete; a, b: A; below: a ≤ b; (a ⊓ b) = a] ^ a ≤_to_⊓ b below
      let both: [@A: *; p, q: [A; truth]; a: A; held: (a (p ⊓ q)).main; (a p).main] ^ held project₀
      let bounded: [@: A lattice_complete; a: A; (⟂ ≤ a) ∧ (a ≤ ⊤)] ^ (a ⟂_≤) ⸴ (a ≤_⊤)
      let full: [@A: *; a: A; (a (⊤ @[A; truth])).main] ^ only
      let none: [@A: *; a: A; held: (a (⟂ @[A; truth])).main; 𝟘] ^ held
      """
    gathered = bringing library ["class/hath_to", "collection/bag", "collection/list", "collection/unempty", "collection/unempty_order", "equal", "finite/two", "number/integer", "number/natural", "order/hath_bottom", "order/hath_join", "order/hath_meet", "order/hath_top", "order/hath_order_computed", "order/lattice_distributive", "order/order", "order/preorder", "order/presemilattice_lower", "order/presemilattice_upper", "order/order_computed_to_order", "order/order_total_decidable", "order/semilattice_lower", "order/semilattice_upper", "order/semilattice_upper_bounded"]
    few_many =
      """
      let few: ℤ bag ^ (+2 ‥ (+1 ‥ (+2 ‥ list~∅))) to @(ℤ bag)
      let many: ℤ bag ^ (+2 ‥ (+3 ‥ list~∅)) to @(ℤ bag)

      """
    lawful =
      """
      let bag_order: [@: A order_total_decidable; a, b: A bag; ab: a ≤ b; ba: b ≤ a; a = b] ^ a ≤_= b ab ba
      let bag_agree: [@: A order_total_decidable; a, b: A bag; below: [c: A; (a count c) ≤ (b count c)]; (a ⊑ b) = yea] ^ a ≤_⊑ b below
      let bag_lattice: [@: A order_total_decidable; a, b, c: A bag; (a ⊓ (b ⊔ c)) = ((a ⊓ b) ⊔ (a ⊓ c))] ^ a ⊓_⊔ b c
      let bag_least: [@: A order_total_decidable; a: A bag; (⟂ ⊔ a) = a] ^ a ⟂_⊔
      let unempty_order: [@: A order; a, b: A unempty; ab: a ≤ b; ba: b ≤ a; a = b] ^ a ≤_= b ab ba
      let unempty_agree: [a, b: ℕ unempty; below: (a ⊑ b) = yea; a ≤ b] ^ a ⊑_≤ b below
      """
    laws =
      """
      let included: [@A: *; p, q: [A; truth]; each: [a: A; (a p).main; (a q).main]; p ≤ q] ^ each
      let included_same: [@A: *; p, q: [A; truth]; pq: p ≤ q; qp: q ≤ p; p = q] ^ p ≤_= q pq qp
      let least: [@: A lattice; a, b, c: A; ab: a ≤ b; (a ⊓ c) ≤ (b ⊔ c)] ^ (a ⊓_≤_fore c) ≤· (ab ≤· (b ≤_⊔_fore c))
      """
    agreeing =
      """
      let natural: [a, b: ℕ; below: a ≤ b; (a ⊑ b) = yea] ^ a ≤_⊑ b below
      let integer: [a, b: ℤ; below: (a ⊑ b) = yea; a ≤ b] ^ a ⊑_≤ b below
      let rational: [a, b: ℚ; below: a ≤ b; (a ⊑ b) = yea] ^ a ≤_⊑ b below
      let listed: [l₀, l₁: ℕ list; below: l₀ ≤ l₁; (l₀ ⊑ l₁) = yea] ^ l₀ ≤_⊑ l₁ below
      let set_of: [@: A order_total_decidable; a, b: A set~set; below: (a ⊑ b) = yea; a ≤ b] ^ a ⊑_≤ b below
      """

-- congruence is shown by the factor of the difference.
moduloCases :: Library -> [Test]
moduloCases library =
  [ axiomFreeIn library "the integers modulo a prime are a field with no axiom" "number/integer_modulo.tung" ["field_prime"],
    axiomFreeIn library "bézout's identity useth no axiom" "number/bezout.tung" ["bezout", "bezout_prime"],
    axiomFreeIn library "sunzi's remainder theorem useth no axiom" "algebra/sunzi.tung" ["exist", "unique"],
    axiomFreeIn library "fermat's little theorem useth no axiom" "number/fermat.tung" ["little", "little_coprime"],
    normalisesAll
      "bézout's factors and a remainder of sunzi's compute"
      (remainder "let coprime ^ 3 bezout 5 let found ^ +3 exist +5 coprime +2 +4")
      [ ("coprime.fore", "+2"),
        ("coprime.hind", "-1"),
        ("(found.main) % +15", "+0 ⸴ +14")
      ],
    axiomFreeIn library "polynomials are a commutative ring with no axiom" "number/ring_polynomial.tung" ["·_+_agree", "·_commute_agree", "·_·_agree"],
    axiomFreeIn library "the division of polynomials useth no axiom" "number/polynomial/division.tung" ["divide", "remainder_value", "factor", "factor_root"],
    normalisesAll
      "a polynomial is divided and taketh values"
      (divided "")
      [ ("((+6 row -5 +1) divide (-2 ‥ ∅)).quotient", "-3 ‥ (+1 ‥ (+0 ‥ ∅))"),
        ("((+6 row -5 +1) divide (-2 ‥ ∅)).remainder", "+0 ‥ ∅"),
        ("(+6 row -5 +1) value +4", "+2")
      ],
    accepts "a root is a factor in the ring of polynomials" $
      divided "let l ^ +6 row -5 +1 let whole: (l inside) = @(ℤ polynomial) (((l divide (-2 ‥ ∅)).quotient inside) · ((+2 linear) inside)) ^ l relate_= ((l divide (-2 ‥ ∅)).quotient · (+2 linear)) (l factor +2 =1)",
    rejectContaining "a value that is no root is no factor" "cannot unify +2 with +0" $
      divided "let bad ^ (+6 row -5 +1) factor +4 =1",
    accepts "two remainders of coprime moduli are one modulo their product" $
      remainder "let one: [s, t: ℤ; +3 congruent s t; +5 congruent s t; +15 congruent s t] ^ +3 unique +5 (3 bezout 5) s t",
    rejectContaining "moduli that are not coprime have no such theorem" "cannot unify" $
      remainder "let bad: [s, t: ℤ; +4 congruent s t; +6 congruent s t; +24 congruent s t] ^ +4 unique +6 (4 bezout 6) s t",
    accepts "the power of an integer by a prime is that integer modulo it" $
      remainder "let kept: [p: ℕ; primality: p prime; a: ℤ; (p nonnegative) congruent (p ↑ a) a] ^ p little primality a",
    rejectContaining "a power is not one modulo a prime without coprimality" "cannot unify" $
      remainder "let bad: [p: ℕ; primality: p prime; a: ℤ; (p nonnegative) congruent ((p ∸ 1) ↑ a) one] ^ p little_coprime primality a",
    accepts "five is the reciprocal of three modulo seven" $
      modulo "let inverse:((+3 quotient~inside) · (+5 quotient~inside)) = @(7 ℤ_modulo) one ^ (7 nonnegative) congruent_to_= +15 +1 (comatch { factor ^ +2, difference ^ =1 })",
    rejectContaining "four is not the reciprocal of three modulo seven" "cannot unify +11 with +14" $
      modulo "let bad:((+3 quotient~inside) · (+4 quotient~inside)) = @(7 ℤ_modulo) one ^ (7 nonnegative) congruent_to_= +12 +1 (comatch { factor ^ +2, difference ^ =1 })"
  ]
  where
    divided source =
      bringing library ["algebra/hath_multiply", "algebra/ring_commutative", "equal", "homotopy/quotient", "number/integer", "number/polynomial/division", "number/ring_polynomial"] $
        "let row: [a, b, c: ℤ; ℤ coefficients] ^ a ‥ (b ‥ (c ‥ ∅)) " ++ source
    remainder = bringing library ["algebra/sunzi", "algebra/combination", "algebra/hath_divide_remainder", "algebra/hath_one", "algebra/power", "algebra/ring_commutative", "algebra/ring_modulo", "equal", "logic/and", "number/bezout", "number/fermat", "number/integer", "number/natural", "number/natural_division"]
    modulo = bringing library ["algebra/hath_multiply", "algebra/hath_one", "algebra/ring_modulo", "homotopy/quotient", "equal", "number/integer", "number/integer_modulo"]

-- matrices and determinants compute on literals.
linearCases :: Library -> [Test]
linearCases library =
  [ axiomFreeIn library "the laws of determinants use no axiom" "algebra/linear/determinant.tung" ["determinant_one", "determinant_linear", "determinant_alternate", "determinant_·", "determinant_Σ"],
    axiomFreeIn library "the reciprocal of a matrix useth no axiom" "algebra/linear/reciprocal.tung" ["multiply_adjugate", "·_reciprocate", "reciprocate_·", "reciprocal_flip"],
    axiomFreeIn library "matrices and linear maps correspond with no axiom" "algebra/linear/matrix.tung" ["linear_to_matrix_linear", "linear_to_matrix_act"],
    axiomFreeIn library "the fundamental theorem of linear algebra useth no axiom" "algebra/linear/rank.tung" ["fundamental", "dimension_unique", "image_orthogonal", "orthogonal_in_image"],
    accepts "the rank and the kernels of a matrix with one row twice another compute" $
      ranks "let rank:(found.rank) = 1 ^ =1 let null:(found.null) = 2 ^ =1 let null_transpose:(found.null_transpose) = 1 ^ =1",
    rejectContaining "a wrong rank is rejected" "cannot unify 1 with 2" $
      ranks "let bad:(found.rank) = 2 ^ =1",
    normalisesAll
      "matrices multiply row by column, and determinants compute"
      (matrices "")
      [ ("(+1 square +2 +3 +4) determinant", "-2"),
        ("natural_below~zero (((+1 square +2 +3 +4) · (+0 square +1 +1 +0)).at) natural_below~zero", "+2"),
        ("(natural_below~zero natural_below~next) (((+1 square +2 +3 +4) · (+0 square +1 +1 +0)).at) natural_below~zero", "+4")
      ],
    normalisesAll
      "adjugates and reciprocals compute"
      (matrices "")
      [ ("natural_below~zero ((+1 square +2 +3 +4) adjugate).at (natural_below~zero natural_below~next)", "-2"),
        ("natural_below~zero ((+2 square +1 +1 +1) reciprocate +1).at natural_below~zero", "+1"),
        ("(natural_below~zero natural_below~next) ((+2 square +1 +1 +1) reciprocate +1).at natural_below~zero", "-1")
      ],
    accepts "a matrix whose determinant is a unit hath a reciprocal" $
      matrices "let whole: ((+2 square +1 +1 +1) · ((+2 square +1 +1 +1) reciprocate +1)) = one ^ (+2 square +1 +1 +1) ·_reciprocate +1 =1",
    rejectContaining "a matrix whose determinant is no unit hath no such reciprocal" "cannot unify" $
      matrices "let bad: ((+1 square +2 +3 +4) · ((+1 square +2 +3 +4) reciprocate +1)) = one ^ (+1 square +2 +3 +4) ·_reciprocate +1 =1",
    axiomFreeIn library "eigenvectors and the characteristic use no axiom" "algebra/linear/eigenvalue.tung" ["characteristic_zero", "eigenvector_exist"],
    accepts "a characteristic computeth, and a column is an eigenvector" $
      scaled "let three: (A characteristic (+3 to @ℚ)) = hath_zero~zero ^ =1 let nought: (A characteristic hath_zero~zero) = (+3 to @ℚ) ^ =1 let v: A eigenvector (+3 to @ℚ) ^ comatch { main ^ +1 row +1, main_nonzero ^ {none ^ (none =¨ {k: [2 natural_below; ℚ] ^ natural_below~zero k}) one_≠_zero}, law ^ { i ^ match i { natural_below~zero ^ =1, _ natural_below~next ^ =1 } } equal~extend }",
    rejectContaining "an eigenvector hath no other value" "cannot unify +3 with +2" $
      scaled "let bad: ((+1 row +1) act A) = {i ^ (+2 to @ℚ) · (i (+1 row +1))} ^ { i ^ match i { natural_below~zero ^ =1, _ natural_below~next ^ =1 } } equal~extend",
    rejectContaining "the determinant keepeth no sum" "cannot unify" $
      matrices "let bad: [A, B: ℤ matrix 2 2; ((A + B) determinant) = ((A determinant) + (B determinant))] ^ determinant_·",
    rejectContaining "a wrong determinant is rejected" "cannot unify -2 with +2" $
      matrices "let bad:((+1 square +2 +3 +4) determinant) = +2 ^ =1"
  ]
  where
    ranks source =
      bringing library ["algebra/hath_zero", "algebra/linear/matrix", "algebra/linear/rank", "class/hath_to", "finite/natural_below", "equal", "logic/or", "number/integer", "number/natural", "number/rational"] $
        "let row:[a, b, c:ℤ; 3 natural_below; ℚ] ^ { natural_below~zero ^ a to @ℚ, (natural_below~zero) natural_below~next ^ b to @ℚ, (_ natural_below~next) natural_below~next ^ c to @ℚ } let low:ℚ matrix 2 3 ^ comatch { at ^ { natural_below~zero ^ +1 row +2 +3, _ natural_below~next ^ +2 row +4 +6 } } let found ^ {a:ℚ ^ a ≍_decide hath_zero~zero} fundamental low "
          ++ source
    scaled source =
      bringing library ["algebra/field", "algebra/hath_multiply", "algebra/hath_zero", "algebra/linear/eigenvalue", "algebra/linear/matrix", "class/hath_to", "equal", "finite/natural_below", "number/integer", "number/natural", "number/rational"] $
        "let row:[a, b:ℤ; 2 natural_below; ℚ] ^ { natural_below~zero ^ a to @ℚ, _ natural_below~next ^ b to @ℚ } let A:ℚ matrix 2 2 ^ comatch { at ^ { natural_below~zero ^ +2 row +1, _ natural_below~next ^ +1 row +2 } } " ++ source
    matrices source =
      bringing library ["algebra/linear/determinant", "algebra/linear/reciprocal", "algebra/hath_add", "algebra/hath_multiply", "algebra/hath_one", "algebra/linear/matrix", "finite/natural_below", "equal", "number/integer", "number/natural"] $
        "let row:[a, b:ℤ; 2 natural_below; ℤ] ^ { natural_below~zero ^ a, _ natural_below~next ^ b } let square:[a, b, c, d:ℤ; ℤ matrix 2 2] ^ comatch { at ^ { natural_below~zero ^ a row b, _ natural_below~next ^ c row d } } "
          ++ source

-- a program that bringeth library modules.
bringing :: Library -> [FilePath] -> String -> Either String Source.SourceProgram
bringing library paths source =
  compileWith library "bringing_test.tung" $ unwords ["bring " ++ path ++ ".tung" | path <- paths] ++ " " ++ source

-- a class's module showeth again every member it inheriteth, so that one bring
-- of the strongest class serveth. a name that two ancestors give two meanings
-- is shown by neither.
inheritedMembersCase :: [(FilePath, String)] -> Test
inheritedMembersCase files = do
  modules <- traverse (\(path, _) -> (path,) . either (const []) id . Source.parseSource <$> readFile path) files
  let classes =
        Map.fromList
          [ (classDeclarationName, (mapMaybe Source.appliedName classDeclarationParents, [member | Source.ClassMember member _ <- classDeclarationMembers]))
          | (_, declarations) <- modules,
            Source.ClassDeclaration {..} <- map Source.unshown declarations
          ]
      inherited name =
        Map.unionsWith
          Set.union
          [ Map.unionWith Set.union (Map.fromList [(member, Set.singleton parent) | member <- members]) (inherited parent)
          | (parents, _) <- maybe [] pure (Map.lookup name classes),
            parent <- parents,
            (_, members) <- maybe [] pure (Map.lookup parent classes)
          ]
      hidden =
        [ path ++ " doth not show inherited " ++ unwords missing
        | (path, declarations) <- modules,
          Source.ShownDeclaration Source.ClassDeclaration {Source.classDeclarationName} <- declarations,
          let shown = concat [map unqualified names | Source.ReExportDeclaration names <- declarations],
          let missing = [member | (member, owners) <- Map.toList (inherited classDeclarationName), Set.size owners == 1, member `notElem` shown],
          not (null missing)
        ]
  pure (listToMaybe hidden)
  where
    unqualified = reverse . takeWhile (/= '~') . reverse

-- a module below a class directory declareth at most one class, named as its
-- file; one with none holdeth theory over a neighbouring class.
classLayoutCase :: [(FilePath, String)] -> Test
classLayoutCase files = firstModuleFault files \path name declarations ->
  case [classDeclarationName | Source.ClassDeclaration {Source.classDeclarationName} <- declarations] of
    [] -> Nothing
    _ | not (any (`isPrefixOf` name) ["algebra/", "class/", "oid/", "order/"]) -> Just (path ++ " defineth a class outside the class directories")
    [className] | asciiName className == takeBaseName path -> Nothing
    [className] -> Just (path ++ " defineth class '" ++ className ++ "'")
    classes -> Just (path ++ " owneth " ++ show (length classes) ++ " classes")
  where
    -- module paths keep the documented ascii spellings of symbolic terms.
    asciiName = concatMap \character -> fromMaybe [character] (lookup character spellings)
    spellings = [('+', "add"), ('-', "negate"), ('/', "reciprocate"), ('÷', "divide"), ('⌈', "ceiling"), ('⌊', "floor"), ('%', "divide_remainder"), ('·', "multiply"), ('⊑', "order_computed"), ('⊓', "meet"), ('⊔', "join"), ('⟂', "bottom"), ('⊤', "top"), ('≤', "order"), ('≍', "equal_computed"), ('=', "equal"), ('∋', "contain"), ('⟶', "functor"), ('‖', "norm")]
