-- library registry, dependency, ownership, export, and type-checking invariants.
-- the graph must be acyclic, dependencies may not import ground, and each source
-- owneth at most one algebraic data declaration.
module Test.Standard (group) where

import Data.List (intercalate, isPrefixOf, nub, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, listToMaybe)
import Data.Set qualified as Set
import System.FilePath (takeBaseName, takeDirectory)
import Test.Harness (Test, expectEq, filesWithExtension, typeErrWith, typeOkWith)
import Test.Harness qualified as Harness
import Test.QuickCheck qualified as QuickCheck
import Test.Support (Library, accepts, axiomFree, compileWith, eraseLevels, libraryModule, loadLibrary, normalisesAll, normalisesTo, rejectContaining, sameNormalIn)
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
      ++ moduleCases library
      ++ carrierCases library
      ++ groupCases library
      ++ classicalCases library
      ++ polynomialCases library
      ++ calculusCases library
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
        (\expression -> sameNormalIn program expression "reflect @ℤ @+1")
        [ "same leibnitz (reflect @ℤ @+1)",
          "(reflect @ℤ @+1) symmetry",
          "(reflect @ℤ @+1) transit (reflect @ℤ @+1)"
        ],
    accepts "library identity supporteth arbitrary types and dependent transport" $
      compile
        """
        let reflect_value:[@A:*; x:A; x = x] ^ reflect
        let reflect_type:[@A:*; A = A] ^ reflect
        let shift_type:[@A:*; @B:*; reflect:A = B; A; B] ^ {x ^ x}
        let shift_value:[@A:*; @a:A; @b:A; @P:[A;*]; p:a = b; value:a P; b P] ^ p rewrite value
        """,
    rejectContaining "transit requireth matching middle endpoints" "cannot unify" $
      compile "let bad ^ (reflect @ℤ @+1) transit (reflect @ℤ @+2)"
  ]
  where
    compile source = compileWith library "is_test.tung" ("bring is.tung " ++ source)

-- classical laws use the axiom `peirce` alone, and the refutation of the
-- unrestricted law useth none.
classicalCases :: Library -> [Test]
classicalCases library =
  [ expectEq "every classical theorem resteth on peirce's law alone" (replicate (length theorems) (Right ["peirce"])) (map axioms theorems),
    axiomFree "double negation of every type is refuted with no axiom" program ["¬_¬_type_¬"],
    rejectContaining "peirce's law needeth a proposition" "unify" $
      compileWith library "classical_test.tung" "bring finite/two.tung bring homotopy/path.tung bring is.tung bring logic/classical.tung let bad: [((𝟚 ¬) ¬); 𝟚] ^ {f ^ {a, _ ^ a constant} ¬_¬ f}"
  ]
  where
    program = libraryModule library "logic/classical.tung"
    axioms name = do
      checked <- program
      map Source.dependencyName . Source.auditDependencies <$> Source.auditProof checked name
    theorems = ["clavius", "¬_¬", "∨_¬", "contrapose", "implies_or", "not_implies_and", "not_and_or", "implies_either", "not_all", "drinker", "=_decide"]

-- canonical finite sets prove their laws in identity, with no added assumptions.
setCases :: Library -> [Test]
setCases library =
  [ axiomFree "finite set laws have no holes or axioms" (compile laws) ["join_commute", "meet_commute", "join_associate", "distribute", "least", "equal_sound"],
    normalisesAll
      "finite sets normalise order, repetition, and empty joins"
      (compile values)
      [ ("left", "right"),
        ("left to @(𝟚 list)", "nay ‥ (yea ‥ list~empty)"),
        ("left ⋎ right", "left"),
        ("left ⋏ right", "left"),
        ("set~empty ⋎ left", "left"),
        ("(left set~∖ (yea set~singleton)) to @(𝟚 list)", "nay ‥ list~empty")
      ],
    rejectContaining "finite sets need a lawful element order" "order_total" $
      compile "type token:* { only:token } let bad:token set ^ set~empty",
    rejectContaining "the raw finite set constructor stayeth private" "unknown name 'ordered'" $
      compile "let bad ^ list~empty ordered",
    rejectContaining "distinct finite sets cannot be proved identical" "cannot unify" $
      compile "let bad:(yea set~singleton) = (nay set~singleton) ^ reflect"
  ]
  where
    compile source = compileWith library "set_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring collection/set.tung
      bring collection/list.tung
      bring finite/two.tung
      bring class/hath_contain.tung
      bring class/hath_equal.tung
      bring class/hath_to.tung
      bring algebra/order/order_total.tung
      bring algebra/order/semilattice_lower.tung
      bring algebra/order/semilattice_upper.tung
      bring algebra/order/semilattice_upper_bounded.tung
      bring algebra/order/lattice_distributive.tung
      bring class/equal_to_is.tung
      bring is.tung
      """
    values =
      """
      let left ^ (yea ‥ (nay ‥ (yea ‥ list~empty))) to @(𝟚 set)
      let right ^ (set~empty set~put nay) set~put yea
      """
    laws =
      """
      let join_commute:[@A:*; @:A order_total; a:A set; b:A set; (a ⋎ b) = (b ⋎ a)] ^ a ⋎_commute b
      let meet_commute:[@A:*; @:A order_total; a:A set; b:A set; (a ⋏ b) = (b ⋏ a)] ^ a ⋏_commute b
      let join_associate:[@A:*; @:A order_total; a:A set; b:A set; c:A set; ((a ⋎ b) ⋎ c) = (a ⋎ (b ⋎ c))] ^ a ⋎_⋎ b c
      let distribute:[@A:*; @:A order_total; a:A set; b:A set; c:A set; (a ⋏ (b ⋎ c)) = ((a ⋏ b) ⋎ (a ⋏ c))] ^ a ⋏_⋎ b c
      let least:[@A:*; @:A order_total; a:A set; (set~empty ⋎ a) = a] ^ a ⟂_⋎
      let equal_sound:[@A:*; @:A order_total; a:A set; b:A set; (a ≍ b) = yea; a = b] ^ a ≍_= b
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
        ("((-7) ratio 2) floor", "-3"),
        ("(+6 ratio 2) to @(ℤ option)", "+2 some"),
        ("((-5) ratio 3) to @string", "'-5/4'")
      ],
    rejectContaining "the raw rational constructor stayeth private" "unknown name 'reduced'" $
      compile "let bad ^ +1 reduced 0 only",
    rejectContaining "distinct reduced rationals cannot be proved identical" "cannot unify" $
      compile "let bad: (+1 ratio 1) = (+1 ratio 2) ^ reflect",
    rejectContaining "zero hath no reciprocal" "cannot unify" $
      compile "let bad: ((zero /) · zero) = (one @ℚ) ^ zero /_· reflect"
  ]
  where
    compile source = compileWith library "rational_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring algebra/total/ring_division.tung
      bring algebra/total/field.tung
      bring algebra/total/hath_add.tung
      bring algebra/total/hath_divide.tung
      bring algebra/total/hath_multiply.tung
      bring algebra/total/hath_one.tung
      bring algebra/total/hath_reciprocate.tung
      bring algebra/total/hath_zero.tung
      bring algebra/total/monoid_add.tung
      bring algebra/total/semigroup_add.tung
      bring algebra/total/semiring.tung
      bring class/equal_to_is.tung
      bring class/hath_equal.tung
      bring class/hath_to.tung
      bring algebra/order/hath_at_most.tung
      bring algebra/order/order_partial.tung
      bring is.tung
      bring number/integer.tung
      bring number/natural.tung
      bring type/option.tung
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
      let order_sound: [a: ℚ; b: ℚ; (a ≤ b) = yea; (b ≤ a) = yea; a = b] ^ a ≤_= b
      let equal_sound: [a: ℚ; b: ℚ; (a ≍ b) = yea; a = b] ^ a ≍_= b
      let margin: [a: ℚ; b: ℚ; [k: ℕ; (a ≤ (b + (k unit))) = yea]; (a ≤ b) = yea] ^ a ≤_by_margin b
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
        ("((+2 to @ℝ) reciprocate (comatch { step ^ 1, gap ^ reflect } inject₁)) approximate 0", "+1 ratio 1"),
        ("(((3 to @ℝ) +i (4 to @ℝ)) ‖) approximate 0", "25 to @ℚ")
      ],
    rejectContaining "the raw real constructor stayeth private" "unknown name 'real_sequence~make'" $
      compile "bring number/real_sequence.tung let bad ^ {_: ℕ ^ zero} real_sequence~make",
    rejectContaining "reals claim no decidable partial order" "order_partial" $
      compile "let need_order: [@A: *; @: A order_partial; A; A] ^ {a ^ a} let bad ^ need_order @ℝ (zero @ℝ)",
    rejectContaining "reals claim no unguarded total reciprocal" "hath_/" $
      compile "let bad ^ (zero @ℝ) /",
    rejectContaining "a real reciprocal requireth apartness from zero" "cannot unify" $
      compile "let bad: (zero @ℝ) below zero ^ comatch { step ^ 0, gap ^ reflect }",
    rejectContaining "a non-regular sequence cannot build a real" "cannot unify" $
      compile "let bad: ℝ ^ {n: ℕ ^ n to @ℚ} from_sequence {_, _ ^ reflect}",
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
    spaces = "bring algebra/total/banach.tung\nbring algebra/total/hath_inner.tung\nbring algebra/total/module.tung\nbring class/hath_distance.tung\nbring algebra/total/normed.tung\n"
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
      bring algebra/total/ring.tung
      bring algebra/total/semiring.tung
      bring homotopy/quotient.tung
      bring number/real_quotient.tung
      let add_commute: [a: ℝ quotient ≈; b: ℝ quotient ≈; (a + b) = (b + a)] ^ a semiring~+_commute b
      let negate_multiply: [a: ℝ quotient ≈; b: ℝ quotient ≈; ((a -) · b) = ((a · b) -)] ^ a -_· b
      let inside_add: [a: ℝ; b: ℝ; ((a inside) + (b inside)) = ((a + b) inside)] ^ reflect
      """
    imports =
      """
      bring algebra/total/hath_add.tung
      bring algebra/total/hath_multiply.tung
      bring algebra/total/hath_one.tung
      bring algebra/total/hath_negate.tung
      bring algebra/total/hath_reciprocate.tung
      bring algebra/total/hath_zero.tung
      bring algebra/total/hath_norm.tung
      bring class/hath_to.tung
      bring algebra/order/lattice_distributive.tung
      bring algebra/order/order_partial.tung
      bring algebra/order/semilattice_lower.tung
      bring algebra/order/semilattice_upper.tung
      bring is.tung
      bring number/complex.tung
      bring number/integer.tung
      bring logic/or.tung
      bring number/rational.tung
      bring number/real.tung
      bring finite/two.tung
      """
    laws =
      """
      let order_transit: [a: ℝ; b: ℝ; c: ℝ; a at_most b; b at_most c; a at_most c] ^ a at_most_transit b c
      let add_associate: [a: ℝ; b: ℝ; c: ℝ; ((a + b) + c) ≈ (a + (b + c))] ^ a +_+_≈ b c
      let distribute: [a: ℝ; b: ℝ; c: ℝ; (a · (b + c)) ≈ ((a · b) + (a · c))] ^ a ·_+_≈ b c
      let cotransitive: [a: ℝ; b: ℝ; c: ℝ; a below c; (a below b) ∨ (b below c)] ^ a below_split b c
      let tight: [a: ℝ; b: ℝ; (a apart b) ¬; a ≈ b] ^ a apart_tight b
      let reciprocal: [a: ℝ; p: a apart zero; (a · (a reciprocate p)) ≈ one] ^ a ·_reciprocate_≈ p
      let archimedean_bound: [a: ℝ; (a ‖) at_most ((a cap) to @ℝ)] ^ a archimedean
      let completeness: [s: [ℕ; ℝ]; ok: s cauchy; n: ℕ; (((n s) -+ (s limit ok)) ‖) at_most ((n rational~unit) to @ℝ)] ^ s limit_converge ok n
      """
    latticeLaws =
      """
      let join_commute: [a: ℝ; b: ℝ; (a ⋎ b) = (b ⋎ a)] ^ a ⋎_commute b
      let distribute_lattice: [a: ℝ; b: ℝ; c: ℝ; (a ⋏ (b ⋎ c)) = ((a ⋏ b) ⋎ (a ⋏ c))] ^ a ⋏_⋎ b c
      let multiply_commute: [a: ℝ; b: ℝ; (a · b) = (b · a)] ^ a ·_commute b
      """

-- each ℕ host operation computeth natively on literals and unfoldeth its
-- structural model otherwise; the two must agree, and proofs may use the model.
numberCases :: Library -> [Test]
numberCases library =
  [ agreement "ℕ" (libraryModule library "number/natural.tung") ["equal", "at_most", "add", "subtract", "multiply", "divide_leftover"] (0, 12) (show :: Int -> String),
    agreement "ℤ" (libraryModule library "number/integer.tung") ["equal", "at_most", "add", "subtract", "multiply", "divide_leftover"] (-12, 12) signed,
    agreement "unicode" (libraryModule library "type/unicode.tung") ["equal", "at_most"] (0, 3) (\index -> ['`', characters !! index]),
    agreement "string" (libraryModule library "type/string/building.tung") ["equal_string", "at_most_string", "join_string"] (0, 40) (\index -> "'" ++ spelled index ++ "'"),
    accepts "a modelled operation is proved by computation and by induction" $
      compileWith library "natural_proof.tung" proofs,
    normalisesAll
      "sums, powers, choices, and least divisors compute on literals"
      (counted "")
      [("5 Σ {i ^ i}", "10"), ("2 power 10", "1024"), ("5 !", "120"), ("5 choose 2", "10"), ("91 least_divisor", "7"), ("3 prime_above", "7")],
    accepts "the counting, prime, and diagonal theorems apply at concrete values" $
      counted theorems,
    normalisesAll
      "prime factors compute in increasing order"
      (factored "")
      [("360 factors", "2 ‥ (2 ‥ (2 ‥ (3 ‥ (3 ‥ (5 ‥ list~empty)))))"), ("97 factors", "97 ‥ list~empty"), ("1 factors", "list~empty @ℕ"), ("0 factors", "list~empty @ℕ")],
    axiomFree "the fundamental theorem of arithmetic useth no axiom" (factored factorings) ["whole", "ordered", "other"],
    rejectContaining "zero is no product of primes" "cannot unify" $
      factored "let bad ^ 0 fundamental_theorem reflect",
    rejectContaining "factors with another product are not the same primes" "cannot unify" $
      factored "let bad: [l₀, l₁: ℕ list; l₀ primes; l₁ primes; (l₀ to @(ℕ bag)) = (l₁ to @(ℕ bag))] ^ {l₀, l₁, p, q ^ l₀ unique l₁ p q reflect}",
    rejectContaining "a wrong sum is rejected" "cannot unify" $
      counted "let bad: (4 Σ {i ^ i}) = 7 ^ reflect",
    rejectContaining "no number reacheth the diagonal subset" "cannot unify" $
      counted "let bad: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) = (f diagonal ∁)] ^ reflect"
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
      bring algebra/total/hath_add.tung
      bring is.tung
      let right_zero: [n: ℕ; (n + 0) = n] ^ reflect
      let left_zero: [n: ℕ; (0 + n) = n] ^
        match n {
          0 ^ reflect,
          k next ^ {x: ℕ ^ x next} leibnitz (k left_zero)
        }
      """
    counted source = compileWith library "counting_test.tung" (counting ++ source)
    factored source = compileWith library "arithmetic_test.tung" (counting ++ "bring class/hath_to.tung bring collection/bag.tung bring collection/list.tung bring logic/and.tung bring number/arithmetic.tung " ++ source)
    factorings =
      """
      let whole: [n: ℕ; positive: 0 below n; ((n factors) product) = n] ^ n factors_product positive
      let ordered: [b: ℕ bag; ((b bag~put 2) bag~put 3) = ((b bag~put 3) bag~put 2)] ^ b put_put 2 3
      let other: [n: ℕ; positive: 0 below n; l: ℕ list; l_primes: l primes; equal: (l product) = n; (l to @(ℕ bag)) = ((n factors) to @(ℕ bag))] ^
        l (((n fundamental_theorem positive) project₁) project₁) l_primes equal
      """
    counting =
      """
      bring algebra/total/hath_add.tung
      bring algebra/total/hath_multiply.tung
      bring algebra/order/complement.tung
      bring logic/diagonal.tung
      bring is.tung
      bring number/natural.tung
      bring finite/natural_below.tung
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
      let cube: ((1 + 2) power 3) = (4 Σ {k ^ (3 choose k) · ((1 power k) · (2 power (3 ∸ k)))}) ^ 1 binomial 2 3
      let beyond: [n: ℕ; n below (n prime_above)] ^ n prime_above_above
      let split: [n: ℕ; a: ℕ; b: ℕ; held: (n prime_above) ∣ (a · b); ((n prime_above) ∣ a) ∨ ((n prime_above) ∣ b)] ^ (n prime_above) euclid a b (n prime_above_prime) held
      let crowded: [f: [2 natural_below; 1 natural_below]; inject: [i: 2 natural_below; j: 2 natural_below; (i f) = (j f); i = j]; 𝟘] ^ 1 pigeonhole f inject
      let missed: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) ≠ (f diagonal ∁)] ^ f cantor a
      """

-- the yoneda and coyoneda round trips compute for `option`, a functor on
-- the fallback category of functions; yoneda's transformation direction
-- needeth naturality, coyoneda's other direction needeth quotients, and
-- false round trips are rejected.
yonedaCases :: Library -> [Test]
yonedaCases library =
  [ normalisesTo "lifting a value and taking it back computeth to the value" (yoneda "") "((+3 some) (lift @_ @(option to_⇒))) unlift" "+3 some",
    accepts "a proved round trip computeth to reflect" $
      yoneda "let back: (((+3 some) (lift @_ @(option to_⇒))) unlift) = (+3 some) ^ (+3 some) (unlift_lift @_ @(option to_⇒))",
    rejectContaining "a transformation without naturality is not the lift of its value" "cannot unify" $
      yoneda "let bad: [n: option yoneda ℤ; ((n unlift) (lift @_ @(option to_⇒))) = @(option yoneda ℤ) n] ^ reflect",
    accepts "a value's lift is a natural transformation from hom_⇒" $
      yoneda "bring algebra/partial/category/natural.tung let natural_lift: [v: ℤ option; (ℤ hom_⇒) ⇛ (option to_⇒)] ^ v lift_⇛",
    accepts "a natural transformation's components are the lift of its value" $
      yoneda "bring algebra/partial/category/natural.tung let back: [n: (ℤ hom_⇒) ⇛ (option to_⇒); ((category~identity (ℤ n.component)) (lift @_ @(option to_⇒))) = @(option yoneda ℤ) {@b ^ b n.component}] ^ n lift_unlift",
    rejectContaining "lifting doth not give the value under another function" "cannot unify" $
      yoneda "let bad: [v: ℤ option; ({x ^ x + +1} (v (lift @_ @(option to_⇒)))) = v] ^ v (unlift_lift @_ @(option to_⇒))",
    accepts "coyoneda mappeth a type that hath no functor" $
      coyoneda "type twice: [A: *; *] { twice_of: [A; A; A twice] } let changed: twice coyoneda string ^ ((+1 twice_of +2) yoneda_co~lift) map (to @string)",
    normalisesTo "coyoneda unlifteth after composed changes" (coyoneda "let changed ^ (((+1 some) yoneda_co~lift) map {x ^ x + +1}) map {x ^ x + +1}") "changed (yoneda_co~unlift @_ @(option functor~to_⇒))" "+3 some",
    normalisesTo "a coyoneda round trip computeth to the value" (coyoneda "") "((+3 some) yoneda_co~lift) (yoneda_co~unlift @_ @(option functor~to_⇒))" "+3 some",
    rejectContaining "a coyoneda is not the lift of its unlift without quotients" "cannot unify" $
      coyoneda "let bad: [c: option coyoneda ℤ; ((c (yoneda_co~unlift @_ @(option functor~to_⇒))) yoneda_co~lift) = c] ^ reflect"
  ]
  where
    -- both modules show `lift` and `unlift`, so a case bringeth one of them,
    -- and `yoneda_co.tung`'s `to_⇒` meeteth functor's.
    yoneda = compile "yoneda"
    coyoneda = compile "yoneda_co"
    compile name source = compileWith library "yoneda_test.tung" ("bring type/option.tung bring often.tung bring class/functor.tung bring algebra/partial/category.tung bring algebra/partial/category/" ++ name ++ ".tung " ++ source)

-- a truncation computeth on `inside`, joineth any two values, and giveth up
-- a value only for a type whose values are all joined.
truncateCases :: Library -> [Test]
truncateCases library =
  [ normalisesAll "a truncation mappeth and bindeth on inside" (compile "") [("(+1 inside) map {a ^ a + +1}", "+2 inside"), ("(+1 inside) bind {a ^ (a + +1) inside}", "+2 inside")],
    accepts "any two truncated values are equal" $
      compile "let same: (+1 inside) = (+2 inside) ^ squash_=",
    accepts "a truncation is matched into a truncation by rows" $
      compile "let twice: [ℤ truncate; ℤ truncate] ^ {a inside ^ (a + a) inside, i (a squash b) ^ i ((a twice) squash (b twice))}",
    rejectContaining "a truncation's row keepeth no witness" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ^ {a inside ^ a, i (a squash b) ^ 0}",
    rejectContaining "a truncation is not left without joining" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ^ {t ^ {a, _ ^ {_ ^ a}} out {a ^ a} t}"
  ]
  where
    compile source = compileWith library "truncate_test.tung" ("bring often.tung bring homotopy/truncate.tung " ++ source)

-- a raise holdeth a value in any higher universe and giveth it back. its
-- written levels travel to importers, whose display nameth them.
raiseCases :: Library -> [Test]
raiseCases library =
  [ normalisesTo "a raised value unwrappeth to itself" (compile "") "(+1 make) unmake" "+1",
    accepts "a raise putteth a type beside types of a higher universe" $
      compile "let types: (* @1) list ^ >{‥, *, ℤ raise, list~empty}",
    rejectContaining "a type is not in a higher universe unraised" "inconsistent universe constraints" $
      compile "let types: (* @1) list ^ >{‥, *, ℤ, list~empty}",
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
  [ normalisesAll "a quotient mappeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ^ 3 inside let moved: ℕ quotient {_, _ ^ 𝟙} ^ {a ^ a + 1} quotient~map {_, _, _ ^ only} three let four: ℕ quotient {_, _ ^ 𝟙} ^ 4 inside") [("moved", "four")],
    accepts "related values are equal in a quotient" $
      compile "let same: (3 inside) = @(ℕ quotient {_, _ ^ 𝟙}) (4 inside) ^ 3 relate_= 4 only",
    rejectContaining "a quotient's rows cover its relation and its squares" "missing" $
      compile "let first: [ℕ quotient {_, _ ^ 𝟙}; ℕ] ^ {a inside ^ a}",
    rejectContaining "a quotient is left only by a function that respecteth its relation" "cannot unify" $
      compile "let first: [s: ℕ set; ℕ quotient {_, _ ^ 𝟙}; ℕ] ^ {s, t ^ s out {a ^ a} {a, _, _ ^ {_ ^ a}} t}",
    normalisesAll "a binary map of quotients computeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ^ 3 inside let four: ℕ quotient {_, _ ^ 𝟙} ^ 4 inside let seven: ℕ quotient {_, _ ^ 𝟙} ^ {a: ℕ, b: ℕ ^ a + b} map₂ {_, _, _, _ ^ only} {_, _, _, _ ^ only} three four let sum: ℕ quotient {_, _ ^ 𝟙} ^ 7 inside") [("seven", "sum")],
    accepts "quotient induction joineth every value from the values brought inside" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ^ squash induction_path {u ^ u} {_ ^ 0 inside} {a ^ a relate 0 only} s",
    rejectContaining "quotient induction needeth a path at every value brought inside" "cannot unify" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ^ squash induction_path {u ^ u} {_ ^ 0 inside} {a ^ constant} s",
    accepts "a map out of a quotient whose equal outcomes force the relation is injective" $
      compile "let inject: [n_set: ℕ set; s: ℕ quotient =; t: ℕ quotient =; (s (n_set out {a ^ a} {_, _, r ^ r =_to_≡})) = (t (n_set out {a ^ a} {_, _, r ^ r =_to_≡})); s = t] ^ n_set out_injective {a ^ a} {_, _, r ^ r =_to_≡} {_, _, e ^ e} s t"
  ]
  where
    compile source = compileWith library "quotient_test.tung" ("bring often.tung bring is.tung bring finite/one.tung bring homotopy/path.tung bring homotopy/quotient.tung " ++ source)

-- the group theorems hold for signs under multiplication; a monoid whose
-- values lack inverses cannot be a group. homomorphisms join additive groups,
-- so theirs use `𝟚` under exclusive or.
groupCases :: Library -> [Test]
groupCases library =
  [ normalisesAll "the inverse of a product computeth for a small group and its reversed wrapper" (compile "") [("(minus · minus) /", "plus"), ("minus /· plus", "minus"), ("(minus reverse~make) /", "minus reverse~make")],
    accepts "group theorems apply to a concrete group and its reversed wrapper" $
      compile "let twice: ((minus /) /) = minus ^ minus /_/ let turned: ((plus · minus) /) = ((minus /) · (plus /)) ^ plus /_over_· minus let reversed_cancel: ((minus reverse~make) /· (minus reverse~make)) = one ^ (minus reverse~make) /·_cancel",
    accepts "the homomorphism theorems apply to a concrete homomorphism" $
      homomorphism "let trivial: 𝟚 homomorphism 𝟚 ^ comatch { _ map ^ nay, _ +_map _ ^ reflect } let sent: ((zero @𝟚) trivial.map) = zero ^ trivial zero_map let same: (nay trivial.map) = (yea trivial.map) ^ trivial kernel_fibre nay yea (trivial fibre_kernel nay yea reflect) let reached: trivial.map image (nay + (nay -)) ^ trivial image_+ nay (nay -) (trivial image_zero) (trivial image_- nay (trivial image_zero))",
    rejectContaining "an image keepeth no witness" "cannot unify" $
      homomorphism "bring homotopy/truncate.tung let witness: [{_: 𝟚 ^ nay} image nay; 𝟚] ^ {_ inside ^ nay, i (a squash b) ^ yea}",
    rejectContaining "a map that turneth bits is no homomorphism" "cannot unify" $
      homomorphism "let turn: [𝟚; 𝟚] ^ {yea ^ nay, nay ^ yea} let bad: 𝟚 homomorphism 𝟚 ^ comatch { map ^ turn, _ +_map _ ^ reflect }",
    rejectContaining "a value without an inverse maketh no group" "cannot unify" $
      compileWith library "group_test.tung" "bring often.tung bring is.tung bring algebra/total/group_multiply.tung bring algebra/total/hath_reciprocate.tung bizen: 𝟚 hath_/ { a / ^ a } bizen: 𝟚 group_· { ·_/ ^ {yea ^ reflect, nay ^ reflect}, /_· ^ {yea ^ reflect, nay ^ reflect} }"
  ]
  where
    compile source = compileWith library "group_test.tung" (sign ++ source)
    homomorphism source = compileWith library "group_homomorphism_test.tung" ("bring algebra/total/hath_add.tung bring algebra/total/hath_negate.tung bring algebra/total/hath_zero.tung bring algebra/total/group_homomorphism.tung bring is.tung bring homotopy/fibre.tung bring finite/two.tung " ++ source)
    sign =
      """
      bring algebra/total/group_multiply.tung
      bring algebra/total/hath_reciprocate.tung
      bring algebra/total/hath_multiply.tung
      bring algebra/total/hath_one.tung
      bring algebra/total/monoid_multiply.tung
      bring algebra/total/semigroup_multiply.tung
      bring is.tung
      bring type/reverse.tung
      type sign: * { plus: sign, minus: sign }
      bizen: sign hath_· { · ^ {plus, b ^ b, minus, plus ^ minus, minus, minus ^ plus} }
      bizen: sign hath_one { one ^ plus }
      bizen: sign semigroup_· { ·_· ^ {plus, _, _; minus, plus, _; minus, minus, plus; minus, minus, minus ^ reflect} }
      bizen: sign monoid_· { one_· ^ {plus; minus ^ reflect}, ·_one ^ {plus; minus ^ reflect} }
      bizen: sign hath_/ { a / ^ a }
      bizen: sign group_· { ·_/ ^ {plus; minus ^ reflect}, /_· ^ {plus; minus ^ reflect} }

      """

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
    compile source = compileWith library "module_test.tung" ("bring often.tung bring algebra/total/module.tung " ++ source)

-- `first` and `last` keep the leftmost and rightmost `some`, and `reverse`
-- swappeth a product's sides; `first` is no commutative product.
carrierCases :: Library -> [Test]
carrierCases library =
  [ normalisesAll
      "first, last, and reversed carriers combine"
      (compile "")
      [ ("((none first~make) · ((+1 some) first~make)) · ((+2 some) first~make)", "(+1 some) first~make"),
        ("((+1 some) last_of) · (((+2 some) last_of) · (none last_of))", "(+2 some) last_of"),
        ("((+1 ‥ empty) reverse~make) · ((+2 ‥ empty) reverse~make)", "(+2 ‥ (+1 ‥ empty)) reverse~make"),
        ("((+1 ‥ empty) reverse~make) · one", "(+1 ‥ empty) reverse~make"),
        ("(((+3 multiplicative~make) · (+4 multiplicative~make)) /) unmake", "-7")
      ],
    -- a bag keepeth canonical entries, so how it was built is unseen.
    normalisesAll
      "a bag is the same however its values were added"
      (bagCompile "")
      [ ("((+2 ‥ (+1 ‥ (+2 ‥ list~empty))) to @(ℤ bag)) to @string", "'{1, 2, 2}'"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~empty))) to @(ℤ bag)) ≍ ((+1 ‥ (+2 ‥ (+2 ‥ list~empty))) to @(ℤ bag))", "yea"),
        ("((+1 ‥ (+1 ‥ list~empty)) to @(ℤ bag)) ≍ ((+1 ‥ list~empty) to @(ℤ bag))", "nay"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~empty))) to @(ℤ bag)) bag~count +2", "2"),
        ("((+2 ‥ (+1 ‥ (+2 ‥ list~empty))) to @(ℤ bag)) cardinality", "3")
      ],
    rejectContaining "the bag's raw constructor stayeth private" "unknown name 'counted'" $
      bagCompile "let bad: ℤ bag ^ list~empty counted only",
    rejectContaining "the first carrier doth not swap" "cannot unify" $
      compile "let bad: (((+1 some) first~make) · ((+2 some) first~make)) = (((+2 some) first~make) · ((+1 some) first~make)) ^ reflect",
    rejectContaining "a reversed monoid without inverses is no group" "no bizen" $
      compile "let bad: (ℤ list) reverse~reverse ^ ((+1 ‥ empty) reverse~make) /",
    rejectContaining "a multiplicative monoid without negation is no group" "no bizen" $
      compile "let bad: ℕ multiplicative ^ (3 multiplicative~make) /"
  ]
  where
    compile source = compileWith library "carrier_test.tung" ("bring often.tung bring algebra/total/group_add.tung bring algebra/total/group_multiply.tung bring type/first.tung bring type/last.tung bring collection/list.tung bring type/multiplicative.tung bring type/option.tung bring type/reverse.tung " ++ source)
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
          whole_open ^ only,
          empty_open ^ only,
          _ meet_open _ _ _ ^ only,
          _ join_open _ ^ only
        }
        """,
    accepts "lying under goeth through meets" $
      compile
        """
        let left_twice: [@A: *; u: [A; *]; v: [A; *]; w: [A; *]; ((u meet v) meet w) subset u]
          ^ ((u meet v) meet w) subset_transit (u meet v) u ((u meet v) meet_subset_former w) (u meet_subset_former v)
        """,
    rejectContaining "a part lieth not under its meet" "cannot unify" $
      compile "let bad: [@A: *; u: [A; *]; v: [A; *]; u subset (u meet v)] ^ {_, held ^ held}"
  ]
  where
    compile source = compileWith library "topology_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring class/topology.tung
      bring combinator.tung
      bring finite/zero.tung
      bring finite/one.tung
      """
    discrete =
      """
      type discrete: [A: *; *] { lay: [A; A discrete] }
      bizen: [@A: *; (A discrete) topology] {
        _ open ^ 𝟙,
        whole_open ^ only,
        empty_open ^ only,
        _ meet_open _ _ _ ^ only,
        _ join_open _ ^ only
      }
      let discrete_continuous: [@A: *; @B: *; @: B topology; f: [A discrete; B]; f continuous] ^ {_, _ ^ only}
      let both: [@A: *; @B: *; @C: *; @: C topology; f: [A discrete; B discrete]; g: [B discrete; C]; (f ▷ g) continuous]
        ^ f ▷_continuous g (f discrete_continuous) (g discrete_continuous)
      """

-- class laws must rule out lax bizens: euclidean division yieldeth an outcome
-- for every divisor but zero, and a partial order is antisymmetry in `=`, so
-- a preorder with an equality that holdeth everywhere is not one.
lawCases :: Library -> [Test]
lawCases library =
  [ -- as in lean, dividing by zero giveth the quotient zero and the dividend
    -- as leftover, and only the leftover's bounds need a nonzero divisor.
    accepts "dividing by zero giveth zero and the dividend" $
      euclideanTest
        """
        let by_zero: (+7 % +0) = (+0 ⸴ +7) ^ +7 %_zero
        let rebuilt ^ -7 %_·_+ +0
        let kept ^ -7 %_nonnegative -2 {k ^ match k {}}
        """,
    rejectContaining "dividing by zero keepeth the dividend" "cannot unify" $
      euclideanTest "let bad: (+7 % +0) = (+0 ⸴ +0) ^ +7 %_zero",
    rejectContaining "the leftover's bounds need a nonzero divisor" "not exhaustive" $
      euclideanTest "let bad ^ -7 %_nonnegative +0 {k ^ match k {}}",
    -- `≤`'s inputs are unified while its dictionary waiteth on the carrier,
    -- which only its type input fixeth; instance search then filleth it.
    accepts "a law over a member is unified while the member's dictionary waiteth" $
      compileWith
        library
        "order_member_test.tung"
        """
        bring algebra/total/hath_one.tung
        bring class/equal_to_is.tung
        bring algebra/order/hath_at_most.tung
        bring algebra/order/order_partial.tung
        bring number/integer.tung
        bring finite/two.tung
        bring is.tung
        let own: ((one @ℤ) ≤ one) = yea ^ one ≤_reflect
        """,
    rejectContaining "an empty vector hath no head" "cannot unify" $
      compileWith library "vector_test.tung" "bring collection/vector.tung m let bad: ℤ ^ m~empty m~head",
    rejectContaining "a lax identity maketh no partial order" "cannot unify" $
      compileWith
        library
        "partial_order_test.tung"
        """
        bring class/hath_equal.tung
        bring algebra/order/hath_at_most.tung
        bring algebra/order/order_partial.tung
        bring finite/two.tung
        bring is.tung
        type rank: * { lesser: rank, greater: rank }
        bizen: rank hath_≍ { _ ≍ _ ^ yea }
        bizen: rank order_partial {
          _ ≤ _ ^ yea,
          _ ≤_reflect ^ reflect,
          _ ≤_antisymmetry _ ^ reflect,
          _ ≤_transit _ _ ^ reflect,
          _ ≤_= _ _ _ ^ reflect
        }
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
      compileWith library "ideal_test.tung" (integerIdeal "let zeros: {a: ℤ ^ a = +0} ideal ^ ideal_zero"),
    rejectContaining "a part without zero is no ideal" "cannot unify" $
      compileWith library "ideal_test.tung" (integerIdeal "let ones: {a: ℤ ^ a = +1} ideal ^ comatch { zero_in ^ reflect, +_in ^ sorry, -_in ^ sorry, ·_in ^ sorry, in_· ^ sorry }"),
    -- the identity keepeth sums and products, so its kernel is an ideal; a
    -- shift keepeth no sum.
    accepts "the kernel of a ring homomorphism is an ideal" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "{a ^ a}" ++ "let ideal_kernel: (f kernel) ideal ^ f kernel_ideal "),
    rejectContaining "a shift is no ring homomorphism" "cannot unify" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "_ + +1")
  ]
  where
    euclideanTest source =
      compileWith
        library
        "euclidean_test.tung"
        ( """
          bring algebra/total/euclidean.tung
          bring algebra/total/hath_divide_leftover.tung
          bring logic/and.tung
          bring number/integer.tung
          bring is.tung

          """
            ++ source
        )
    integerHomomorphism function =
      "bring often.tung bring algebra/total/ideal.tung bring algebra/total/ring_homomorphism.tung bring is.tung "
        ++ ("let map: [ℤ; ℤ] ^ " ++ function ++ "\n")
        ++ "let f: ℤ homomorphism ℤ ^ comatch { map ^ map, _ +_map _ ^ reflect, _ ·_map _ ^ reflect } "
    integerIdeal declaration = "bring often.tung bring algebra/total/ideal.tung bring is.tung " ++ declaration
    twoField reciprocal = "bizen: 𝟚 hath_/ { " ++ reciprocal ++ " }\n" ++ twoFieldLaws
    twoFieldLaws =
      """
      bring algebra/total/ring_division.tung
      bring algebra/total/field.tung
      bring algebra/total/hath_reciprocate.tung
      bring finite/two.tung
      bring is.tung
      bizen: 𝟚 ring_division {
        equal one_not_zero ^ match equal {},
        zero_/ ^ reflect,
        a ·_/ nonzero ^ match a {
          yea ^ reflect,
          nay ^ match reflect nonzero {}
        },
        a /_· nonzero ^ match a {
          yea ^ reflect,
          nay ^ match reflect nonzero {}
        }
      }
      bizen: 𝟚 field {
        a ·_commute b ^ match a, b {
          yea, yea ^ reflect,
          yea, nay ^ reflect,
          nay, yea ^ reflect,
          nay, nay ^ reflect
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
        let box_⇒: * ⇒ *
          ^ comatch {
            object ^ box,
            f map ^ {a wrap ^ (a f) wrap},
            identity_map @A ^ {c: A box ^ match c { a wrap ^ reflect }} extend,
            f ▽_map @A @B @C g ^ {c: A box ^ match c { a wrap ^ reflect }} extend
          }
        let same: box_⇒ ⇛ box_⇒ ^ box_⇒ natural~identity
        let twice: box_⇒ ⇛ box_⇒ ^ same ▽ same
        """,
    rejectContaining "a map that swappeth sides keepeth no identity" "cannot unify" $
      functorTest
        """
        type pair: [A: *; *] { both: [A; A; A pair] }
        let pair_⇒: * ⇒ *
          ^ comatch {
            object ^ pair,
            f map ^ {a both b ^ (b f) both (a f)},
            identity_map @A ^ {c: A pair ^ match c { a both b ^ reflect }} extend,
            f ▽_map @A @B @C g ^ {c: A pair ^ match c { a both b ^ reflect }} extend
          }
        """,
    accepts "a functor on types is a functor of the category of functions" $
      functorTest
        """
        bring class/functor.tung
        bring type/option.tung
        let same: (option to_⇒) ⇛ (option to_⇒) ^ (option to_⇒) natural~identity
        """,
    -- an isomorphism is undone on both sides; a pair's swap is one, and a
    -- map undone on one side only is none.
    accepts "isomorphisms turn around and compose" $
      categoryTest
        [category "isomorphism"]
        """
        let swapped: [@A, @B: *; (A ∧ B) ≅ (B ∧ A)]
          ^ comatch { (a ⸴ b) forth ^ b ⸴ a, back ^ swap, forth_back ^ reflect, back_forth ^ reflect }
        let twice: (ℤ ∧ 𝟚) ≅ (ℤ ∧ 𝟚) ^ swapped ≅_transit (swapped ≅_symmetry)
        """,
    rejectContaining "a map undone on one side only is no isomorphism" "cannot unify" $
      categoryTest [category "isomorphism"] "let bad: 𝟚 ≅ 𝟙 ^ comatch { _ forth ^ only, _ back ^ yea, forth_back ^ reflect, back_forth ^ reflect }",
    -- a product is a limit of two objects: pairs factor a fan of two
    -- functions by pairing their outcomes and sums by `either`, and
    -- projections that both take the first side make no product.
    normalisesTo
      "the pair product's factor pairth outcomes"
      (categoryTest productPaths "let answer: ℤ ^ (+3 (({n: ℤ ^ n + +1} fan {n: ℤ ^ n · +2}) (∧_product @ℤ @ℤ).factor)) project₁")
      "answer"
      "+6",
    normalisesTo
      "the sum coproduct's factor taketh either side"
      (categoryTest (productPaths ++ [category "dual", "logic/or.tung"]) "let answer: ℤ ^ (+3 inject₀) (({n: ℤ ^ n + +1} fan @_ @_ @_ @(ℤ dual~make) {_: 𝟚 ^ +0}) (∨_coproduct @ℤ @𝟚).factor)")
      "answer"
      "+4",
    rejectContaining "projections that both take the first side make no product" "cannot unify" $
      categoryTest
        [category "limit/product"]
        "let bad: ℤ product ℤ ^ (ℤ ∧ ℤ) product~make project₀ project₀ {f₀, f₁ ^ {c ^ (c f₀) ⸴ (c f₁)}} {_, _ ^ reflect} {_, _ ^ reflect} {@C, g, h, agree₀, agree₁ ^ sorry}",
    -- a terminal object is a limit of the empty diagram: two are isomorphic,
    -- and a type with two values hath two functions to it from any other.
    accepts "the terminal objects of types are isomorphic" $
      categoryTest (productPaths ++ [category "isomorphism"]) "let same: 𝟙 ≅ 𝟙 ^ 𝟙_terminal unique 𝟙_terminal",
    rejectContaining "a type with two values is not terminal" "cannot unify" $
      categoryTest [category "limit/terminal"] "let bad: * terminal~terminal ^ 𝟚 terminal~make {@A ^ {_ ^ yea}} {@A, f ^ reflect}",
    -- a function equaliseth itself by `identity`, through which a fork
    -- factoreth as it is; so doth its coequaliser. a function and another
    -- that addeth one more are not equalised by `identity`.
    normalisesTo
      "a function's equaliser with itself factoreth a fork as it is"
      (categoryTest (limitPaths ++ map category ["limit/equaliser", "limit/equaliser_co", "limit_co", "dual", "isomorphism"]) equaliserSource)
      "answer"
      "+6",
    rejectContaining "two different functions are not equalised by identity" "cannot unify" $
      categoryTest
        [category "limit/equaliser"]
        "let bad: {n: ℤ ^ n + +1} equaliser {n: ℤ ^ n + +2} ^ ℤ equaliser~make {n: ℤ ^ n} reflect {h, _ ^ h} {_, _ ^ reflect} {_, _, agree ^ agree}",
    -- the pullback of a function along `identity` is its domain, projected
    -- by `identity` and the function; so is the pushout. projecting by
    -- `identity` on both sides doth not commute.
    normalisesTo
      "a pullback along identity factoreth a square by its first side"
      (categoryTest (limitPaths ++ map category ["limit/pullback", "limit/pushout", "limit_co", "dual", "isomorphism"]) pullbackSource)
      "answer"
      "+6",
    rejectContaining "projections that skip the function do not commute" "cannot unify" $
      categoryTest
        [category "limit/pullback"]
        "let f: [ℤ; ℤ] ^ {n ^ n + +1} let bad: f pullback {n: ℤ ^ n} ^ ℤ pullback~make {n: ℤ ^ n} {n: ℤ ^ n} reflect {h₀, _, _ ^ h₀} {_, _, _ ^ reflect} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}",
    -- search findeth that `identity` and its composites are monic and epic;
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
        bizen: ({_: 𝟚 ^ only}) epic { g cancel h agree ^ {u: 𝟙 ^ match u { only ^ {e ^ yea e} leibnitz agree }} extend }
        """,
    rejectContaining "a constant function is not monic" "cannot unify" $
      categoryTest monicPaths "bizen: ({_: 𝟚 ^ yea}) monic { g cancel h agree ^ agree }",
    -- `𝟘` is the limit of the identity functor on types: a cone factoreth
    -- through its component at `𝟘`, which agreeth with each projection by
    -- the cone's naturality and not by computation.
    accepts "the empty type is the limit of the identity functor" $
      categoryTest limitPaths (emptyLimit "initial c.natural"),
    rejectContaining "a limit's factoring agreeth by naturality, not by computation" "cannot unify" $
      categoryTest limitPaths (emptyLimit "reflect"),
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
        let bad: ((𝟚 ∧) to_⇒) ⊣ ((𝟚 →) to_⇒)
          ^ comatch {
            unit ^ comatch { _ component ^ {a, r ^ r ⸴ a}, _ natural ^ reflect },
            counit ^ comatch { _ component ^ {_ ⸴ f ^ yea f}, _ natural ^ reflect },
            triangle₀ @A ^ {p: 𝟚 ∧ A ^ match p { _ ⸴ _ ^ reflect }} extend,
            triangle₁ @B ^ {f: 𝟚 → B ^ reflect} extend
          }
        """,
    -- with two categories in scope, each `▽` and `identity` taketh the category
    -- of its morphisms, even when the back triangle followeth the forth.
    accepts "an adjunction's triangles infer their categories" $
      categoryTest
        [category "functor"]
        """
        record adjoint: [@: A category; @: B category; F: A ⇒ B; G: B ⇒ A; *] {
          unit: [@a: A; a ➝ ((a F.object) G.object)],
          counit: [@b: B; ((b G.object) F.object) ➝ b],
          triangle₀: [@a: A;
            (((unit @a) F.map) ▽ (counit @(a F.object))) = category~identity],
          triangle₁: [@b: B;
            ((unit @(b G.object)) ▽ ((counit @b) G.map)) = category~identity]
        }
        """,
    -- the dual of functions composeth the other way round. a dual morphism is
    -- its base morphism, so the call nameth the dual objects.
    normalisesTo "dual morphisms compose the other way round" (categoryTest [category "dual"] (dualSource "let answer: ℤ ^ " "")) "answer" "+3",
    rejectContaining "a dual morphism doth not compose forwards" "cannot unify +3 with +4" $
      categoryTest [category "dual"] (dualSource "let bad: (" ") = +4 ^ reflect"),
    -- a composite of functors mappeth inside both, and a functor search that
    -- faileth still faileth with the composite in scope.
    normalisesTo
      "a composite of functors mappeth inside both"
      (categoryTest ["type/composite.tung"] "let answer: (ℤ option) option ^ ((((+1 some) some) make: ℤ (option ⨾ option)) map {a ^ a + +1}) unmake")
      "answer"
      "(+2 some) some",
    rejectContaining "a composite leaveth a failed functor search failing" "no bizen of class" $
      categoryTest ["type/composite.tung"] "type box: [A: *; *] { box_of: [A; A box] } let bad: [ℤ box; ℤ box] ^ {b ^ (map @box b {a: ℤ ^ a})}",
    -- pairs of objects have the product category: a morphism is a pair of
    -- morphisms, composed side by side, and one function is none.
    normalisesTo
      "product morphisms compose side by side"
      ( categoryTest
          [category "product"]
          """
          let step: (ℤ ⸴ ℤ) ➝ (ℤ ⸴ ℤ) ^ {n: ℤ ^ n + +1} ⸴ {n: ℤ ^ n · +2}
          let twice: (ℤ ⸴ ℤ) ➝ (ℤ ⸴ ℤ) ^ step ▽ @(* ∧ *) @_ @(ℤ ⸴ ℤ) @(ℤ ⸴ ℤ) @(ℤ ⸴ ℤ) step
          let answer: ℤ ∧ ℤ ^ (+1 (twice project₀)) ⸴ (+1 (twice project₁))
          """
      )
      "answer"
      "+3 ⸴ +4",
    rejectContaining "one function is no product morphism" "cannot unify" $
      categoryTest [category "product"] "let bad: (ℤ ⸴ ℤ) ➝ (ℤ ⸴ ℤ) ^ {n: ℤ ^ n}",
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
        bizen: * category_bifunctor~bifunctor * * flag {
          _ map c ^ match c { yea flag_of ^ nay flag_of, nay flag_of ^ yea flag_of },
          identity_map @A @B ^ {c: A flag B ^ match c { _ flag_of ^ reflect }} extend,
          _ ▽_map @A₀ @_ @_ @B₀ _ ^ {c: A₀ flag B₀ ^ match c { _ flag_of ^ reflect }} extend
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
        let predicate_⇒ ^ (𝟚 ←) contravariant~to_⇒
        let mapped: (+2 ({n: ℤ ^ +2 ≤ n} ({n: ℤ ^ n + +1} (predicate_⇒.map @(ℤ dual~make) @(ℤ dual~make))))) = yea ^ reflect
        let yoneda_back: (({n: ℤ ^ +2 ≤ n} (lift @_ @predicate_⇒ @(ℤ dual~make))) unlift) = {n: ℤ ^ +2 ≤ n}
          ^ {n: ℤ ^ +2 ≤ n} (unlift_lift @_ @predicate_⇒ @(ℤ dual~make))
        let bimapped: (+2 ({n: ℤ ^ n + +4} (({n: ℤ ^ n + +1} ⸴ {n: ℤ ^ n · +3}) (category_bifunctor~map @(* dual) @* @* @{A, B ^ (A unmake) → B} @(→ profunctor~to_bifunctor) @(ℤ dual~make) @(ℤ dual~make) @ℤ @ℤ)))) = +21 ^ reflect
        """,
    accepts "couniversal and its unique witness dual universal morphisms" $
      categoryTest
        universalPaths
        """
        let bare_universal: ℤ couniversal (bare to_⇒)
          ^ comatch {
            object ^ ℤ dual~make,
            morphism ^ bare~unmake @ℤ,
            f factor ^ {b ^ (b bare~make) f},
            f factor_through @B ^ {a: (B dual~unmake) bare ^ match a { _ bare~make ^ reflect }} extend,
            f factor_unique @B g factoring ^ {b: B dual~unmake ^ {e ^ (b bare~make) e} leibnitz factoring} extend
          }
        let bare_iso: ℤ ≅ ℤ ^ bare_universal universal_co~unique bare_universal
        """,
    rejectContaining "a constant map is not dual universal for bare" "cannot unify" $
      categoryTest
        universalPaths
        """
        let bad: ℤ couniversal (bare to_⇒)
          ^ comatch {
            object ^ ℤ dual~make,
            morphism ^ ({_: ℤ bare ^ +0}: (ℤ bare) → ℤ),
            f factor ^ {b ^ (b bare~make) f},
            _ factor_through ^ reflect,
            factor_unique ^ sorry
          }
        """,
    rejectContaining "contramap doth not compose morphisms forwards" "cannot unify +3 with +4" $
      categoryTest
        ["class/functor/contravariant.tung"]
        """
        let bad: (+1 (<{contramap @(ℤ ←), {n: ℤ ^ n}, {n: ℤ ^ n + +1}, {n: ℤ ^ n · +2}})) = (+1 (contramap @(ℤ ←) {n: ℤ ^ n} ({n: ℤ ^ n + +1} ▷ {n: ℤ ^ n · +2}))) ^ reflect
        """
  ]
  where
    category name = "algebra/partial/category/" ++ name ++ ".tung"
    bifunctorPaths = [category "bifunctor" ++ " category_bifunctor"]
    limitPaths = map category ["limit", "functor"]
    productPaths = map category ["function", "limit", "limit/product"]
    monicPaths = map category ["monic", "epic"]
    universalPaths = map category ["universal", "universal_co", "dual", "isomorphism"] ++ ["class/functor.tung", "type/bare.tung"]
    equaliserSource =
      """
      let f: [ℤ; ℤ] ^ {n ^ n + +1}
      let same: f equaliser f ^ ℤ equaliser~make {n: ℤ ^ n} reflect {h, _ ^ h} {_, _ ^ reflect} {_, _, agree ^ agree}
      let answer: ℤ ^ +3 (({n: ℤ ^ n · +2} equaliser~fork reflect) same.factor)
      let same_co: f coequaliser f ^ (ℤ dual~make) equaliser~make {n: ℤ ^ n} reflect {h, _ ^ h} {_, _ ^ reflect} {_, _, agree ^ agree}
      let iso_co: ℤ ≅ ℤ ^ same_co limit_co~unique same_co
      """
    pullbackSource =
      """
      let f: [ℤ; ℤ] ^ {n ^ n + +1}
      let along: f pullback {n: ℤ ^ n} ^ ℤ pullback~make {n: ℤ ^ n} f reflect {h₀, _, _ ^ h₀} {_, _, _ ^ reflect} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}
      let agree: ({n: ℤ ^ n · +2} ▽ f) = ({n: ℤ ^ (n · +2) + +1} ▽ {n: ℤ ^ n}) ^ reflect
      let answer: ℤ ^ +3 (({n: ℤ ^ n · +2} square {n: ℤ ^ (n · +2) + +1} agree) along.factor)
      let along_co: f pushout {n: ℤ ^ n} ^ (ℤ dual~make) pullback~make {n: ℤ ^ n} f reflect {h₀, _, _ ^ h₀} {_, _, _ ^ reflect} {_, _, agree ^ agree} {_, _, agree₀, _ ^ agree₀}
      let iso_co: ℤ ≅ ℤ ^ along_co limit_co~unique along_co
      """
    monicSource =
      """
      let twice_monic: [@C: *; g, h: [C; ℤ]; agree: (g semigroupoid~▽ (category~identity semigroupoid~▽ category~identity)) = (h semigroupoid~▽ (category~identity semigroupoid~▽ category~identity)); g = h] ^ g monic~cancel h agree
      let twice_epic: [@C: *; g, h: [ℤ; C]; agree: ((category~identity semigroupoid~▽ category~identity) semigroupoid~▽ g) = ((category~identity semigroupoid~▽ category~identity) semigroupoid~▽ h); g = h] ^ g epic~cancel h agree
      let pair: [ℤ; ℤ ∧ ℤ] ^ {n ^ n ⸴ n}
      let pair_monic: pair monic ^ pair monic~split project₀ reflect
      let project_epic: project₀ epic ^ project₀ epic~split pair reflect
      let pair_cancel: [@C: *; g, h: [C; ℤ]; agree: (g semigroupoid~▽ pair) = (h semigroupoid~▽ pair); g = h] ^ g (monic~cancel @_ @pair_monic) h agree
      """
    emptyLimit agree =
      "let empty_limit: (functor~identity @*) limit ^ comatch { cone ^ comatch { apex ^ 𝟘, project ^ initial, _ natural ^ {a: 𝟘 ^ match a {}} extend }, c factor ^ c.project @𝟘, c factor_▽ @A ^ "
        ++ agree
        ++ ", g factor_unique @B h _ ^ {b: B ^ match b g {}} extend }"
    -- a test bringeth these modules and its own, each with any alias.
    categoryTest paths source =
      compileWith library "category_test.tung" $
        concatMap
          (\path -> "bring " ++ path ++ "\n")
          (["often.tung", "algebra/partial/category.tung", "algebra/partial/semigroupoid.tung", "combinator.tung", "is.tung", "logic/and.tung", "number/integer.tung", "finite/one.tung", "type/option.tung", "finite/two.tung"] ++ paths)
          ++ source
    dualSource before after =
      "let f: [ℤ; ℤ] ^ {a ^ a + +1} let g: [ℤ; ℤ] ^ {a ^ a · +2} "
        ++ before
        ++ "+1 (f (▽ @_ @_ @(ℤ dual~make) @(ℤ dual~make) @(ℤ dual~make)) g)"
        ++ after
    functorTest source = compileWith library "functor_test.tung" (functorPrelude ++ source)
    functorPrelude =
      """
      bring algebra/partial/category.tung
      bring algebra/partial/category/functor.tung category_functor
      bring algebra/partial/category/natural.tung
      bring combinator.tung
      bring is.tung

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
      let answer: ℕ ^ founded wellfounded_recur {x, _ ^ x next} 3
      """

-- a closed instance of a proved list theorem computeth to reflect, while a
-- false theorem's recursive proof and function extensionality are rejected.
soundnessCases :: Library -> [Test]
soundnessCases library =
  [ normalisesTo
      "a closed instance of a proved theorem computeth to reflect"
      ( compile
          """
          let closed: ((1 ‥ (2 ‥ empty)) reverse $ reverse) = (1 ‥ (2 ‥ empty)) ^ (1 ‥ (2 ‥ empty)) reverse_reverse
          let direct: ((1 ‥ (2 ‥ empty)) reverse $ reverse) = (1 ‥ (2 ‥ empty)) ^ reflect
          """
      )
      "closed"
      "direct",
    rejectContaining "appending is not commutative" "cannot unify" $
      compile "let bad: [a: ℕ list; b: ℕ list; (a · b) = (b · a)] ^ match a { empty ^ (b ·_empty) symmetry, first ‥ leftover ^ (first ‥) leibnitz (leftover bad b) }",
    rejectContaining "pointwise same functions are not provably same" "cannot unify" $
      compile "let bad: [f: [ℕ; ℕ]; g: [ℕ; ℕ]; [n: ℕ; (n f) = (n g)]; f = g] ^ {_ ^ reflect}"
  ]
  where
    compile source =
      compileWith library "soundness_test.tung" $
        unlines
          [ "bring is.tung",
            "bring algebra/total/hath_multiply.tung",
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
    let registered = sort (nub (map fst registeredFiles))
        actual = sort files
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
        ++ "let echo:𝟙 effect ^ read bind { _ ^ >{then, 'a' write_line, random, 0 sleep, only pure} } "
        ++ "let task:(ℤ task) effect ^ (+1 pure) fork"
    )

systemExplicitCase :: Map.Map String String -> Test
systemExplicitCase = typeErrWith "ground doth not export system effects" "unknown name 'arguments'" "bring often.tung let args ^ arguments"

runnerEffectsCase :: Map.Map String String -> Test
runnerEffectsCase imports =
  expectEq "runner effects" "type ok" (Harness.checkSource True source imports)
  where
    source =
      "bring often.tung bring effect/clock.tung bring effect/process.tung bring effect/system.tung bring web/server.tung bring collection/list.tung bring type/option.tung "
        ++ "let route:[_: request; response effect] ^ 'ok' ok $ pure "
        ++ "let main:𝟙 effect ^ >{then, arguments, 'TUNG_SETTING' environment, unix_time, 'true' process~run empty, 8080 serve route $ void}"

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
-- those of the classical real line, its integrals, and the roots of polynomials over it, and
-- nothing else may bring those.
classicalImportCase :: [(FilePath, String)] -> Test
classicalImportCase files = firstModuleFault files \path name declarations ->
  if not (classical name) && any classical [imported | Source.ImportDeclaration imported _ <- declarations]
    then Just (path ++ " imports classical logic")
    else Nothing
  where
    classical name =
      name `elem` ["calculus/integral.tung", "logic/classical.tung", "number/continuum_real.tung", "number/polynomial/root.tung"]

-- both parts of the fundamental theorem of calculus use `peirce` alone and hold
-- of the real line. the second needeth its ends in order, and the rise of the
-- function from the first end to the second.
calculusCases :: Library -> [Test]
calculusCases library =
  [ expectEq (name ++ " resteth on peirce's law alone") (Right ["classical~peirce"]) do
      checked <- libraryModule library "calculus/integral.tung"
      audit <- Source.auditProof checked name
      pure [Source.dependencyName used | used <- Source.auditDependencies audit, Source.dependencyKind used `elem` [Source.AxiomDependency, Source.SorryDependency]]
  | name <- ["∫_∂", "∂_∫"]
  ]
    ++ [ accepts "an integral over the real line hath its function for derivative" $
           calculus "let first:[f:[line; line]; a, b:line; f continuous a b; f ∂ (f ∫ a) a b] ^ f ∫_∂ a b",
         accepts "the integral of a derivative over the real line is a rise" $
           calculus (second "a derivative~at_most b" "((b f) + ((a f) -))"),
         rejectContaining "an integral needeth its ends in order" "unify" $
           calculus (second "b derivative~at_most a" "((b f) + ((a f) -))"),
         rejectContaining "the rise goeth from the first end to the second" "unify" $
           calculus (second "a derivative~at_most b" "((a f) + ((b f) -))")
       ]
  where
    second order rise =
      "let second:[f, g:[line; line]; a, b:line; order:" ++ order ++ "; law:g ∂ f a b; smooth:g continuous a b; (g ∫ a b) = " ++ rise ++ "] ^ f ∂_∫ g a b order law smooth"
    calculus source =
      compileWith library "calculus_test.tung" $
        unwords ["bring " ++ path ++ ".tung" | path <- ["algebra/total/hath_add", "algebra/total/hath_negate", "calculus/derivative", "calculus/integral", "homotopy/quotient", "is", "number/continuum_real", "number/real", "number/real_quotient"]]
          ++ " let line:* ^ ℝ quotient ≈ "
          ++ source

-- the fundamental theorem of algebra useth `peirce` alone, holdeth of every
-- polynomial that is not constant, and needeth its leading coefficient.
polynomialCases :: Library -> [Test]
polynomialCases library =
  [ expectEq "the fundamental theorem of algebra resteth on peirce's law alone" (Right ["classical~peirce"]) do
      checked <- libraryModule library "number/polynomial/root.tung"
      audit <- Source.auditProof checked "fundamental_theorem_real"
      pure [Source.dependencyName used | used <- Source.auditDependencies audit, Source.dependencyKind used `elem` [Source.AxiomDependency, Source.SorryDependency]],
    accepts "a cubic over the real line hath a root" $
      root "let cubic:[a, b, c, d:plane; apart:d ≠ zero; ((a ‥ (b ‥ (c ‥ list~empty))) value d _) root] ^ a fundamental_theorem_real (b ‥ (c ‥ list~empty)) d apart",
    rejectContaining "a polynomial with no leading coefficient hath no promised root" "unify" $
      root "let bad:[a, b, d:plane; apart:b ≠ zero; ((a ‥ (b ‥ list~empty)) value d _) root] ^ a fundamental_theorem_real (b ‥ list~empty) d apart",
    rejectContaining "a constant hath no promised root" "unify" $
      root "let bad:[d:plane; apart:d ≠ zero; (list~empty value d _) root] ^ d fundamental_theorem_real list~empty d apart",
    accepts "the solver proveth an identity of commutative rings" $
      solver "(v₀ · v₀) + (v₁ · v₁)",
    rejectContaining "the solver rejecteth a false identity" "unify" $
      solver "(v₀ · v₀) + (v₁ · v₀)"
  ]
  where
    root source =
      compileWith library "root_test.tung" $
        unwords ["bring " ++ path ++ ".tung" | path <- ["algebra/total/hath_zero", "algebra/total/ring_commutative", "collection/list", "homotopy/quotient", "is", "number/complex", "number/ring_complex", "number/polynomial", "number/polynomial/root", "number/real", "number/continuum_real", "number/real_quotient"]]
          ++ " let plane:* ^ (ℝ quotient ≈) complex "
          ++ source
    solver value =
      compileWith library "solve_test.tung" $
        "bring algebra/total/hath_add.tung bring algebra/total/hath_multiply.tung bring algebra/total/hath_negate.tung bring algebra/total/ring_commutative.tung bring algebra/total/ring_solve.tung bring collection/list.tung bring is.tung "
          ++ "let same:[@:A ring_commutative; a, b:A; (((a + b) · (a + (b -))) + ((b · b) + (b · b))) = ((a · a) + (b · b))] ^ (a ‥ (b ‥ list~empty)) solve (((v₀ + v₁) · (v₀ + (v₁ -))) + ((v₁ · v₁) + (v₁ · v₁))) ("
          ++ value
          ++ ") reflect"

-- a module below `algebra/` or `class/` declareth at most one class, named as
-- its file; one with none holdeth theory over a neighbouring class.
classLayoutCase :: [(FilePath, String)] -> Test
classLayoutCase files = firstModuleFault files \path name declarations ->
  case [classDeclarationName | Source.ClassDeclaration {Source.classDeclarationName} <- declarations] of
    [] -> Nothing
    _ | not (any (`isPrefixOf` name) ["algebra/", "class/"]) -> Just (path ++ " defineth a class outside the class directories")
    [className] | asciiName className == takeBaseName path -> Nothing
    [className] -> Just (path ++ " defineth class '" ++ className ++ "'")
    classes -> Just (path ++ " owneth " ++ show (length classes) ++ " classes")
  where
    -- module paths keep the documented ascii spellings of symbolic terms.
    asciiName = concatMap \character -> fromMaybe [character] (lookup character spellings)
    spellings = [('+', "add"), ('-', "negate"), ('/', "reciprocate"), ('÷', "divide"), ('%', "divide_leftover"), ('·', "multiply"), ('≤', "at_most"), ('≍', "equal"), ('=', "is"), ('∋', "contain"), ('⇒', "functor"), ('‖', "norm")]
