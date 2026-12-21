-- library registry, dependency, ownership, export, and type-checking invariants.
-- the graph must be acyclic, dependencies may not import ground, and each source
-- owneth at most one algebraic data declaration.
module Test.Standard (group) where

import Data.List (intercalate, isPrefixOf, nub, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, listToMaybe)
import Data.Set qualified as Set
import System.FilePath (takeBaseName, takeDirectory)
import Test.Harness (Test, expectEq, filesWithExtension, typeErrWith, typeOkWith)
import Test.Harness qualified as Harness
import Test.QuickCheck qualified as QuickCheck
import Test.Support (Library, accepts, compileAs, compileWith, eraseLevels, libraryModule, loadLibrary, normalisesAll, normalisesTo, rejectContaining, sameNormalIn)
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
      : equalityCases library
      ++ soundnessCases library
      ++ accessibleCases library
      ++ yonedaCases library
      ++ truncateCases library
      ++ raiseCases library
      ++ quotientCases library
      ++ topologyCases library
      ++ lawCases library
      ++ moduleCases library
      ++ carrierCases library
      ++ groupCases library
      ++ setCases library
      ++ rationalCases library
      ++ realCases library
      ++ numberCases library
      ++ [oneDataTypeCase (nub (map fst files))]

equalityCases :: Library -> [Test]
equalityCases library =
  [ expectEq "is helpers compute on reflection" (Right [True, True, True]) do
      program <- compile "let same:[x:ℤ; ℤ] ≔ x"
      traverse
        (\expression -> sameNormalIn program expression "reflect @ℤ @+1")
        [ "same leibnitz (reflect @ℤ @+1)",
          "(reflect @ℤ @+1) symmetry",
          "(reflect @ℤ @+1) transit (reflect @ℤ @+1)"
        ],
    accepts "library identity supporteth arbitrary types and dependent transport" $
      compile
        """
        let reflect_value:[@α:*; x:α; x = x] ≔ reflect
        let reflect_type:[@α:*; α = α] ≔ reflect
        let shift_type:[@α:*; @β:*; reflect:α = β; α; β] ≔ {x ^ x}
        let shift_value:[@α:*; @a:α; @b:α; @P:[α;*]; p:a = b; value:a P; b P] ≔ p rewrite value
        """,
    rejectContaining "library identity doth not provide axiom K" "axiom K" $
      compile "let k:[@α:*; @a:α; p:a = a; p = reflect] ≔ match p { reflect ^ reflect }",
    rejectContaining "transit requireth matching middle endpoints" "cannot unify" $
      compile "let bad ≔ (reflect @ℤ @+1) transit (reflect @ℤ @+2)"
  ]
  where
    compile source = compileWith library "is_test.tung" ("bring is.tung " ++ source)

-- canonical finite sets prove their laws in identity, with no added assumptions.
setCases :: Library -> [Test]
setCases library =
  [ expectEq "finite set laws have no holes or axioms" (Right ()) do
      program <- compile laws
      audits <- traverse (Source.auditProof program) ["join_commute", "meet_commute", "join_associate", "distribute", "least", "equal_sound"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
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
      compile "type token:* { only:token } let bad:token set ≔ set~empty",
    rejectContaining "the raw finite set constructor stayeth private" "unknown name 'ordered'" $
      compile "let bad ≔ list~empty ordered",
    rejectContaining "distinct finite sets cannot be proved identical" "cannot unify" $
      compile "let bad:(yea set~singleton) = (nay set~singleton) ≔ reflect"
  ]
  where
    compile source = compileWith library "set_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring type/set.tung
      bring type/list.tung
      bring type/two.tung
      bring class/hath_contain.tung
      bring class/hath_equal.tung
      bring class/hath_to.tung
      bring class/order/order_total.tung
      bring class/order/semilattice_lower.tung
      bring class/order/semilattice_upper.tung
      bring class/order/semilattice_upper_bounded.tung
      bring class/order/lattice_distributive.tung
      bring class/equal_to_is.tung
      bring is.tung
      """
    values =
      """
      let left ≔ (yea ‥ (nay ‥ (yea ‥ list~empty))) to @(𝟚 set)
      let right ≔ (set~empty set~put nay) set~put yea
      """
    laws =
      """
      let join_commute:[@α:*; @:α order_total; a:α set; b:α set; (a ⋎ b) = (b ⋎ a)] ≔ a ⋎_commute b
      let meet_commute:[@α:*; @:α order_total; a:α set; b:α set; (a ⋏ b) = (b ⋏ a)] ≔ a ⋏_commute b
      let join_associate:[@α:*; @:α order_total; a:α set; b:α set; c:α set; ((a ⋎ b) ⋎ c) = (a ⋎ (b ⋎ c))] ≔ a ⋎_⋎ b c
      let distribute:[@α:*; @:α order_total; a:α set; b:α set; c:α set; (a ⋏ (b ⋎ c)) = ((a ⋏ b) ⋎ (a ⋏ c))] ≔ a ⋏_⋎ b c
      let least:[@α:*; @:α order_total; a:α set; (set~empty ⋎ a) = a] ≔ a ⟂_⋎
      let equal_sound:[@α:*; @:α order_total; a:α set; b:α set; (a ≍ b) = yea; a = b] ≔ a ≍_= b
      """

-- canonical rationals prove their field, order, and metric laws with no axioms.
rationalCases :: Library -> [Test]
rationalCases library =
  [ expectEq "rational field, order, and margin laws have no holes or axioms" (Right ()) do
      program <- compile laws
      audits <- traverse (Source.auditProof program) ["add_associate", "distribute", "reciprocate_back", "order_sound", "equal_sound", "margin"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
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
        ("(+6 ratio 2) to @(ℤ optional)", "+2 some"),
        ("((-5) ratio 3) to @string", "'-5/4'")
      ],
    rejectContaining "the raw rational constructor stayeth private" "unknown name 'reduced'" $
      compile "let bad ≔ +1 reduced 0 only",
    rejectContaining "distinct reduced rationals cannot be proved identical" "cannot unify" $
      compile "let bad: (+1 ratio 1) = (+1 ratio 2) ≔ reflect",
    rejectContaining "zero hath no reciprocal" "cannot unify" $
      compile "let bad: ((zero /) · zero) = (one @ℚ) ≔ zero /_· reflect"
  ]
  where
    compile source = compileWith library "rational_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring class/algebra/total/ring_division.tung
      bring class/algebra/total/field.tung
      bring class/algebra/total/hath_add.tung
      bring class/algebra/total/hath_divide.tung
      bring class/algebra/total/hath_multiply.tung
      bring class/algebra/total/hath_one.tung
      bring class/algebra/total/hath_reciprocate.tung
      bring class/algebra/total/hath_zero.tung
      bring class/algebra/total/monoid_add.tung
      bring class/algebra/total/semigroup_add.tung
      bring class/algebra/total/semiring.tung
      bring class/equal_to_is.tung
      bring class/hath_equal.tung
      bring class/hath_to.tung
      bring class/order/hath_at_most.tung
      bring class/order/order_partial.tung
      bring is.tung
      bring type/integer.tung
      bring type/natural.tung
      bring type/optional.tung
      bring type/rational.tung
      bring type/string/building.tung
      bring type/two.tung
      """
    laws =
      """
      let add_associate: [a: ℚ; b: ℚ; c: ℚ; ((a + b) + c) = (a + (b + c))] ≔ a +_+ b c
      let distribute: [a: ℚ; b: ℚ; c: ℚ; (a · (b + c)) = ((a · b) + (a · c))] ≔ a ·_+ b c
      let reciprocate_back: [a: ℚ; p: a ≠ zero; ((a /) · a) = one] ≔ a /_· p
      let reciprocate_zero: (zero /) = (zero @ℚ) ≔ zero_/
      let order_sound: [a: ℚ; b: ℚ; (a ≤ b) = yea; (b ≤ a) = yea; a = b] ≔ a ≤_= b
      let equal_sound: [a: ℚ; b: ℚ; (a ≍ b) = yea; a = b] ≔ a ≍_= b
      let margin: [a: ℚ; b: ℚ; [k: ℕ; (a ≤ (b + (k unit))) = yea]; (a ≤ b) = yea] ≔ a ≤_by_margin b
      """

-- regular cauchy reals prove constructive order, apartness, field, limit, and
-- distributive-lattice laws with no axioms; the lattice laws use `extend`,
-- which paths prove.
realCases :: Library -> [Test]
realCases library =
  [ expectEq "constructive real ring, apartness, field, and limit theorems use no axioms" (Right ()) do
      program <- compile laws
      audits <- traverse (Source.auditProof program) ["order_transit", "add_associate", "distribute", "cotransitive", "tight", "reciprocal", "archimedean_bound", "completeness"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
    expectEq "real sequence extensionality and lattice laws use no axioms" (Right ()) do
      program <- compile latticeLaws
      audits <- traverse (Source.auditProof program) ["join_commute", "distribute_lattice", "multiply_commute"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
    normalisesAll
      "real and complex operations compute rational approximations"
      (compile "")
      [ ("(((+1 ratio 1) to @ℝ) + ((+1 ratio 2) to @ℝ)) approximate 0", "+5 ratio 5"),
        ("(((+2 ratio 2) to @ℝ) · ((+3 ratio 3) to @ℝ)) approximate 0", "+1 ratio 1"),
        ("((+2 to @ℝ) reciprocate ((1 below_at reflect) inject₁)) approximate 0", "+1 ratio 1"),
        ("(((3 to @ℝ) +i (4 to @ℝ)) ‖) approximate 0", "25 to @ℚ")
      ],
    rejectContaining "the raw real constructor stayeth private" "unknown name 'regular_of'" $
      compile "let bad ≔ {_: ℕ ^ zero} regular_of",
    rejectContaining "reals claim no decidable partial order" "order_partial" $
      compile "let need_order: [@α: *; @: α order_partial; α; α] ≔ {a ^ a} let bad ≔ need_order @ℝ (zero @ℝ)",
    rejectContaining "reals claim no unguarded total reciprocal" "hath_/" $
      compile "let bad ≔ (zero @ℝ) /",
    rejectContaining "a real reciprocal requireth apartness from zero" "cannot unify" $
      compile "let bad: (zero @ℝ) below zero ≔ 0 below_at reflect",
    rejectContaining "a non-regular sequence cannot build a real" "cannot unify" $
      compile "let bad: ℝ ≔ {n: ℕ ^ n to @ℚ} from_sequence {_, _ ^ reflect}",
    expectEq "the real quotient's ring laws hold in = and use no axioms" (Right ()) do
      program <- compile quotientLaws
      audits <- traverse (Source.auditProof program) ["add_commute", "negate_multiply", "inside_add"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
    normalisesAll
      "rational distance and inner product compute"
      (compile spaces)
      [ ("(1 to @ℚ) distance (4 to @ℚ)", "3 to @ℚ"),
        ("(4 to @ℚ) distance (1 to @ℚ)", "3 to @ℚ"),
        ("(2 to @ℚ) inner (3 to @ℚ)", "6 to @ℚ")
      ],
    expectEq "rational normed, distance, and inner product laws use no axioms" (Right ()) do
      program <- compile (spaces ++ spaceLaws)
      audits <- traverse (Source.auditProof program) ["distance_unique", "inner_unique", "norm_scale", "banach_distance"]
      mapM_ (Source.verifyProof program True (Just [])) audits,
    rejectContaining "the rationals have no banach instance" "no bizen" $
      compile (spaces ++ "let bad: [s: [ℕ; ℚ]; ok: s banach~cauchy @ℚ; ℚ] ≔ s banach~limit ok")
  ]
  where
    compile source = compileWith library "real_test.tung" (imports ++ "\n" ++ source)
    spaces = "bring class/algebra/total/hath_inner.tung\nbring class/algebra/total/module.tung\nbring class/banach.tung\nbring class/hath_distance.tung\nbring class/normed.tung\n"
    spaceLaws =
      """
      let distance_unique: [a: ℚ; b: ℚ; at_zero: (a distance b) = zero; a = b] ≔ a distance_zero b at_zero
      let inner_unique: [a: ℚ; at_zero: (a inner a) = zero; a = zero] ≔ a inner_zero at_zero
      let norm_scale: [r: ℚ; a: ℚ; ((r ∘ a) ‖) = ((r ‖) · (a ‖))] ≔ r ∘_‖ a
      let banach_distance: [@ρ: *; @μ: *; @: ρ banach μ; a: μ; b: μ; (a distance b) = (b distance a)] ≔ a distance_commute b
      let metric_cauchy: [@μ: *; @: μ hath_distance ℚ; s: [ℕ; μ]; *] ≔ s banach~cauchy @ℚ
      """
    -- `+_commute` and `-_·` reach the quotient's `ring` bizen; `inside_add`
    -- computeth through `map₂`.
    quotientLaws =
      """
      bring class/algebra/total/ring.tung
      bring class/algebra/total/semiring.tung
      bring type/quotient.tung
      bring type/real_quotient.tung
      let add_commute: [a: ℝ quotient ≈; b: ℝ quotient ≈; (a + b) = (b + a)] ≔ a semiring~+_commute b
      let negate_multiply: [a: ℝ quotient ≈; b: ℝ quotient ≈; ((a -) · b) = ((a · b) -)] ≔ a -_· b
      let inside_add: [a: ℝ; b: ℝ; ((a inside) + (b inside)) = ((a + b) inside)] ≔ reflect
      """
    imports =
      """
      bring class/algebra/total/hath_add.tung
      bring class/algebra/total/hath_multiply.tung
      bring class/algebra/total/hath_one.tung
      bring class/algebra/total/hath_negate.tung
      bring class/algebra/total/hath_reciprocate.tung
      bring class/algebra/total/hath_zero.tung
      bring class/hath_norm.tung
      bring class/hath_to.tung
      bring class/order/lattice_distributive.tung
      bring class/order/order_partial.tung
      bring class/order/semilattice_lower.tung
      bring class/order/semilattice_upper.tung
      bring is.tung
      bring type/complex.tung
      bring type/integer.tung
      bring type/or.tung
      bring type/rational.tung
      bring type/real.tung
      bring type/two.tung
      """
    laws =
      """
      let order_transit: [a: ℝ; b: ℝ; c: ℝ; a at_most b; b at_most c; a at_most c] ≔ a at_most_transit b c
      let add_associate: [a: ℝ; b: ℝ; c: ℝ; ((a + b) + c) ≈ (a + (b + c))] ≔ a +_+_≈ b c
      let distribute: [a: ℝ; b: ℝ; c: ℝ; (a · (b + c)) ≈ ((a · b) + (a · c))] ≔ a ·_+_≈ b c
      let cotransitive: [a: ℝ; b: ℝ; c: ℝ; a below c; (a below b) ∨ (b below c)] ≔ a below_split b c
      let tight: [a: ℝ; b: ℝ; (a apart b) ¬; a ≈ b] ≔ a apart_tight b
      let reciprocal: [a: ℝ; p: a apart zero; (a · (a reciprocate p)) ≈ one] ≔ a ·_reciprocate_≈ p
      let archimedean_bound: [a: ℝ; (a ‖) at_most ((a cap) to @ℝ)] ≔ a archimedean
      let completeness: [s: [ℕ; ℝ]; ok: s cauchy; n: ℕ; (((n s) -+ (s limit ok)) ‖) at_most ((n rational~unit) to @ℝ)] ≔ s limit_converge ok n
      """
    latticeLaws =
      """
      let join_commute: [a: ℝ; b: ℝ; (a ⋎ b) = (b ⋎ a)] ≔ a ⋎_commute b
      let distribute_lattice: [a: ℝ; b: ℝ; c: ℝ; (a ⋏ (b ⋎ c)) = ((a ⋏ b) ⋎ (a ⋏ c))] ≔ a ⋏_⋎ b c
      let multiply_commute: [a: ℝ; b: ℝ; (a · b) = (b · a)] ≔ a ·_commute b
      """

-- each ℕ host operation computeth natively on literals and unfoldeth its
-- structural model otherwise; the two must agree, and proofs may use the model.
numberCases :: Library -> [Test]
numberCases library =
  [ agreement "ℕ" (libraryModule library "type/natural.tung") ["equal", "at_most", "add", "subtract", "multiply", "divide_leftover"] (0, 12) (show :: Int -> String),
    agreement "ℤ" (libraryModule library "type/integer.tung") ["equal", "at_most", "add", "subtract", "multiply", "divide_leftover"] (-12, 12) signed,
    agreement "unicode" (libraryModule library "type/unicode.tung") ["equal", "at_most"] (0, 3) (\index -> ['`', characters !! index]),
    agreement "string" (libraryModule library "type/string/building.tung") ["equal_string", "at_most_string", "join_string"] (0, 40) (\index -> "'" ++ spelled index ++ "'"),
    accepts "a modelled operation is proved by computation and by induction" $
      compileWith library "natural_proof.tung" proofs,
    normalisesAll "sums, powers, choices, and least divisors compute on literals" (compileWith library "counting_test.tung" counting) [("5 Σ {i ^ i}", "10"), ("2 power 10", "1024"), ("5 !", "120"), ("5 choose 2", "10"), ("91 least_divisor", "7"), ("3 prime_above", "7")],
    accepts "the counting, prime, and diagonal theorems apply at concrete values" $
      compileWith library "counting_test.tung" (counting ++ theorems),
    rejectContaining "a wrong sum is rejected" "cannot unify" $
      compileWith library "counting_test.tung" (counting ++ "let bad: (4 Σ {i ^ i}) = 7 ≔ reflect"),
    rejectContaining "no number reacheth the diagonal subset" "cannot unify" $
      compileWith library "counting_test.tung" (counting ++ "let bad: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) = (f diagonal ∁)] ≔ reflect")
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
      bring type/natural.tung
      bring class/algebra/total/hath_add.tung
      bring is.tung
      let right_zero: [n: ℕ; (n + 0) = n] ≔ reflect
      let left_zero: [n: ℕ; (0 + n) = n] ≔
        match n {
          0 ^ reflect,
          k next ^ {x: ℕ ^ x next} leibnitz (k left_zero)
        }
      """
    counting =
      """
      bring class/algebra/total/hath_add.tung
      bring class/algebra/total/hath_multiply.tung
      bring class/order/complement.tung
      bring diagonal.tung
      bring is.tung
      bring type/natural.tung
      bring type/natural_below.tung
      bring type/natural_binomial.tung
      bring type/natural_division.tung
      bring type/natural_sum.tung
      bring type/or.tung
      bring type/powerset.tung
      bring type/zero.tung

      """
    theorems =
      """
      let twice: ((5 Σ {i ^ i}) · 2) = (4 · 5) ≔ 4 gauss
      let cube: ((1 + 2) power 3) = (4 Σ {k ^ (3 choose k) · ((1 power k) · (2 power (3 ∸ k)))}) ≔ 1 binomial 2 3
      let beyond: [n: ℕ; n below (n prime_above)] ≔ n prime_above_above
      let split: [n: ℕ; a: ℕ; b: ℕ; held: (n prime_above) ∣ (a · b); ((n prime_above) ∣ a) ∨ ((n prime_above) ∣ b)] ≔ (n prime_above) euclid a b (n prime_above_prime) held
      let crowded: [f: [2 natural_below; 1 natural_below]; inject: [i: 2 natural_below; j: 2 natural_below; (i f) = (j f); i = j]; 𝟘] ≔ 1 pigeonhole f inject
      let missed: [f: [ℕ; ℕ powerset]; a: ℕ; (a f) ≠ (f diagonal ∁)] ≔ f cantor a
      """

-- the yoneda and yoneda_co round trips compute for `optional`, a functor on
-- the fallback category of functions; yoneda's transformation direction
-- needeth naturality, yoneda_co's other direction needeth quotients, and
-- false round trips are rejected.
yonedaCases :: Library -> [Test]
yonedaCases library =
  [ normalisesTo "lifting a value and taking it back computeth to the value" (compile "") "((+3 some) lift) unlift" "+3 some",
    accepts "a proved round trip computeth to reflect" $
      compile "let back: (((+3 some) lift) unlift) = (+3 some) ≔ (+3 some) unlift_lift",
    rejectContaining "the transformation direction needeth a naturality proof" "cannot unify" $
      compile "let bad: [n: optional yoneda ℤ; ((n unlift) lift) = @(optional yoneda ℤ) n] ≔ n lift_unlift reflect",
    accepts "a value's lift is natural, as a transformation from hom_⇒" $
      compile "bring class/algebra/partial/category/natural.tung let natural_lift: [a: ℤ optional; (a lift) natural @→ @optional] ≔ a lift_natural let as_⇛: [a: ℤ optional; (a lift) ⇛ @→ @→ @_ @optional @hom_⇒ @_] ≔ a lift_natural",
    accepts "a natural transformation is the lift of its value, as one equation" $
      compile "let back: [n: optional yoneda ℤ; natural_n: n natural; ((n unlift) lift) = @(optional yoneda ℤ) n] ≔ n lift_unlift natural_n",
    rejectContaining "lifting doth not give the value under another function" "cannot unify" $
      compile "let bad: [a: ℤ optional; ({x ^ x + +1} (a lift)) = a] ≔ a unlift_lift",
    accepts "yoneda_co mappeth a type that hath no functor" $
      compile "type twice: [α: *; *] { twice_of: [α; α; α twice] } let changed: twice yoneda_co string ≔ ((+1 twice_of +2) lift_co) map (to @string)",
    normalisesTo "yoneda_co unlifteth after composed changes" (compile "let changed ≔ (((+1 some) lift_co) map {x ^ x + +1}) map {x ^ x + +1}") "changed unlift_co" "+3 some",
    normalisesTo "a yoneda_co round trip computeth to the value" (compile "") "((+3 some) lift_co) unlift_co" "+3 some",
    rejectContaining "a yoneda_co is not the lift of its unlift without quotients" "cannot unify" $
      compile "let bad: [c: optional yoneda_co ℤ; ((c unlift_co) lift_co) = c] ≔ reflect"
  ]
  where
    compile source = compileWith library "yoneda_test.tung" ("bring type/optional.tung bring often.tung bring class/algebra/partial/category/yoneda.tung " ++ source)

-- a truncation computeth on `inside`, joineth any two values, and giveth up
-- a value only for a type whose values are all joined.
truncateCases :: Library -> [Test]
truncateCases library =
  [ normalisesAll "a truncation mappeth and bindeth on inside" (compile "") [("(+1 inside) map {a ^ a + +1}", "+2 inside"), ("(+1 inside) bind {a ^ (a + +1) inside}", "+2 inside")],
    accepts "any two truncated values are equal" $
      compile "let same: (+1 inside) = (+2 inside) ≔ squash_=",
    accepts "a truncation is matched into a truncation by rows" $
      compile "let twice: [ℤ truncate; ℤ truncate] ≔ {a inside ^ (a + a) inside, i (a squash b) ^ i ((a twice) squash (b twice))}",
    rejectContaining "a truncation's row keepeth no witness" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ≔ {a inside ^ a, i (a squash b) ^ 0}",
    rejectContaining "a truncation is not left without joining" "cannot unify" $
      compile "let first: [ℤ truncate; ℤ] ≔ {t ^ {a, _ ^ {_ ^ a}} out {a ^ a} t}"
  ]
  where
    compile source = compileWith library "truncate_test.tung" ("bring often.tung bring type/truncate.tung " ++ source)

-- a raise holdeth a value in any higher universe and giveth it back. its
-- written levels travel to importers, whose display nameth them.
raiseCases :: Library -> [Test]
raiseCases library =
  [ normalisesTo "a raised value unwrappeth to itself" (compile "") "(+1 wrap) unwrap" "+1",
    accepts "a raise putteth a type beside types of a higher universe" $
      compile "let types: (* @1) list ≔ >{‥, *, ℤ raise, list~empty}",
    rejectContaining "a type is not in a higher universe unraised" "inconsistent universe constraints" $
      compile "let types: (* @1) list ≔ >{‥, *, ℤ, list~empty}",
    expectEq "an importer showeth a raise's written levels" (Right ["[* @u; * @(u ⊔ v)]", "[@α: * @u; α; α raise~raise]"]) do
      program <- compile ""
      traverse (Source.typeOfName program) ["raise", "wrap"]
  ]
  where
    compile source = compileWith library "raise_test.tung" ("bring often.tung bring type/list.tung bring type/raise.tung " ++ source)

-- a quotient computeth on `inside`, maketh related values equal, and is left
-- only for a set by a function that respecteth the relation.
quotientCases :: Library -> [Test]
quotientCases library =
  [ normalisesAll "a quotient mappeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ≔ 3 inside let moved: ℕ quotient {_, _ ^ 𝟙} ≔ {a ^ a + 1} quotient~map {_, _, _ ^ only} three let four: ℕ quotient {_, _ ^ 𝟙} ≔ 4 inside") [("moved", "four")],
    accepts "related values are equal in a quotient" $
      compile "let same: (3 inside) = @(ℕ quotient {_, _ ^ 𝟙}) (4 inside) ≔ 3 relate_= 4 only",
    rejectContaining "a quotient's rows cover its relation and its squares" "missing" $
      compile "let first: [ℕ quotient {_, _ ^ 𝟙}; ℕ] ≔ {a inside ^ a}",
    rejectContaining "a quotient is left only by a function that respecteth its relation" "cannot unify" $
      compile "let first: [s: ℕ set; ℕ quotient {_, _ ^ 𝟙}; ℕ] ≔ {s, t ^ s out {a ^ a} {a, _, _ ^ {_ ^ a}} t}",
    normalisesAll "a binary map of quotients computeth on inside" (compile "let three: ℕ quotient {_, _ ^ 𝟙} ≔ 3 inside let four: ℕ quotient {_, _ ^ 𝟙} ≔ 4 inside let seven: ℕ quotient {_, _ ^ 𝟙} ≔ {a: ℕ, b: ℕ ^ a + b} map₂ {_, _, _, _ ^ only} {_, _, _, _ ^ only} three four let sum: ℕ quotient {_, _ ^ 𝟙} ≔ 7 inside") [("seven", "sum")],
    accepts "quotient induction joineth every value from the values brought inside" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ≔ squash induction_path {u ^ u} {_ ^ 0 inside} {a ^ a relate 0 only} s",
    rejectContaining "quotient induction needeth a path at every value brought inside" "cannot unify" $
      compile "let joined: [s: ℕ quotient {_, _ ^ 𝟙}; s ≡ (0 inside)] ≔ squash induction_path {u ^ u} {_ ^ 0 inside} {a ^ constant} s",
    accepts "a map out of a quotient whose equal outcomes force the relation is injective" $
      compile "let inject: [n_set: ℕ set; s: ℕ quotient =; t: ℕ quotient =; (s (n_set out {a ^ a} {_, _, r ^ r =_to_≡})) = (t (n_set out {a ^ a} {_, _, r ^ r =_to_≡})); s = t] ≔ n_set out_injective {a ^ a} {_, _, r ^ r =_to_≡} {_, _, e ^ e} s t"
  ]
  where
    compile source = compileWith library "quotient_test.tung" ("bring often.tung bring is.tung bring type/one.tung bring type/path.tung bring type/quotient.tung " ++ source)

-- the group theorems hold for signs under multiplication; a monoid whose
-- values lack inverses cannot be a group. homomorphisms join additive groups,
-- so theirs use `𝟚` under exclusive or.
groupCases :: Library -> [Test]
groupCases library =
  [ normalisesAll "the inverse of a product computeth for a small group and its reversed wrapper" (compile "") [("(minus · minus) /", "plus"), ("minus /· plus", "minus"), ("(minus reversed) /", "minus reversed")],
    accepts "group theorems apply to a concrete group and its reversed wrapper" $
      compile "let twice: ((minus /) /) = minus ≔ minus /_/ let turned: ((plus · minus) /) = ((minus /) · (plus /)) ≔ plus /_over_· minus let reversed_cancel: ((minus reversed) /· (minus reversed)) = one ≔ (minus reversed) /·_cancel",
    accepts "the homomorphism theorems apply to a concrete homomorphism" $
      homomorphism "let trivial: 𝟚 homomorphic 𝟚 ≔ {_ ^ nay} homomorphic_of {_, _ ^ reflect} let sent: ((zero @𝟚) trivial.map) = zero ≔ trivial zero_map let same: (nay trivial.map) = (yea trivial.map) ≔ trivial kernel_fibre nay yea (trivial fibre_kernel nay yea reflect) let reached: trivial.map image (nay + (nay -)) ≔ trivial image_+ nay (nay -) (trivial image_zero) (trivial image_- nay (trivial image_zero))",
    rejectContaining "an image keepeth no witness" "cannot unify" $
      homomorphism "bring type/truncate.tung let witness: [{_: 𝟚 ^ nay} image nay; 𝟚] ≔ {_ inside ^ nay, i (a squash b) ^ yea}",
    rejectContaining "a map that turneth bits is no homomorphism" "cannot unify" $
      homomorphism "let turn: [𝟚; 𝟚] ≔ {yea ^ nay, nay ^ yea} let bad: 𝟚 homomorphic 𝟚 ≔ turn homomorphic_of {_, _ ^ reflect}",
    rejectContaining "a value without an inverse maketh no group" "cannot unify" $
      compileWith library "group_test.tung" "bring often.tung bring is.tung bring class/algebra/total/group_multiply.tung bring class/algebra/total/hath_reciprocate.tung bizen: 𝟚 hath_/ { let /: [a:] ≔ a } bizen: 𝟚 group_· { let ·_/ ≔ {yea ^ reflect, nay ^ reflect} let /_· ≔ {yea ^ reflect, nay ^ reflect} }"
  ]
  where
    compile source = compileWith library "group_test.tung" (sign ++ source)
    homomorphism source = compileWith library "group_homomorphism_test.tung" ("bring class/algebra/total/hath_add.tung bring class/algebra/total/hath_negate.tung bring class/algebra/total/hath_zero.tung bring group_homomorphism.tung bring is.tung bring type/fibre.tung bring type/two.tung " ++ source)
    sign =
      """
      bring class/algebra/total/group_multiply.tung
      bring class/algebra/total/hath_reciprocate.tung
      bring class/algebra/total/hath_multiply.tung
      bring class/algebra/total/hath_one.tung
      bring class/algebra/total/monoid_multiply.tung
      bring class/algebra/total/semigroup_multiply.tung
      bring is.tung
      bring type/reversed.tung
      type sign: * { plus: sign, minus: sign }
      bizen: sign hath_· { let · ≔ {plus, b ^ b, minus, plus ^ minus, minus, minus ^ plus} }
      bizen: sign hath_one { let one ≔ plus }
      bizen: sign semigroup_· { let ·_· ≔ {plus, _, _; minus, plus, _; minus, minus, plus; minus, minus, minus ^ reflect} }
      bizen: sign monoid_· { let one_· ≔ {plus; minus ^ reflect} let ·_one ≔ {plus; minus ^ reflect} }
      bizen: sign hath_/ { let /: [a:] ≔ a }
      bizen: sign group_· { let ·_/ ≔ {plus; minus ^ reflect} let /_· ≔ {plus; minus ^ reflect} }

      """

-- every ring is a module over itself; a module needeth a ring of scalars.
moduleCases :: Library -> [Test]
moduleCases library =
  [ normalisesTo "a ring acteth on itself by multiplication" (compile "") "+3 ∘ +4" "+12",
    accepts "the module laws of a ring over itself are proved" $
      compile "let law: [r: ℤ; s: ℤ; a: ℤ; ((r · s) ∘ a) = (r ∘ (s ∘ a))] ≔ r ·_∘ s a",
    rejectContaining "floats are no ring of scalars" "no bizen" $
      compile "let bad: float ≔ 2.0 ∘ 3.0"
  ]
  where
    compile source = compileWith library "module_test.tung" ("bring often.tung bring class/algebra/total/module.tung " ++ source)

-- `first` and `last` keep the leftmost and rightmost `some`, and `reversed`
-- swappeth a product's sides; `first` is no commutative product.
carrierCases :: Library -> [Test]
carrierCases library =
  [ normalisesAll
      "first, last, and reversed carriers combine"
      (compile "")
      [ ("((none first) · ((+1 some) first)) · ((+2 some) first)", "(+1 some) first"),
        ("((+1 some) last~last) · (((+2 some) last~last) · (none last~last))", "(+2 some) last~last"),
        ("((+1 ‥ empty) reversed) · ((+2 ‥ empty) reversed)", "(+2 ‥ (+1 ‥ empty)) reversed"),
        ("((+1 ‥ empty) reversed) · one", "(+1 ‥ empty) reversed"),
        ("(((+3 multiplicative) · (+4 multiplicative)) /) unwrap", "-7")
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
      bagCompile "let bad: ℤ bag ≔ list~empty counted only",
    rejectContaining "the first carrier doth not swap" "cannot unify" $
      compile "let bad: (((+1 some) first) · ((+2 some) first)) = (((+2 some) first) · ((+1 some) first)) ≔ reflect",
    rejectContaining "a reversed monoid without inverses is no group" "no bizen" $
      compile "let bad: (ℤ list) _reversed ≔ ((+1 ‥ empty) reversed) /",
    rejectContaining "a multiplicative monoid without negation is no group" "no bizen" $
      compile "let bad: ℕ _multiplicative ≔ (3 multiplicative) /"
  ]
  where
    compile source = compileWith library "carrier_test.tung" ("bring often.tung bring class/algebra/total/group_add.tung bring class/algebra/total/group_multiply.tung bring type/first.tung bring type/last.tung bring type/list.tung bring type/multiplicative.tung bring type/optional.tung bring type/reversed.tung " ++ source)
    bagCompile source = compileWith library "bag_test.tung" ("bring often.tung bring class/hath_cardinality.tung bring type/bag.tung bring type/list.tung bring type/one.tung " ++ source)

-- a relation with nothing smaller is well-founded, and recursion on it runneth
-- the step once.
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
          let open: [_:] ≔ 𝟘
          let whole_open ≔ only
          let empty_open ≔ only
          let meet_open: [_:; _:; _:; _:] ≔ only
          let join_open: [_:; _:] ≔ only
        }
        """,
    accepts "lying under goeth through meets" $
      compile
        """
        let left_twice: [@α: *; u: [α; *]; v: [α; *]; w: [α; *]; ((u meet v) meet w) subset u]
          ≔ ((u meet v) meet w) subset_transit (u meet v) u ((u meet v) meet_subset_former w) (u meet_subset_former v)
        """,
    rejectContaining "a part lieth not under its meet" "cannot unify" $
      compile "let bad: [@α: *; u: [α; *]; v: [α; *]; u subset (u meet v)] ≔ {_, held ^ held}"
  ]
  where
    compile source = compileWith library "topology_test.tung" (imports ++ "\n" ++ source)
    imports =
      """
      bring class/algebra/partial/semigroupoid.tung
      bring class/topology.tung
      bring type/zero.tung
      bring type/one.tung
      """
    discrete =
      """
      type discrete: [α: *; *] { lay: [α; α discrete] }
      bizen: [@α: *; (α discrete) topology] {
        let open: [_:] ≔ 𝟙
        let whole_open ≔ only
        let empty_open ≔ only
        let meet_open: [_:; _:; _:; _:] ≔ only
        let join_open: [_:; _:] ≔ only
      }
      let discrete_continuous: [@α: *; @β: *; @: β topology; f: [α discrete; β]; f continuous] ≔ {_, _ ^ only}
      let both: [@α: *; @β: *; @γ: *; @: γ topology; f: [α discrete; β discrete]; g: [β discrete; γ]; (f ▷ g) continuous]
        ≔ f ▷_continuous g (f discrete_continuous) (g discrete_continuous)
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
        let by_zero: (+7 % +0) = (+0 ⸴ +7) ≔ +7 %_zero
        let rebuilt ≔ -7 %_·_+ +0
        let kept ≔ -7 %_nonnegative -2 {k ^ match k {}}
        """,
    rejectContaining "dividing by zero keepeth the dividend" "cannot unify" $
      euclideanTest "let bad: (+7 % +0) = (+0 ⸴ +0) ≔ +7 %_zero",
    rejectContaining "the leftover's bounds need a nonzero divisor" "not exhaustive" $
      euclideanTest "let bad ≔ -7 %_nonnegative +0 {k ^ match k {}}",
    -- `≤`'s inputs are unified while its dictionary waiteth on the carrier,
    -- which only its type input fixeth; instance search then filleth it.
    accepts "a law over a member is unified while the member's dictionary waiteth" $
      compileWith
        library
        "order_member_test.tung"
        """
        bring class/algebra/total/hath_one.tung
        bring class/equal_to_is.tung
        bring class/order/hath_at_most.tung
        bring class/order/order_partial.tung
        bring type/integer.tung
        bring type/two.tung
        bring is.tung
        let own: ((one @ℤ) ≤ one) = yea ≔ one ≤_reflect
        """,
    rejectContaining "an empty vector hath no head" "cannot unify" $
      compileWith library "vector_test.tung" "bring type/vector.tung m let bad: ℤ ≔ m~empty m~head",
    rejectContaining "a lax identity maketh no partial order" "cannot unify" $
      compileWith
        library
        "partial_order_test.tung"
        """
        bring class/hath_equal.tung
        bring class/order/hath_at_most.tung
        bring class/order/order_partial.tung
        bring type/two.tung
        bring is.tung
        type rank: * { lesser: rank, greater: rank }
        bizen: rank hath_≍ { let ≍ ≔ {_, _ ^ yea} }
        bizen: rank order_partial {
          let ≤ ≔ {_, _ ^ yea}
          let ≤_reflect ≔ {_ ^ reflect}
          let ≤_antisymmetry ≔ {_, _ ^ reflect}
          let ≤_transit ≔ {_, _, _ ^ reflect}
          let ≤_= ≔ {_, _, _, _ ^ reflect}
        }
        """,
    -- `𝟚` with each value its own reciprocal is the two-element field; a
    -- reciprocal that undoeth no multiplying is no division ring, nor is one
    -- that giveth `zero` other than `zero`.
    accepts "𝟚 is a division ring and a field" $
      compileWith library "field_test.tung" (twoField "[a:] ≔ a"),
    rejectContaining "a lax reciprocal maketh no division ring" "cannot unify" $
      compileWith library "ring_division_test.tung" (twoField "[_:] ≔ nay"),
    rejectContaining "the reciprocal of zero must be zero" "cannot unify" $
      compileWith library "ring_division_test.tung" (twoField "[_:] ≔ yea"),
    -- `zero` alone is an ideal of `ℤ`; a part without `zero` is none.
    accepts "zero alone is an ideal of the integers" $
      compileWith library "ideal_test.tung" (integerIdeal "let zeros: {a: ℤ ^ a = +0} ideal ≔ ideal_zero"),
    rejectContaining "a part without zero is no ideal" "cannot unify" $
      compileWith library "ideal_test.tung" (integerIdeal "let ones: {a: ℤ ^ a = +1} ideal ≔ reflect ideal_of sorry sorry sorry sorry"),
    -- the identity keepeth sums and products, so its kernel is an ideal; a
    -- shift keepeth no sum.
    accepts "the kernel of a ring homomorphism is an ideal" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "{a ^ a}" ++ "let ideal_kernel: (f kernel) ideal ≔ f kernel_ideal "),
    rejectContaining "a shift is no ring homomorphism" "cannot unify" $
      compileWith library "ring_homomorphism_test.tung" (integerHomomorphism "_ + +1"),
    -- a box keepeth identity and composition, and taking identity is
    -- natural; a pair whose map swappeth its sides keepeth no identity.
    accepts "a box is a functor with a natural identity" $
      compileWith
        library
        "functor_test.tung"
        ( functorPrelude
            ++ """
               type box: [α: *; *] { wrap: [α; α box] }
               bizen: → ⇒ → box {
                 let map: [f:; b:] ≔ match b { a wrap ^ (a f) wrap }
                 let identity_map: [@α: *] ≔ {c: α box ^ match c { a wrap ^ reflect }} extend
                 let ▷_map: [@α: *; @β: *; @γ: *; _:; _:] ≔ {c: α box ^ match c { a wrap ^ reflect }} extend
               }
               let same: ((identity @→): [@α: *; (α box) → (α box)]) ⇛ @→ @→ ≔ identity_⇛ @→ @→
               """
        ),
    accepts "a functor on types is a functor of the category of functions" $
      compileWith
        library
        "functor_test.tung"
        ( functorPrelude
            ++ """
               bring type/optional.tung
               let same: ((identity @→): [@α: *; (α optional) → (α optional)]) ⇛ @→ @→ ≔ identity_⇛ @→ @→
               """
        ),
    -- an isomorphism is undone on both sides; a pair's swap is one, and a
    -- map undone on one side only is none.
    accepts "isomorphisms turn around and compose" $
      categoryTest
        "class/algebra/partial/category/isomorphism.tung"
        """
        let swapped: [@α: *; @β: *; (α ∧ β) ≅ (β ∧ α) @→]
          ≔ swap isomorphism_of swap ({p: α ∧ β ^ match p { _ ⸴ _ ^ reflect }} extend)
            ({p: β ∧ α ^ match p { _ ⸴ _ ^ reflect }} extend)
        let twice: (ℤ ∧ 𝟚) ≅ (ℤ ∧ 𝟚) @→ ≔ swapped ≅_transit (swapped ≅_symmetry)
        """,
    rejectContaining "a map undone on one side only is no isomorphism" "cannot unify" $
      categoryTest "class/algebra/partial/category/isomorphism.tung" "let bad: 𝟚 ≅ 𝟙 @→ ≔ {_ ^ only} isomorphism_of {_ ^ yea} reflect reflect",
    -- currying is an adjunction whose transpose curryeth; a counit that
    -- forgetteth the paired value breaketh a triangle.
    normalisesTo
      "the currying adjunction's transpose curryeth"
      (categoryTest "class/algebra/partial/category/adjunction.tung bring class/algebra/partial/category/function.tung" "let answer: ℤ ≔ +3 (∧_⊣_→ transpose₀ {p ^ match p { r ⸴ a ^ (r · +10) + a }}) +1")
      "answer"
      "+13",
    rejectContaining "a counit that forgetteth its pair is no adjunction" "cannot unify" $
      categoryTest
        "class/algebra/partial/category/adjunction.tung"
        """
        let bad: (𝟚 ∧) ⊣ (𝟚 →) @→ @→
          ≔ {a ^ {r ^ r ⸴ a}} (adjunction_of @→ @→ @(𝟚 ∧) @(𝟚 →)) {_ ⸴ f ^ yea f}
            {@α, @β, f ^ reflect} {
              @α, @β, f ^ {p: 𝟚 ∧ (𝟚 → α) ^ match p { _ ⸴ _ ^ reflect }} extend
            } {@α ^ {p: 𝟚 ∧ α ^ match p { _ ⸴ _ ^ reflect }} extend} {
              @β ^ {f: 𝟚 → β ^ reflect} extend
            }
        """,
    -- each triangle's bare `identity` taketh its own category, even when the
    -- back triangle followeth the forth.
    accepts "an adjunction's triangles infer their identities" $
      categoryTest
        "class/algebra/partial/category/functor.tung"
        """
        type adjoint: [@➝₀: [*; *; *]; @➝₁: [*; *; *]; φ: [*; *]; χ: [*; *];
          @category₀: ➝₀ category; @category₁: ➝₁ category; @forth: ➝₀ ⇒ ➝₁ φ;
          @back: ➝₁ ⇒ ➝₀ χ; *] {
            adjoint_of: [unit: [@α: *; α ➝₀ ((α φ) χ)];
              counit: [@β: *; ((β χ) φ) ➝₁ β];
              triangle_forth: [@α: *;
                (((unit @α) (functor~map @➝₀ @➝₁ @φ)) (▷ @➝₁) (counit @(α φ))) = identity];
              triangle_back: [@β: *;
                ((unit @(β χ)) (▷ @➝₀) ((counit @β) (functor~map @➝₁ @➝₀ @χ))) = identity];
              φ adjoint χ @➝₀ @➝₁]
          }
        """,
    -- the dual of functions composeth the other way round.
    normalisesTo "dual morphisms compose the other way round" (categoryTest "class/algebra/partial/category/dual.tung" (dualSource "let answer: ℤ ≔ " "")) "answer" "+3",
    rejectContaining "a dual morphism doth not compose forwards" "cannot unify +3 with +4" $
      categoryTest "class/algebra/partial/category/dual.tung" (dualSource "let bad: (" ") = +4 ≔ reflect"),
    -- a composite of functors mappeth inside both, and a functor search that
    -- faileth still faileth with the composite in scope.
    normalisesTo
      "a composite of functors mappeth inside both"
      (categoryTest "type/composite.tung" "let answer: (ℤ optional) optional ≔ ((((+1 some) some) wrap: ℤ (optional ⨾ optional)) map {a ^ a + +1}) unwrap")
      "answer"
      "(+2 some) some",
    rejectContaining "a composite leaveth a failed functor search failing" "no bizen of class" $
      categoryTest "type/composite.tung" "type box: [α: *; *] { box_of: [α; α box] } let bad: [ℤ box; ℤ box] ≔ {b ^ (map @box b {a: ℤ ^ a})}",
    rejectContaining "a map that swappeth sides keepeth no identity" "cannot unify" $
      compileWith
        library
        "functor_test.tung"
        ( functorPrelude
            ++ """
               type pair: [α: *; *] { both: [α; α; α pair] }
               bizen: → ⇒ → pair {
                 let map: [f:; p:] ≔ match p { a both b ^ (b f) both (a f) }
                 let identity_map: [@α: *] ≔ {c: α pair ^ match c { a both b ^ reflect }} extend
                 let ▷_map: [@α: *; @β: *; @γ: *; _:; _:] ≔ {c: α pair ^ match c { a both b ^ reflect }} extend
               }
               """
        ),
    -- a bifunctor on types is a bifunctor of the category of functions; a
    -- bimap that turneth a flag over keepeth no identity.
    normalisesTo
      "a bifunctor on types is a bifunctor of functions"
      (categoryTest bifunctorPath "let answer: ℤ ∧ ℤ ≔ (+1 ⸴ +2) ({a ^ a + +1} (category_bifunctor~bimap @→ @→ @→ @∧) {b ^ b · +3})")
      "answer"
      "+2 ⸴ +6",
    rejectContaining "a bimap that turneth a flag over keepeth no identity" "cannot unify" $
      categoryTest
        bifunctorPath
        """
        type flag: [α: *; β: *; *] { flag_of: [𝟚; α flag β] }
        bizen: → category_bifunctor~bifunctor → → flag {
          let bimap: [_:; _:; c:] ≔ match c { yea flag_of ^ nay flag_of, nay flag_of ^ yea flag_of }
          let bimap_identity: [@α₀: *; @α₁: *] ≔ {c: α₀ flag α₁ ^ match c { _ flag_of ^ reflect }} extend
          let bimap_▷: [@α₀: *; @α₁: *; @β₀: *; @β₁: *; @γ₀: *; @γ₁: *; _:; _:; _:; _:] ≔ {c: α₀ flag α₁ ^ match c { _ flag_of ^ reflect }} extend
        }
        """,
    -- contravariant functors and profunctors on types bridge to `→ dual`,
    -- and `contramap` composeth arrows backwards.
    accepts "contravariant functors and profunctors reach categorical laws on dual functions" $
      categoryTest
        "class/algebra/partial/category/dual.tung"
        """
        bring class/algebra/partial/category/functor.tung category_functor
        bring class/algebra/partial/category/bifunctor.tung category_bifunctor
        bring class/algebra/partial/category/yoneda.tung
        bring class/functor/contravariant.tung
        bring class/functor/profunctor.tung
        let mapped: (+2 ({n: ℤ ^ +2 ≤ n} (({n: ℤ ^ n + +1} dual~wrap) (category_functor~map @(→ dual) @→ @(𝟚 ←))))) = yea ≔ reflect
        let yoneda_back: (({n: ℤ ^ +2 ≤ n} (lift @(→ dual) @(𝟚 ←))) unlift) = {n: ℤ ^ +2 ≤ n} ≔ {n: ℤ ^ +2 ≤ n} (unlift_lift @(→ dual) @(𝟚 ←))
        let bimapped: (+2 ({n: ℤ ^ n + +4} (({n: ℤ ^ n + +1} dual~wrap) (category_bifunctor~bimap @(→ dual) @→ @→ @→) {n: ℤ ^ n · +3}))) = +21 ≔ reflect
        """,
    accepts "universal_co and unique_co witness dual universal morphisms" $
      categoryTest
        "class/algebra/partial/category/universal.tung"
        """
        bring class/algebra/partial/category/dual.tung
        bring class/algebra/partial/category/isomorphism.tung
        bring type/bare.tung
        let bare_universal: (bare~unwrap @ℤ) (universal_co @→ @→ @bare)
          ≔ {@β, f ^ {b: β ^ (b bare~wrap) (f dual~unwrap)} dual~wrap}
            (universal_of @(→ dual) @(→ dual) @bare)
            {@β, f ^ (dual~wrap leibnitz ({a: β bare ^ match a { _ bare~wrap ^ reflect }} extend)) transit (f dual~wrap_unwrap)}
            {@β, f, g, factoring ^ ((g dual~wrap_unwrap) symmetry) transit (dual~wrap leibnitz ({b: β ^ {e: ℤ (→ dual) (β bare) ^ (b bare~wrap) (e dual~unwrap)} leibnitz factoring} extend))}
        let bare_iso: ℤ ≅ ℤ @→
          ≔ (bare~unwrap @ℤ) (unique_co @→ @→ @bare) (bare~unwrap @ℤ) bare_universal bare_universal
        """,
    rejectContaining "a constant map is not dual universal for bare" "cannot unify" $
      categoryTest
        "class/algebra/partial/category/universal.tung"
        """
        bring class/algebra/partial/category/dual.tung
        bring type/bare.tung
        let bad: ({_: ℤ bare ^ +0}: (ℤ bare) → ℤ) (universal_co @→ @→ @bare)
          ≔ {@β, f ^ {b: β ^ (b bare~wrap) (f dual~unwrap)} dual~wrap}
            (universal_of @(→ dual) @(→ dual) @bare)
            {@β, f ^ reflect}
            {@β, f, g, factoring ^ sorry}
        """,
    rejectContaining "contramap doth not compose arrows forwards" "cannot unify +3 with +4" $
      categoryTest
        "class/functor/contravariant.tung"
        """
        let bad: (+1 (<{contramap @(ℤ ←), {n: ℤ ^ n}, {n: ℤ ^ n + +1}, {n: ℤ ^ n · +2}})) = (+1 (contramap @(ℤ ←) {n: ℤ ^ n} ({n: ℤ ^ n + +1} (▷ @→) {n: ℤ ^ n · +2}))) ≔ reflect
        """
  ]
  where
    bifunctorPath = "class/algebra/partial/category/bifunctor.tung category_bifunctor"
    categoryTest path source =
      compileWith
        library
        "category_test.tung"
        ( "bring often.tung bring class/algebra/partial/category.tung bring class/algebra/partial/semigroupoid.tung bring combinator.tung bring is.tung bring type/and.tung bring type/integer.tung bring type/one.tung bring type/optional.tung bring type/two.tung bring "
            ++ path
            ++ "\n"
            ++ source
        )
    dualSource before after =
      "let f: [ℤ; ℤ] ≔ {a ^ a + +1} let g: [ℤ; ℤ] ≔ {a ^ a · +2} "
        ++ before
        ++ "+1 ((((f wrap: ℤ (→ dual) ℤ) ▷ (g wrap: ℤ (→ dual) ℤ)) unwrap): [ℤ; ℤ])"
        ++ after
    euclideanTest source =
      compileWith
        library
        "euclidean_test.tung"
        ( """
          bring class/algebra/total/euclidean.tung
          bring class/algebra/total/hath_divide_leftover.tung
          bring type/and.tung
          bring type/integer.tung
          bring is.tung

          """
            ++ source
        )
    functorPrelude =
      """
      bring class/algebra/partial/category.tung
      bring class/algebra/partial/category/functor.tung
      bring class/algebra/partial/category/natural.tung
      bring combinator.tung
      bring is.tung

      """
    integerHomomorphism function =
      "bring often.tung bring ideal.tung bring ring_homomorphism.tung bring is.tung "
        ++ ("let map: [ℤ; ℤ] ≔ " ++ function ++ "\n")
        ++ "let f: ℤ homomorphic ℤ ≔ map homomorphic_of {_, _ ^ reflect} {_, _ ^ reflect} "
    integerIdeal declaration = "bring often.tung bring ideal.tung bring is.tung " ++ declaration
    twoField reciprocal = "bizen: 𝟚 hath_/ { let /: " ++ reciprocal ++ " }\n" ++ twoFieldLaws
    twoFieldLaws =
      """
      bring class/algebra/total/ring_division.tung
      bring class/algebra/total/field.tung
      bring class/algebra/total/hath_reciprocate.tung
      bring type/two.tung
      bring is.tung
      bizen: 𝟚 ring_division {
        let one_not_zero: [equal:] ≔ match equal {}
        let zero_/ ≔ reflect
        let ·_/: [a:; nonzero:] ≔ match a {
          yea ^ reflect,
          nay ^ match reflect nonzero {}
        }
        let /_·: [a:; nonzero:] ≔ match a {
          yea ^ reflect,
          nay ^ match reflect nonzero {}
        }
      }
      bizen: 𝟚 field {
        let ·_commute: [a:; b:] ≔ match a, b {
          yea, yea ^ reflect,
          yea, nay ^ reflect,
          nay, yea ^ reflect,
          nay, nay ^ reflect
        }
      }
      """

accessibleCases :: Library -> [Test]
accessibleCases library =
  [normalisesTo "well-founded recursion computeth its step" (compileWith library "accessible_test.tung" source) "answer" "4"]
  where
    source =
      """
      bring type/accessible.tung
      bring type/zero.tung
      let never: [_: ℕ; _: ℕ; *] ≔ 𝟘
      let founded: ℕ wellfounded never ≔ {x ^ {y, impossible ^ impossible ({}: [𝟘; ℕ accessible never y])} access}
      let answer: ℕ ≔ founded wellfounded_recur {x, _ ^ x next} 3
      """

-- the list theorems are proved; false or ill-founded statements beside them
-- must be rejected for the stated reason, without `sorry`.
soundnessCases :: Library -> [Test]
soundnessCases library =
  [ normalisesTo
      "a closed instance of a proved theorem computeth to reflect"
      ( compile
          """
          let closed: ((1 ‥ (2 ‥ empty)) reverse $ reverse) = (1 ‥ (2 ‥ empty)) ≔ (1 ‥ (2 ‥ empty)) reverse_reverse
          let direct: ((1 ‥ (2 ‥ empty)) reverse $ reverse) = (1 ‥ (2 ‥ empty)) ≔ reflect
          """
      )
      "closed"
      "direct",
    rejectContaining "a list is not its own double" "cannot unify" $
      compile "let bad: [l: ℕ list; (l · l) = l] ≔ reflect",
    rejectContaining "appending is not commutative" "cannot unify" $
      compile "let bad: [a: ℕ list; b: ℕ list; (a · b) = (b · a)] ≔ match a { empty ^ (b ·_empty) symmetry, first ‥ leftover ^ (first ‥) leibnitz (leftover bad b) }",
    rejectContaining "distinct lists are not same" "cannot unify 1 with 2" $
      compile "let bad: (1 ‥ empty) = (2 ‥ empty) ≔ reflect",
    rejectContaining "reversing is not the identity" "cannot unify" $
      compile "let bad: [l: ℕ list; (l reverse) = l] ≔ match l { empty ^ reflect, first ‥ leftover ^ (first ‥) leibnitz (leftover bad) }",
    rejectContaining "recursion on the same list cannot prove the empty type" "a recursive call must pass a direct child" $
      compile "let bad: [l: ℕ list; 𝟘] ≔ l bad",
    rejectContaining "recursion on a larger list cannot prove the empty type" "a recursive call must pass a direct child" $
      compile "let bad: [l: ℕ list; 𝟘] ≔ (0 ‥ l) bad",
    rejectContaining "a partial match proveth nothing" "the match is not exhaustive: missing ‥" $
      compile "let bad: [l: ℕ list; l = empty] ≔ match l { empty ^ reflect }",
    rejectContaining "an empty function needeth an impossible input" "the match is not exhaustive" $
      compile "let bad: [(1 ‥ empty) = (1 ‥ empty); 𝟘] ≔ {}",
    rejectContaining "pointwise same functions are not provably same" "cannot unify" $
      compile "let bad: [f: [ℕ; ℕ]; g: [ℕ; ℕ]; [n: ℕ; (n f) = (n g)]; f = g] ≔ {_ ^ reflect}",
    rejectContaining "a list of one type is not a list of another" "cannot unify ℕ with" $
      compile "let bad: [ℕ list; 𝟚 list] ≔ {l ^ l}",
    rejectContaining "a host binding cannot inhabit an empty type" "requireth a different type" $
      compileAs "soundness_host.tung" "type void: * {} let bad: void ≔ 'add_natural' foreign",
    -- a wrong model proveth `(a e 0) = 0` by induction, and carrying that to a
    -- literal computeth `1 = 0`; only the tested library model is trusted.
    rejectContaining "a program cannot trust its own model of a host operation" "belongeth to type/natural.tung" $
      compileWith
        library
        "soundness_model.tung"
        """
        bring is.tung
        bring type/zero.tung
        let e: [ℕ; ℕ; ℕ] ≔ 'add_natural' foreign { 0, _ ^ 0, _ next, _ ^ 0 }
        let always: [a: ℕ; (a e 0) = 0] ≔ match a { 0 ^ reflect, _ next ^ reflect }
        let claim: [ℕ; *] ≔ {x ^ (x e 0) = 0}
        let move: [n: ℕ; p: n = 1; 1 claim] ≔ p rewrite @ℕ @n @1 @claim (n always)
        let one_zero: [1 = 0; 𝟘] ≔ {}
        let bad: 𝟘 ≔ (1 move reflect) one_zero
        """
  ]
  where
    compile source =
      compileWith library "soundness_test.tung" $
        unlines
          [ "bring is.tung",
            "bring class/algebra/total/hath_multiply.tung",
            "bring type/list.tung",
            "bring type/list_theorem.tung",
            "bring type/natural.tung",
            "bring type/two.tung",
            "bring type/zero.tung"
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

noUmbrellaDependencyCase :: [(FilePath, String)] -> Test
noUmbrellaDependencyCase files = listToMaybe . catMaybes <$> traverse checkModule files
  where
    checkModule (_, "often.tung") = pure Nothing
    checkModule (path, _) = do
      source <- readFile path
      pure $ case Source.parseSource source of
        Left message -> Just ("parse " ++ path ++ ": " ++ message)
        Right declarations
          | "often.tung" `elem` concatMap importedPaths declarations -> Just (path ++ " imports the ground umbrella")
          | otherwise -> Nothing

groundEffectExportsCase :: Map.Map String String -> Test
groundEffectExportsCase =
  typeOkWith
    "ground effect exports"
    ( "bring often.tung "
        ++ "let echo:𝟙 effect ≔ read bind { _ ^ >{then, 'a' write_line, random, 0 sleep, only pure} } "
        ++ "let task:(ℤ task) effect ≔ (+1 pure) fork"
    )

systemExplicitCase :: Map.Map String String -> Test
systemExplicitCase = typeErrWith "ground doth not export system effects" "bring often.tung let args ≔ arguments"

runnerEffectsCase :: Map.Map String String -> Test
runnerEffectsCase imports =
  expectEq "runner effects" "type ok" (Harness.checkSource True source imports)
  where
    source =
      "bring often.tung bring effect/clock.tung bring effect/process.tung bring effect/system.tung bring web/server.tung bring type/list.tung bring type/optional.tung "
        ++ "let route:[_: _request; _response effect] ≔ 'ok' ok $ pure "
        ++ "let main:𝟙 effect ≔ >{then, arguments, 'TUNG_SETTING' environment, unix_time, 'true' process~run empty, 8080 serve route $ void}"

primitiveCatalogueCase :: Map.Map String String -> Test
primitiveCatalogueCase imports = pure $ case traverse Source.parseSource (Map.elems imports) of
  Left message -> Just ("primitive catalogue parse: " ++ message)
  Right programs ->
    let declarations = concat programs
        declaredForeigns = Set.fromList (concatMap foreignNames declarations)
        catalogueForeigns = Set.fromList [hostName | HostBinding {hostName} <- hostBindings]
     in if Set.size catalogueForeigns /= length hostBindings
          then Just "host catalogue repeateth a key"
          else
            if catalogueForeigns /= declaredForeigns
              then Just "host catalogue and foreign declarations differ"
              else
                -- the evaluator performeth an argumentless binding as an effect.
                if any (argumentless . hostSignature) hostBindings
                  then Just "host catalogue containeth an argumentless binding that is not an effect"
                  else Nothing
  where
    argumentless HostSignature {hostArguments, hostResult} = null hostArguments && not (isEffect hostResult)
    isEffect (HostApp "effect" _) = True
    isEffect _ = False
    foreignNames = \case
      Source.ShownDeclaration declaration -> foreignNames declaration
      Source.HostDeclaration {Source.hostKey} -> [hostKey]
      _ -> []

oneDataTypeCase :: [FilePath] -> Test
oneDataTypeCase paths = listToMaybe . catMaybes <$> traverse checkModule paths
  where
    checkModule path = do
      source <- readFile path
      pure $ case Source.parseSource source of
        Left message -> Just ("parse " ++ path ++ ": " ++ message)
        Right declarations ->
          let count = length [() | declaration <- declarations, isDataDecl declaration]
           in if count <= 1 then Nothing else Just (path ++ " owneth " ++ show count ++ " data types")

importedPaths :: Source.Declaration -> [String]
importedPaths (Source.ImportDeclaration path _) = [path]
importedPaths (Source.ShownDeclaration declaration) = importedPaths declaration
importedPaths _ = []

isDataDecl :: Source.Declaration -> Bool
isDataDecl Source.InductiveDeclaration {} = True
isDataDecl (Source.ShownDeclaration declaration) = isDataDecl declaration
isDataDecl _ = False

classLayoutCase :: [(FilePath, String)] -> Test
classLayoutCase files = listToMaybe . catMaybes <$> traverse checkModule files
  where
    checkModule (path, name) = do
      source <- readFile path
      pure $ case Source.parseSource source of
        Left message -> Just ("parse " ++ path ++ ": " ++ message)
        Right declarations -> checkClasses path name (concatMap classNames declarations)
    -- a module below `class/` declareth at most one class, named as its file;
    -- one with none holdeth theory over a neighbouring class.
    checkClasses path name names
      | classPrefix `isPrefixOf` name = case names of
          [] -> Nothing
          [name] | asciiName name == takeBaseName path -> Nothing
          [name] -> Just (path ++ " defineth class '" ++ name ++ "'")
          _ -> Just (path ++ " owneth " ++ show (length names) ++ " classes")
      | null names = Nothing
      | otherwise = Just (path ++ " defineth a class outside the class directory")
    classPrefix = "class/"
    -- module paths keep the documented ascii spellings of symbolic terms.
    asciiName = concatMap (\character -> maybe [character] id (lookup character spellings))
    spellings = [('+', "add"), ('-', "negate"), ('/', "reciprocate"), ('÷', "divide"), ('%', "divide_leftover"), ('·', "multiply"), ('≤', "at_most"), ('≍', "equal"), ('=', "is"), ('∋', "contain"), ('⇒', "functor"), ('‖', "norm")]

classNames :: Source.Declaration -> [String]
classNames (Source.ClassDeclaration name _ _) = [name]
classNames (Source.ShownDeclaration declaration) = classNames declaration
classNames _ = []
