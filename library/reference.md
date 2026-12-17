# library design guide

audience: agents and library authors. purpose: the standard library's design
boundaries and their comparison with purescript and mathlib. the
[language document](../tongue/language.md) owneth imports and manifests.

## library surface

`often.tung` re-publisheth common modules; it is an ordinary import, not a
prelude. each public class liveth below `class/`, in a file named by the ascii
spelling of its class name. a file there without a class holdeth theory over
the classes beside it, as `class/algebra/partial/category/` doth.

- partial and total order are separate. lower and upper semilattices stand
  alone; a lattice requireth both and swallowing.
- naturals and integers provide exact euclidean division. dividing by zero
  giveth the quotient zero and the dividend as leftover, as lean's
  `n / 0 = 0` and `n % 0 = n`. floats expose IEEE operations
  without claiming exact field or total-order laws.
- `type/rational.tung` keepeth `ℚ` as a signed numerator and a denominator step
  in lowest terms, certified by unit evidence that their greatest common divisor
  is `1`. `ratio` reduceth by `greatest_common_divisor`, coprime divisibility
  (`euclid`) maketh equal cross-products identical (`cross_=`), and `ℚ`
  inhabiteth `≍_to_=`, `order_total`, `ring`, `ring_division`, `field`,
  `hath_‖ ℚ`, and `hath_to` from `ℕ` and `ℤ` and to `ℤ optional` and
  `string`, beside `floor`, `unit`, and `≤_by_margin`.
- `type/real_sequence.tung` and `type/real.tung` keep `ℝ` in `*` as bishop-style
  regular cauchy sequences of rationals with modulus `(m unit) + (n unit)`,
  certified by unit evidence so `sequence_=` lifteth pointwise rational identity
  through `extend`. a dedekind cut over `[ℚ, *]` would rise a world and could
  not state completeness at one level. `ℝ` inhabiteth `hath_+`, `hath_zero`,
  `hath_-`, `hath_·`, `hath_one`, `hath_‖ ℝ`, and `lattice_distributive` in `=`,
  while `type/real.tung` stateth constructive order `at_most`, equivalence `≈`,
  tight order `below`, and tight apartness `apart`, with the ring and field laws
  up to `≈` (`reciprocate`, `divide`, `·_reciprocate_≈`), cotransitivity
  (`below_split`), tightness (`apart_tight`), the archimedean bound
  (`archimedean`), and cauchy completeness (`cauchy`, `limit`,
  `limit_converge`). `(ℝ complex)` gaineth `+`, `zero`, `-`, `·`, `one`, and
  squared norm `‖` from those bizens without claiming unguarded division.
- `type/real_quotient.tung` giveth the real line for proofs, `ℝ quotient ≈`:
  `+` and `·` are lifted by `map₂` and `-` by `map`, each through its `≈`
  congruence, and `inside_+` and `inside_·` hold by `reflect`. each ring law
  that `type/real.tung` proveth up to `≈` holdeth there in `=`, through
  `induction_path` and `path_to_=`, so `ℝ quotient ≈` inhabiteth `ring`, and
  `·_commute` holdeth. it hath no `ring_division`, whose `/` is total and whose
  `zero_/` would decide whether a real is zero. its order is lifted through
  `truth`: `at_most` is a proposition already, while `below` and `apart` are
  truncated, as what showeth them is a step. `reciprocate` taketh a proof that a
  real is `apart` from `zero`; a real hath one inverse at most, so it is
  found from any witness the truncation hideth. no order bizen is given.
  `approximate` doth not respect `≈`, so the sequences stay for computing and
  nothing printeth a quotient real.
- `powerset` is a characteristic function `[α, 𝟚]`; its pointwise `·` is
  intersection, and `upper` giveth union. `set` and `table` are finite,
  list-backed collections ([sets](#sets)).
- `tree` is a finite table kept as a weight-balanced search tree, needing only
  a total order on keys. logarithmic paths require ordered, balanced trees
  with correct stored weights: `empty`, `singleton`, `put`, and `rid` keep these
  invariants, while the public `node` constructor may break them. `entries`
  and `keys` follow stored order.
- `bifunctor` mappeth both sides of products and sums.
- `topology` openeth parts of a type. a part is a type-valued predicate
  `[α, *]`, not a `powerset`, because a join of a whole family of parts, stated
  by `among`, cannot always be computed. `subset`, `meet`, and `preimage`
  work on parts: lying under goeth through, a meet is the greatest part under
  both, and a preimage keepeth meets and lying under. `either_open` joineth
  two open parts as a family over `𝟚`. a function is `continuous` when the
  preimage of every open part is open; `identity` is continuous, and a
  continuous function after a continuous function is continuous by
  `▷_continuous`.
- `hath_distance` measureth a `distance` between values in a totally ordered
  additive monoid, with nonnegativity, `distance_self`, `distance_zero`,
  `distance_commute`, and `distance_triangle`. `hath_inner` giveth a module over a
  totally ordered field its `inner` product, with the real laws: swapping,
  linearity through `+_inner` and `∘_inner`, and positivity through
  `inner_nonnegative` and `inner_zero`. `ℚ` is a distance space by the norm of
  a difference and an inner product space over itself by `·`. `banach` addeth a
  norm and completeness: every regular cauchy sequence, whose terms `m` and `n`
  lie within `(m unit) + (n unit)`, hath a `limit` that the `n`-th term lieth
  within `n unit` of. `hilbert` is a banach space whose norm squared is a
  value's inner product with itself. the scalar or measure type is an `out`
  parameter, so search findeth it from the space. every class here wanteth a
  decidable order, which the reals lack, so `banach` and `hilbert` have no
  instance yet.
- openness is a type, not a proof-irrelevant claim, so two proofs that a
  part is open may differ. the inner of a part, the join of every open part
  under it, is not stated: that family is indexed by parts, one universe above
  the parts that `join_open` joineth, and universes are predicative.
- functions from `ρ` are the reader `(ρ →)`, a functor, applicative, and
  monad; functions into `ρ` are `(ρ ←)`, a `contravariant` functor whose
  `contramap` precomposeth. a function type is no application, so search
  cannot find `φ` from it: write `map @(ρ →)`.
- `monad` stateth `bind_bind`, binding's associativity, beside its unit laws.
  `type/kleisli.tung` wrappeth `[α, β φ]` as `α (φ kleisli) β`, a category for
  any monad: `▷` bindeth and `pure` is `identity`.
- [`type/dual.tung`](type/dual.tung) wrappeth `β ➝ α` as `α (➝ dual) β`, the
  dual category, which composeth the other way round. it is a semigroupoid,
  category, and groupoid when `➝` is, and every functor is a functor between
  the duals of its categories. its operations take morphisms apart by
  `unwrap`, not by matching, so they compute on morphisms not yet known to be
  wrapped, and `wrap_unwrap` closeth the laws. `≅_unwrap` turneth an
  isomorphism of the dual into one of `➝`.
- [`type/composite.tung`](type/composite.tung) wrappeth `(α φ) χ` as
  `α (φ ⨾ χ)`, `φ` then `χ` in the order they apply, a functor when both are, so the category laws
  reach it through the generic `→ ⇒ → φ` bizen; `wrap_≅` showeth the wrap an
  isomorphism of types.
- [`class/algebra/partial/category/functor.tung`](class/algebra/partial/category/functor.tung)
  nameth category theory's parts by arrows: a category's morphisms are `➝`,
  a functor is `⇒`, and a natural transformation `⇛`. two categories are
  `➝₀` and `➝₁`, never two kinds of arrow. `➝₀ ⇒ ➝₁ φ` is a functor from
  `➝₀` to `➝₁` on types: `φ` mappeth objects and `map` morphisms,
  keeping `identity` (`map_identity`) and `▷` (`map_▷`). the two categories
  are named requirements of `⇒`, not parents, so a header requireth
  `➝₀ category` and `➝₁ category` before a functor between them, and every
  functor there shareth those dictionaries: the laws of `φ` and `χ` join, as
  an adjunction's transposes need.
  `functor` is the case where both are functions: `class/functor.tung`
  giveth every `φ functor` a `→ ⇒ → φ` bizen, its laws by `extend`, so the
  category laws reach every functor on types. `a ⇛ @➝₀` stateth that a
  family of morphisms `[@α: *, (α φ) ➝₁ (α χ)]` is natural; `identity_⇛` and
  `▷_⇛` show that identities are natural and naturality composeth. the source
  category appeareth only in the functors' requirements, so it is given with
  `@`; at concrete types the target category and the functors may need it
  too, as `identity_⇛ @→ @→`.
- `class/algebra/partial/category/` holdeth category theory past the class
  `category`, beside `functor.tung`: `universal.tung`, `limit.tung`,
  `adjunction.tung`, and `kan.tung` declare no class but state
  universal properties over the functors of `functor.tung` as types whose one
  constructor carrieth the factoring, its law, and its uniqueness. a dual
  taketh the suffix `_co`, as `yoneda_co` doth. `limit_co` and `kan_co` live
  in `limit.tung` and `kan.tung`, as they are no types of their own but
  `limit` and `kan` over the duals of `type/dual.tung`, so a colimit's cocone
  and a left kan extension's transformation are written wrapped, and
  `unique_co` is `unique` followed by `≅_unwrap`.
  `u universal @➝₀` is a universal morphism from `ξ` to `φ`, and `through`
  stateth a factoring; `p limit @➝₀` is a limit of the diagram `φ` whose
  `cone` is `p`, and `p limit_co @➝₀` a colimit whose cocone is `p`;
  `φ ⊣ χ @➝₀ @➝₁` is an adjunction by unit, counit, their naturality, and
  both triangle laws. `e kan` is a right kan extension of `φ` along `κ` and
  `u kan_co` a left one, so `kan` paireth with `limit`, a limit being a right
  kan extension along the functor to one object. `factor_self` showeth for
  universal morphisms and limits that a morphism through which the
  universal one factoreth itself is `identity`, and `unique` that two of them
  over one diagram or functor reach isomorphic objects.
  [`isomorphism.tung`](class/algebra/partial/category/isomorphism.tung) giveth
  `α ≅ β @➝`, a morphism `forth` and a morphism `back` that undo each other,
  with `≅_reflect`, `≅_symmetry`, `≅_transit`, and `≅_map`, by which a
  functor keepeth an isomorphism. the composite of two functors between
  arbitrary categories is the type function `{α ^ (α κ) γ}`, and `▷_⇒` in
  `functor.tung` is its dictionary, a value that a use passeth as an `@`
  argument, as `e ⇛ @_ @_ @_ @_ @▷_⇒` stateth naturality out of `κ`
  followed by `ρ` and `q limit @_ @_ @_ @_ @_ @▷_⇒` a limit of the diagram
  `δ` followed by `χ`; search findeth the two functors' dictionaries. a definition cannot be a bizen's subject: it
  unifieth with every type function, so a search that faileth would try it
  without end; and a wrap such as `⨾` cannot stand in for it, as `➝` hath no
  morphisms of a wrapped object. `adjunction.tung` showeth the adjunction's
  transposes `transpose₀` into `➝₀` and `transpose₁` into `➝₁`, their round
  trips, and `transpose₀_▷` and `transpose₁_▷`, from which `keep_limit`
  followeth: a limit `p` of `δ`, mapped by the functor back `χ`, is a limit
  of `δ` followed by `χ`, so a functor back keepeth limits. `unit` taketh an
  adjunction's unit, and `unit_universal` showeth each unit a universal
  morphism from its object to the functor back, factoring by `transpose₁`.
  the functors' dictionaries are `functor_forth` and `functor_back`, and
  the triangle laws `triangle_forth` and `triangle_back`.
  `transpose₀` is defined through `unit`, so the two agree without a match.
  [`function.tung`](class/algebra/partial/category/function.tung) stateth these for
  functions: `∧_⊣_→` is currying, pairing with `ρ` left adjoint to `(ρ →)`,
  whose `transpose₀` curryeth, and `→_keep_limit` followeth from
  `keep_limit`: functions from `ρ` keep every limit of types. every object of
  a category here is a type, so a diagram over two objects, and with it the
  pair as a product, hath no statement. a category or functor
  that search cannot determine from
  the arguments is given with `@`, as `(map @➝₀ @➝₁ @φ)`; an undetermined one
  may make checking run long rather than fail.
- `type/freer.tung` provideth `freer`, `bind`, `lift`, mapping, flattening, and
  folding. a request `ξ φ` nameth its answer type `ξ` and the program keepeth
  the continuation, so any `φ` serveth and every function stayeth total.
- `effect.tung` maketh `effect` a functor, applicative, and monad, so ordinary
  combinators such as `bind`, `then`, `traverse`, and `each` sequence
  actions. fallible operations return `optional` or `string ∨ α`; nothing
  throweth.
- `type/hade.tung` layereth state over any monad `φ` as a one-constructor
  wrapper with its own functor, applicative, and monad bizens, whose laws
  follow from `φ`'s. `type/bare.tung` is the monad that doth nothing, so
  `σ hade bare` is pure state and `σ hade effect` may perform effects. it
  showeth `hade`, `wrap`, `unwrap`, `get`, `put`, `tweak`, and `lift`; its
  `map`, `flat`, and `bind` are reached through the class bizens.
- `type/raise.tung`: `α raise` wrappeth one value of `α` in any universe at
  or above `α`'s, since universes are not cumulative. it showeth `raise`,
  `wrap`, and `unwrap`, and is the one library type with a written level,
  `[α: * @u, * @(u ⊔ v)]`: no field nameth `v`, so inference would drop it.
- `type/vector.tung`: `α vector n` is a list of exactly `n` values, so
  `head` and `tail` need no `optional`, `at` taketh an `n natural_below` from
  `type/natural_below.tung` (the numbers below `n`), and `zip` paireth two lists of one
  cardinality. the cardinality is an index after the value type, so `vector n` is
  no `[*, *]` application and hath no functor bizen; `map` is a plain function.
- `type/natural_division.tung`: `a ∣ b` when some `k` hath `a · k = b`, and
  `greatest_common_divisor` by euclid's division, with `greatest_common_divisor_∣` and
  `∣_greatest_common_divisor` as its defining laws. it counteth down `b` steps rather
  than recursion on a wellfounded relation, whose unfolding would carry a
  accessibility proof other than the recursive call's own. matching taketh
  apart a division's pair only once it is built, so its lemmas take that
  outcome and its equation as inputs. `∣_≤` boundeth a divisor
  of a number above zero, and `∣_decide` decideth `a ∣ b` by the leftover.
  `p prime` is `1 below p` with every divisor `1` or `p`. a search over a
  truth-valued test, not over `∣_decide`'s proofs, findeth `least_divisor`,
  with `least_divisor_∣`, `least_divisor_least`, and `least_divisor_prime`.
  euclid's theorem is `prime_above`, the least divisor of `n ! + 1`, which is
  prime and above `n` (`prime_above_prime`, `prime_above_above`, by `∣_!`).
  `euclid` is euclid's lemma: a prime dividing `a · b` divideth `a` or `b`. it
  divideth `p` by the leftover `r` of `a` and descendeth to `r` of `1`, so it
  needeth neither bézout nor the uniqueness of division. a fact that holdeth
  for some value is a function with laws, as `least_divisor`, since the
  library hath no dependent pair.
- `type/natural_sum.tung` showeth `n Σ f`, the sum of `f` at the numbers below
  `n` in any `monoid_+`, with `Σ_first`, `Σ_agree`, and, in a semiring, `Σ_+`
  and `Σ_·`. `gauss` stateth `((n next) Σ {i ^ i}) · 2 = n · (n next)`.
- `type/natural_binomial.tung` showeth `power` in any `monoid_·`, `!`, and
  `choose` by pascal's rule, with `choose_zero`, `choose_above`, and
  `choose_self`. `choose` taketh `n` apart first, so `n choose 0` is `1` by
  `choose_zero`, not by conversion. `binomial` is the binomial theorem over ℕ;
  a commutative semiring class would carry it further.
- `type/natural_below.tung` showeth `pigeonhole`: no `f` from
  `(n next) natural_below` to `n natural_below` is injective. it is proved for
  functions on numbers, the last number's value taking the place of whichever number
  went to the greatest place, and `clamp` carrieth it to `natural_below`.
- `diagonal.tung` stateth lawvere's fixed point theorem pointwise: when `a f`
  is `f diagonal g`, `a (a f)` is a fixed point of `g`. `cantor` followeth
  with `∁` on `𝟚`, which hath no fixed point: no `a f` is the diagonal subset.
- `effect/fallible.tung` layereth failure over `effect` alone and proveth its
  laws from the [effect assumptions](#assumptions).
- `yoneda.tung` stateth the yoneda lemma for a functor on types: `lift` and
  `unlift` convert between `α φ` and `φ yoneda α`, the transformations from
  functions out of `α`. `unlift_lift` followeth from `map_identity`, and
  `lift_natural`, that a lift is natural, from `map_map`; `lift_unlift`
  needeth the transformation's `natural` proof and stateth one equation of
  transformations, by `extend` and `extend_implicit`.
- `yoneda_co.tung` is the dual: `φ yoneda_co α` keepeth a hidden `β φ` beside a
  function `[β, α]`, a functor for any `φ` whose mapping composeth the
  function. `unlift` needeth `φ functor`; `unlift_lift` holdeth, and the other
  round trip only after `unlift`, since it keepeth its hidden value, not a
  quotient of it.
- `type/accessible.tung` provideth well-founded recursion, and
  `wellfounded_recur_by` lifteth it through a computed measure with an
  explicit dependent motive and a decrease proof per call. `type/natural.tung`
  showeth `below`, the strict order as a relation, with `below_wellfounded`;
  `type/list_theorem.tung` showeth `‥_cardinality` and `‥_cardinality_below`,
  since `cardinality` is a left fold and a tail's size is not below its list's
  by conversion alone. the
  [language document](../tongue/language.md#local-blocks-and-recursion) giveth
  the call notation.

## algebra

`class/algebra/total/` holdeth two families. each parent is required, so
`monoid_·` requireth `semigroup_·` and `hath_one`.

- the additive family is `semigroup_+`, `monoid_+` with `zero`, and `group_+`
  with negation `-` from `hath_-` (laws `+_-` and `-_+`). the multiplicative
  family is `semigroup_·`, `monoid_·` with `one`, and `group_·` with inverse
  `/` from `hath_/` (laws `·_/` and `/_·`). `hath_-` and `hath_/` each hold
  one unary inverse and no binary form.
- binary forms are named for what they do, left to right: `b -+ a` negateth
  `b` then addeth `a`, so it is `a` less `b`, and `b /· a` reciprocateth `b` then
  multiplieth by `a`. both are plain functions beside their classes, `-+` in
  `hath_negate.tung` and `/·` in `hath_reciprocate.tung`, so no type defineth
  them, and `-+_+` and `/·_·` unfold them by `reflect`. `group_add.tung` and
  `group_multiply.tung` prove `-+_cancel` and `/·_cancel`. `ℕ` hath no negation, so its subtraction that
  stoppeth at zero is `∸`.
- numbers multiply with `·`, and lists, strings, sets, `optional`, `unempty`,
  functions, and the `lower` and `upper` wrappers combine with `·` too. `…·`
  foldeth a collection in the multiplicative family and `…+` in the additive family. boolean
  conjunction is `𝟚 lower` and disjunction `𝟚 upper`. the `first` and `last`
  wrappers of `α optional` keep the first or last value that is not `none`,
  and `reversed` swappeth the operands of any `monoid_·`. each wrapper is its
  own type, so the core monoid class nameth none of them.
- `semiring` requireth `monoid_+` and `monoid_·`. `ring` requireth `semiring`
  and `hath_-` and stateth `+_-` and `-_+` itself; a derived bizen maketh every
  ring a `group_+`, so a ring reacheth `+` through one dictionary path, as
  pointwise function rings and modules need. `module` is an additive `group_+`
  a ring acteth on by `∘`; every ring is a module over itself.

proved theorems:

| file                     | theorems                                                                                                           |
| ------------------------ | ------------------------------------------------------------------------------------------------------------------ |
| `group_multiply.tung`    | `one_unique`, `/_unique`, `·_cancel`, `cancel_·`, `/_/`, `one_/`, `/_over_·`, `/·_cancel`                          |
| `group_add.tung`         | `zero_unique`, `-_unique`, `+_cancel`, `cancel_+`, `-_-`, `zero_-`, `-_over_+`, `-+_cancel`                        |
| `ring.tung`              | `-_·`, `·_-`, `-_·_-`, `one_-_·`                                                                                   |
| `module.tung`            | `zero_∘`, `∘_zero`, `-_∘`, `∘_-`, `one_-_∘`                                                                        |
| `category.tung`          | `identity_unique`                                                                                                  |
| `groupoid.tung`          | `invert_unique`, `invert_invert`, `identity_invert`, `invert_over_▷`                                               |
| `type/natural.tung`      | `next_inject`, `next_+`, `cancel_+`, `+_∸`, `·_commute`, `below_self`, `≤_≭`                                       |
| `type/rational.tung`     | `cross_=`, `ratio_=`, `≤_+`, `‖_+`, `‖_·`, `unit_double`, `unit_scale`, `≤_by_margin`                              |
| `type/real.tung`         | `at_most_transit`, `≈_linear`, `+_+_≈`, `·_+_≈`, `below_split`, `apart_tight`, `·_reciprocate_≈`, `limit_converge` |
| `type/list_theorem.tung` | `map_cardinality`, `cardinality_·`, `reverse_cardinality`                                                          |

`group_homomorphism.tung` defineth `homomorphic`, `kernel`, `fibre`, and
`image` for `group_·` and proveth `one_f` and `/_f`; the image is the
truncated fibre, so it is a proposition and keepeth no witness; that the kernel is a normal subgroup
(`kernel_one`, `kernel_·`, `kernel_/`, `kernel_turn`); that the image is a
subgroup (`image_one`, `image_·`, `image_/`); that `(a f) = (b f)` exactly
when `a /· b` lieth in the kernel (`fibre_kernel`, `kernel_fibre`); and the
first isomorphism theorem: for a set `β`, `f` leaveth `α quotient (f coset)`
(`induced`) injectively (`induced_injective`).

`ideal.tung` defineth `p ideal` for a part `p: [α, *]` of a ring: a record
that `zero` lieth in `p` (`zero_in`), that `p` is closed under sums (`+_in`)
and negation (`-_in`), and that it taketh in a product with a factor in it
from the left (`·_in`) and the right (`in_·`), so an ideal is two-sided. the
ring dictionary is the named parameter `@ring`, since an unnamed `@:` slot
would end the parameters and make `p` an index. `ideal_whole` and
`ideal_zero` are the two ideals every ring hath.

`ring_homomorphism.tung` defineth `f homomorphic` for rings, a record that
`f` keepeth sums (`+_f`) and products (`·_f`), and `kernel`, the part `f`
sendeth to `zero`. it proveth `zero_f` and `-_f`; that the kernel is an ideal
(`kernel_ideal`); that `(a f) = (b f)` exactly when `(a -) + b` lieth in
the kernel (`fibre_kernel`, `kernel_fibre`); and the first isomorphism
theorem, `induced` and `induced_injective` as for groups. a homomorphism need not keep `one`, so the kernel of the
zero map, the whole ring, is an ideal too.

## naming and style

- a class that nameth one member and stateth no law is `hath_x`, after that
  member: `hath_+`, `hath_≤`, `hath_≍`, `hath_zero`. a lawless class of
  several members is named for what they share, as `catamorphism` for `gather₀`
  and `gather₁` and `elementary` for the elementary functions, never `hath_`
  of a non-member. a class with laws, or combining lawful parents, is named for
  its structure, as `monoid_+` or `order_total`.
- declared names follow [`AGENTS.md`](../AGENTS.md#writing-rules). module
  paths keep ascii spellings: `+`, `-`, `/`, `·`, `÷`, `%`, `≤`, `≍`, `=`,
  `∋`, `⇒`, and `‖` are `add`, `negate`, `reciprocate`, `multiply`, `divide`,
  `divide_leftover`, `at_most`, `equal`, `is`, `contain`, `functor`, and
  `norm`, so `hath_+` liveth in `hath_add.tung`, `≍_to_=` in
  `equal_to_is.tung`, `⇒` in `category/functor.tung`, and `hath_‖` in
  `hath_norm.tung`.
- a shown name is read qualified, so it repeateth no module name:
  `type/set.tung` showeth `put`, read `set~put`. a host binding taketh that
  name directly, with no second alias.
- a conversion between types is a bizen of `hath_to`, not a named function.
  `ℕ hath_to ℤ` turneth a `ℕ` into a `ℤ`, and its bizen defineth `convert`.
  a call useth `to`, whose first implicit input is the target, so it nameth
  the target alone: `n to @ℤ`, `s to @(unicode list)`. the member's own
  accessor taketh the class's inputs in class order, so `convert @ℤ` would
  name the source. a conversion that may fail hath an optional target, as
  `ℤ hath_to (ℕ optional)`. a conversion whose result type dependeth on its
  input, as `vector~from_list`, stayeth a function, and a host binding in
  `_foreign.tung` keepeth its host name.
- in a module that declareth `hath_to` bizens, its bizens call the private
  conversion helpers by name, not `to`: bizens of one class are not ordered
  against each other, and a cycle through a class member is ordered by names
  alone, so a bizen may be checked before the one whose `convert` it
  reacheth.
- a let whose body is one single-row lambda bindeth its inputs in the header:
  `let +_+: [f:, g:, h:] ≔ …`, not `let +_+ ≔ {f, g, h ^ …}`. the lambda
  stayeth only where a header would need a type the lambda inferreth, as a
  pattern input after implicit type inputs, `{@β ^ {entries from_list ^ …}}`.
- a let whose body is a one-row match on its inputs destructureth them in the
  header: `let divide_step: [e: ℕ, q ⸴ r: ℕ ∧ ℕ, ℕ ∧ ℕ]`, not `p: ℕ ∧ ℕ` with
  `match p { q ⸴ r ^ … }`. an input keepeth its name only when a later slot
  or the result nameth it.
- a let whose named inputs are matched at once is a case function over bare
  slots: `let f: [ℕ, ℕ, ℕ] ≔ {m, 0 ^ m, …}`, not
  `let f: [m: ℕ, n: ℕ, ℕ] ≔ match n {…}`. an input keepeth its name when the
  type nameth it, as in a proof `[a: ℕ, (a ≤ a) = yea]`.

## law proofs

the library hath no `sorry`. proofs use computation, constructor cases, or
checked induction; a bizen assuming a law with `sorry` would be reported, and
checking it would not establish the law. the
[class rules](../tongue/dependent.md#classes-and-bizens) specify law checking,
and [proof checking](../tongue/language.md#proof-checking) auditeth a theorem
or a declaration applying a chosen bizen's law.

- [`is.tung`](is.tung) proveth `leibnitz`, `symmetry`, `transit`, and
  `rewrite` for `=` by matching `reflect`, and defineth the type
  negation `α ¬` as `[α, 𝟘]` and `a ≠ b` as `(a = b) ¬`, so a proof of either
  is applied or matched away as any function into `𝟘`. `=_to_path` and
  `path_to_=` turn an equality into a path and back, so dependent function
  extensionality `extend` for `=`, and `extend_implicit` for implicit
  inputs, follow from `type/path.tung`'s. it
  serveth function-carrier laws, the freer and powerset laws, which compare
  continuations and characteristic functions, the kleisli laws, effect
  proofs comparing bound continuations, and `sequence_=` with the
  distributive-lattice laws on `ℝ`. its proof coerceth along `=`, which
  stayeth stuck, so a proof built with it doth not compute to `reflect`.
- [`type/path.tung`](type/path.tung) giveth paths their lemmas:
  `path_constant`, a path along a type that standeth still, `constant`,
  the squares `meet` and `join` that a de morgan interval would give by its
  meet and join, path induction `induction`, `symmetry` and `transit` by
  composition, `leibnitz`, dependent function extensionality `extend` and
  `extend_implicit`,
  `transport_fill`, the path over a path of types from a value to its
  transport, and `transit_square`, the filler
  between `p` and `p transit q`. the interval is cartesian, so reversing
  twice is the path only up to a square, `symmetry_symmetry`, and
  `transit`'s units `constant_transit` and `transit_constant` and its
  associativity `transit_transit` are squares too, proved by composition
  and induction. `leibnitz`, `symmetry`, `transit`, `extend`, and
  `extend_implicit` share their names with `is.tung`'s for `=`: the two
  equalities differ, `=` computing on `reflect` and paths giving
  extensionality and univalence, and no one name can serve both, so a
  module that bringeth both writeth `is~leibnitz` or `path~leibnitz`.
- [`type/truncate.tung`](type/truncate.tung) giveth the propositional
  truncation `α truncate`, a higher inductive type whose `squash` joineth
  any two values, so `squash_=` maketh them equal. `out` leaveth it for a
  type whose values are all joined; through it `truncate` is a functor,
  applicative, and monad, each law holding by `squash_=`. a match on a
  truncation giveth `squash` a row whose body is a path between the
  `inside` rows' results, so no function readeth back which value it held.
- [`type/quotient.tung`](type/quotient.tung) giveth the set quotient
  `α quotient r` of `α` by a relation `r: [α, α, *]`: `inside` taketh a
  value in, `relate` joineth related values, and the square `squash` maketh
  it a set. `relate_=` maketh related values equal; `α set` is the type of
  proofs that `α` is a set; `out` leaveth a quotient for a set by a
  function that respecteth the relation; and `map` mappeth one quotient to
  another by a function that taketh related values to related ones, `map₂`
  likewise for two arguments, each respected on its own side, through
  `function_set`, which maketh functions into a set a set. `induction`
  proveth a family of propositions of every value from the values brought
  inside; `induction_path`, `induction_path₂`, and `induction_path₃` are its
  common case, two functions into a set joined at every value, so a law
  proved up to the relation of one, two, or three values holdeth in the
  quotient as a path, and in `=` through `path_to_=`.
- [`type/equivalent.tung`](type/equivalent.tung) giveth the primitive
  equivalence `≃` its `forth` and `back`, the identity `≃_reflect`, and
  univalence `≃_to_path`, a glue type, with `≃_to_path_transport`, the path
  from transport along it to the equivalence's function. `invert_to_≃`
  maketh functions that undo each other an equivalence, and
  `forth_to_path` joineth equivalences whose functions are joined, since
  being an equivalence is a proposition. `path_to_≃` is coercion along a
  path of types as an equivalence; `≃_to_path_to_≃` and
  `path_to_≃_to_path` prove that it undoeth `≃_to_path` on both sides, and
  `univalence` is the pair as one equivalence,
  `(α ≃ β) ≃ (* path_constant α β)`, whose sides lie in two universes.
- list, non-empty list, sum, option, and table mapping laws, finite boolean
  arithmetic, and finite bounds reduce by cases or induction; generic min/max
  idempotence holdeth for either comparison result.
- [`type/list_theorem.tung`](type/list_theorem.tung) proveth no confusion and
  injectivity of `‥`, appending, mapping, both folds, filtering, reversing, and
  repetition.
- [`type/natural.tung`](type/natural.tung) proveth the ℕ order and semiring laws
  by induction on structural operation models;
  [`type/integer.tung`](type/integer.tung) proveth the ℤ order, ring, and
  euclidean laws from sign cases and ℕ laws. ℕ division is modelled by
  recursion on the dividend number and ℤ division by sign cases of ℕ division; the
  leftover of a dividend `m next_negative` is turned to `e ∸ r`, so it is never
  negative. tests compare every model with its native operation and reject
  false and ill-founded list proofs.
- [`type/list_order.tung`](type/list_order.tung) ordereth lists
  lexicographically from `≤` alone and proveth the total-order laws from the
  values' order.
- product, option, and lower/upper laws use the requirement's own laws,
  carried by its dictionary; function-carrier laws hold pointwise from the
  result carrier's. no native equation is assumed.
- `order_partial` requireth `≤_=`, antisymmetry in `=`, beside the boolean
  `≤_antisymmetry`. the boolean law alone would let any preorder pass with a
  `≍` that holdeth everywhere. a separate `≍_to_=` requirement would not mend
  it: a parent is a dictionary field, so two requirements reaching `≍` by
  different paths cannot be shown to share it. `order_total` addeth only
  `≤_total`, and the generic total-order bizens of `⋏` and `⋎` prove
  commutativity, associativity, swallowing, and both distributive laws by
  cases on comparisons. `𝟚` and `𝟛` prove `≤_=` by cases, `ℕ`, `ℤ`, lists,
  `unicode`, and `string` from sound equality, and sets from their `≍_to_=`.
- `ring_division` requireth `hath_/` and stateth that `one` is not `zero`
  and that every value but `zero` hath its reciprocal `/` on both sides
  (`·_/` and `/_·`), so `b /· a` divideth `a` by `b`. `zero_/` stateth that
  the reciprocal of `zero` is `zero`, as lean's `inv_zero`, so `/` is total
  and a theorem whose zero case also holdeth, such as a nonnegative
  rational's reciprocal being nonnegative, needeth no nonzero divisor. only
  `·_/` and `/_·` need one. `ℚ` provideth it by inverting `zero` to `zero`;
  `ℝ` hath no total `/`, as equality with `zero` is not decidable there.
  `hath_÷` remaineth for a division that is no reciprocal times a value:
  floats divide natively with one rounding, and `elementary` and complex
  division over floats use it.
  `field` is a division ring whose multiplication commuteth.
  `euclidean` stateth by `%_zero` that dividing by `zero` giveth `zero` and
  the dividend, as lean's `ediv_zero` and `emod_zero`. the quotient and
  leftover rebuild every dividend by `%_·_+`; only `%_nonnegative` and
  `%_bounded` need a divisor other than `zero`, as lean's `emod_nonneg`. a
  `%` that never divideth keepeth `%_zero` and `%_·_+` but breaketh
  `%_bounded`.
- [`class/equal_to_is.tung`](class/equal_to_is.tung) stateth that boolean
  equality agreeth with identity, as lean's `LawfulBEq`: `≍_=` turneth
  `(a ≍ b) = yea` into `a = b`, and `≍_reflect` giveth `(a ≍ a) = yea`. `𝟙`,
  `𝟚`, `𝟛`, `ℕ`, and `ℤ` prove it by cases or induction, and `unicode` and
  `string` through their code points and scalar lists; `optional`, lists,
  non-empty lists, products, and sums gain a structural `≍` proved from their
  components' `≍_to_=`, which they require alone, so its parent `≍` is the one
  their `≍` useth. a law needing sound equality requireth it.

### assumptions

every assumption is a listed `axiom`, and every `ℚ` and `ℝ` law useth
none. the axioms left are about opaque host types, which paths do not
reach:

- [`effect.tung`](effect.tung) assumeth the monad laws of the host's `effect_pure`
  and `effect_bind`: `effect_pure_bind`, `effect_bind_pure`, and `effect_bind_bind`,
  from which the functor, applicative, and monad laws of `effect` follow. effects
  are opaque to conversion, so these are axioms, as lean's `IO` satisfieth
  them by its model. a free inductive `effect` cannot replace them while `fast`
  existeth: a fast declaration is sound only because every effect type is a
  one-element set in the model, and a free inductive effect hath many elements,
  so an unbounded self-call could build an ill-founded one. a lawful looping
  effect would need coinduction.
- the host's `unicode` and `string` are opaque.
  [`type/unicode.tung`](type/unicode.tung) modelleth scalar equality and order
  by code points and [`type/string/building.tung`](type/string/building.tung)
  string equality, order, and joining by scalar lists, so their order and monoid
  laws follow from the round trips `natural_unicode`, `list_string`, and
  `string_list`.

## sets

`set` requireth one lawful `order_total` dictionary for its elements. its
hidden carrier storeth an increasing list of distinct elements with a checked
invariant: a list turned `to @(α set)` is sorted and rid of duplicates,
`to @(α list)` returneth canonical order, and insertion, filtering, union, and
intersection preserve the invariant. membership useth the same dictionary, not arbitrary list membership
or a separate boolean comparison.

an invariant certificate is unit evidence when the boolean check holdeth and
empty otherwise: `b holdeth` in [`type/one.tung`](type/one.tung), which
`set`, `ℚ`, and `ℝ` share, with `holdeth_from`, `holdeth_to`, and
`holdeth_unique`, which proveth two certificates the same by structure eta
on `𝟙`, without proof irrelevance. sorted lists with the same members are identical, which giveth
set extensionality and every set algebra law without `sorry` or new axioms.
`type/set_list.tung`, `type/set_list_theorem.tung`, and
`type/set_list_order.tung` hold the list algorithms, preservation proofs,
extensionality, and inclusion proofs; `type/set.tung` keepeth its constructor
private and lifteth boolean membership laws to set identity. tests audit
generic commutativity, associativity, distributivity, the least element, and
sound equality without holes or axioms, and check canonical enumeration and
that insertion order and repetition do not matter.

`table` still exposeth its raw `from_list` constructor and may hold
duplicate keys, while a list becometh a set only through `to @(α set)`. a set
needeth a decidable total order, while `powerset` keepeth its unrestricted
predicate.

`bag` is the order-insensitive collection of a type with a decidable total
order. its private constructor holdeth pairs of a value and its count less
one, sorted strictly by value, with a proof of that order; a stored `0`
meaneth one copy, so no entry hath a zero count. only `empty`, `put`,
`singleton`, and `to @(α bag)` from a list build a bag, so equality, `count`,
`cardinality`, its entries `to @((α ∧ ℕ) list)`, and rendering such as
`{1, 2, 2}` do not depend on the order in which values were added. it needeth no set quotient.

## comparisons

[purescript prelude](https://pursuit.purescript.org/packages/purescript-prelude/6.0.1/docs/Prelude)
informeth the small surface; the mapping is approximate:

| purescript family                 | library counterpart                               | boundary                                                                           |
| --------------------------------- | ------------------------------------------------- | ---------------------------------------------------------------------------------- |
| `eq`, `ord`, lattice              | equality, order, semilattice, and lattice classes | raw comparison, order laws, and lattice laws remain distinct                       |
| `semigroup`, `monoid`, `group`    | `semigroup_·`, `monoid_·`, `group_·` and `_+`     | `lower` and `upper` carriers remain distinct                                       |
| `semiring`, `ring`, `field`       | arithmetic and euclidean classes                  | IEEE float division doth not claim exact algebra; `ℚ` is a field and `ℝ` up to `≈` |
| `functor`, `applicative`, `monad` | collection classes                                | product applicative and monad require a monoid for the first component             |
| `foldable`, `traversable`         | `catamorphism`, `traverse`                        | applicative evidence belongeth to each polymorphic traversal                       |
| `optional`, `either`, `tuple`     | `optional`, `∨`, `∧`                              | sums and products are library inductives                                           |
| `effect`                          | `effect`                                          | a primitive type; `effect.tung` supplieth its monad bizens                         |
| `array`, `map`, `set`             | `list`, `table`, `set`, `powerset`                | a packed random-access array is absent                                             |

[purescript traversable](https://pursuit.purescript.org/packages/purescript-foldable-traversable/docs/Data.Traversable)
informeth the `functor` and `catamorphism` parents. tung copieth neither its open
record rows, lazy assumptions, nor effect encoding.

lean and mathlib inform algebraic boundaries and finite collections: a
[multiset](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Defs.html)
keepeth repetition without order, and a
[finite set](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Defs.html)
paireth a multiset with a proof of no duplicates. `set` keepeth a canonical
sorted list, which computeth and is compared by value, rather than a
quotient of lists.
