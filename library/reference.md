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
- numbers: `ℕ` and `ℤ` are host types with structural models, `ℚ` in
  `type/rational.tung` is an exact field, and `ℝ` is constructive:
  `type/real_sequence.tung` giveth it and its laws in `=`, `type/real.tung`
  its order and the laws that hold up to `≈`, and `type/real_quotient.tung`
  the real line for proofs, where those laws hold in `=`.
- collections: `powerset` is a characteristic function `[α; 𝟚]` and keepeth
  an unrestricted predicate. `set`, `bag`, and `table` are finite and
  list-backed; `set` and `bag` need a decidable total order and keep their
  constructors private, so equal contents are identical values, while
  `table` may hold duplicate keys. `tree` is a balanced table ordered by key.
- `class/algebra/partial/category/` holdeth category theory past the class
  `category`, one module for each concept with its dual beside it.
  `universal.tung`, `limit.tung`, `terminal.tung`, `product.tung`,
  `adjunction.tung`, `equivalence.tung`, `algebra.tung`, `triple.tung`, and
  `kan.tung` declare no class but state structures as types whose one
  constructor carrieth the data, its laws, and its uniqueness where it hath
  one; a module owneth one data type, so each structure hath its own. a
  structure over a composite functor, as an adjunction's triple over `▷_⇒`,
  taketh the composite's dictionary as an `@` argument, since no bizen can
  match a lambda; `monoidal.tung` and `closed.tung` are classes of one
  category, and `⊗` is a `bifunctor`. `functor.tung` holdeth the class
  `⇒`, `bifunctor.tung` the bifunctors of three categories, and `natural.tung`
  natural transformations. `functor` and `class/functor/`
  (`contravariant.tung`, `bifunctor.tung`, and `profunctor.tung`) are the cases
  on types, with value-first `map`, `contramap`, `bimap`, and `dimap` that
  search findeth without an `@` category, and each giveth a bizen of the
  general class on `→` and `→ dual`. a
  category's objects are values of a type `ο` that its arrow's kind fixeth,
  `➝: [ο; ο; *]`, and a functor is `φ: [ο₀; ο₁]`; functions have types as
  objects. `terminal` and `product` are stated directly, without a diagram. a
  dual is the same property over the duals of `dual.tung` and taketh the
  suffix `_co`, as `universal_co`, `limit_co`, `triple_co`, and `yoneda_co`.
- a monad of a category is a `triple`, since `monad` is the class of monads
  on types; `category/function.tung` holdeth the category of functions'
  instances, among them `monad_triple`. `category/yoneda.tung` is the yoneda
  lemma for any category, stating naturality through `natural~⇛`; on types the
  fallback category `→` is found, so it serveth functors on types too.
- fallible operations return `optional` or `string ∨ α`; nothing throweth.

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
  conjunction is `𝟚 lower` and disjunction `𝟚 upper`. the `first` wrapper of
  `α optional` keepeth the first value that is not `none`, `reversed` swappeth
  the operands of any `semigroup_·`, `monoid_·`, or `group_·`, `last` is
  `(α _first) _reversed`, and `multiplicative` turneth `+`, `zero`, and `-` into
  `·`, `one`, and `/`. each wrapper is a type rather than a second operation on
  `monoid_·`.
- `semiring` requireth `monoid_+` and `monoid_·`. `ring` requireth `semiring`
  and `hath_-` and stateth `+_-` and `-_+` itself; a derived bizen maketh every
  ring a `group_+`, so a ring reacheth `+` through one dictionary path, as
  pointwise function rings and modules need. `module` is an additive `group_+`
  a ring acteth on by `∘`; every ring is a module over itself. `normed` addeth
  the norm laws over a totally ordered scalar ring and giveth every normed
  module a `hath_distance` bizen by the norm of a difference, which `ℚ`
  inhabiteth; `banach` addeth limits of regular cauchy sequences stated over
  `hath_distance`, and `hilbert` tieth the norm to `hath_inner`.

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
  `let +_+: [f, g, h:] ≔ …`, not `let +_+ ≔ {f, g, h ^ …}`. the lambda
  stayeth only where a header would need a type the lambda inferreth, as a
  pattern input after implicit type inputs, `{@β ^ {entries from_list ^ …}}`.
- a let whose body is a one-row match on its inputs destructureth them in the
  header: `let divide_step: [e: ℕ; q ⸴ r: ℕ ∧ ℕ; ℕ ∧ ℕ]`, not `p: ℕ ∧ ℕ` with
  `match p { q ⸴ r ^ … }`. an input keepeth its name only when a later slot
  or the result nameth it.
- a header leaveth out an input that a requirement bindeth by naming it:
  `[@: α order_total; a: α; …]`, not `[@α: *; @: α order_total; a: α; …]`,
  and `[@: ➝ category @ο; …]`, not
  `[@: ο: *; @➝: [ο; ο; *]; @: ➝ category; …]`. an input stayeth when leaving
  it out would change the order of written `@` inputs, as `@β: *` in
  `to: [@β: *; @: α hath_to β; …]`, or when the requirement nameth it only
  inside a larger argument, as `@φ: [ο; *]` before
  `➝ ⇒ → (φ yoneda_co @➝)`.
- a let whose named inputs are matched at once is a case function over bare
  slots: `let f: [ℕ; ℕ; ℕ] ≔ {m, 0 ^ m, …}`, not
  `let f: [m, n: ℕ; ℕ] ≔ match n {…}`. an input keepeth its name when the
  type nameth it, as in a proof `[a: ℕ; (a ≤ a) = yea]`.

## law proofs

the library hath no `sorry`. proofs use computation, constructor cases, or
checked induction; a bizen assuming a law with `sorry` would be reported, and
checking it would not establish the law. the
[class rules](../tongue/dependent.md#classes-and-bizens) specify law checking,
and [proof checking](../tongue/language.md#proof-checking) auditeth a theorem
or a declaration applying a chosen bizen's law.

- an associativity law equateth the form nested to the left with the form
  nested to the right, in that order:
  `((a + b) + c) = (a + (b + c))`, as `+_+`, `·_·`, `⋏_⋏`, `▷_▷`, `⊗_⊗`, and
  `bind_bind` do.
- the library hath two equalities. `=` in `is.tung` computeth on `reflect`;
  paths in `type/path.tung` give function extensionality and univalence, and
  `is.tung` reacheth extensionality for `=` through them. a proof that
  coerceth along `=` doth not compute to `reflect`.
- list, non-empty list, sum, option, and table mapping laws, finite boolean
  arithmetic, and finite bounds reduce by cases or induction; generic min/max
  idempotence holdeth for either comparison result.
- a host type with a structural model, as `ℕ` and `ℤ`, proveth its laws by
  induction on the model. tests compare every model with its native
  operation and reject false and ill-founded proofs.
- product, option, and lower/upper laws use the requirement's own laws,
  carried by its dictionary; function-carrier laws hold pointwise from the
  result carrier's. no native equation is assumed.
- a law needing sound equality requireth `≍_to_=` from
  [`class/equal_to_is.tung`](class/equal_to_is.tung).

### assumptions

every assumption is a listed `axiom`, and every `ℚ` and `ℝ` law useth
none. the axioms left are about opaque host types, which paths do not
reach:

- [`effect.tung`](effect.tung) assumeth the monad laws of the host's
  `effect_pure` and `effect_bind`.
- [`type/unicode.tung`](type/unicode.tung) and
  [`type/string/building.tung`](type/string/building.tung) model the opaque
  host `unicode` and `string` by code points and scalar lists, through the
  round trips `natural_unicode`, `list_string`, and `string_list`.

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
