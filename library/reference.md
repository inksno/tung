# library design guide

audience: agents and library authors. purpose: the standard library's design
boundaries and their comparison with purescript and mathlib. the
[language document](../tongue/language.md) owneth imports and manifests.

## library surface

`often.tung` re-publisheth common modules; it is an ordinary import, not a
prelude. a module liveth in the folder of its subject, and in `class/` or
`type/` only where no subject below fitteth it. a class module is named by the
ascii spelling of its class name.

a class's module showeth again every member that it inheriteth, operation or law,
with the operators defined beside a lawless class, such as `-+` and `⊏`. so bring
the strongest class that a module needeth, not its parents: `algebra/ring.tung`
giveth `+`, `·`, `zero`, `one`, and `-` with their laws. bring a parent's module
only for its class name or its theorems. a name that two ancestors give two
meanings is shown by neither.

- `algebra/` holdeth the classes whose operations take every pair of values,
  and the theory over them, as homomorphisms and ideals. the spaces, as
  `module` and `normed`, are classes and stay there, and `algebra/linear/`
  holdeth linear algebra over them. `order/` holdeth orders and lattices, and `oid/` semigroupoids, groupoids, and categories,
  whose morphisms compose only where their ends meet.
- `logic/` holdeth the connectives `∧` and `∨`, the diagonal theorem, and
  classical logic. `logic/classical.tung` hath the one axiom `peirce`, and
  its other laws follow from it. only the modules whose theorems need it may
  bring it: `number/continuum_real.tung`, `number/polynomial/root.tung`,
  `order/lattice_complete_classical.tung`, and of `calculus/` the integrals,
  greatest values, between values, compact intervals, limits, series, and what
  resteth on them. no other module may
  bring those, the standard tests name each, and `often.tung` showeth none of them, so what is constructive stayeth so. its laws are for
  propositions: `¬_¬_type_¬` proveth, with no axiom, that double negation
  cannot hold of every type.
- `homotopy/` holdeth paths, equivalences, and what is built from them:
  quotients, truncations, fibres, truth values, and the circle.
  `homotopy/circle.tung` proveth that the loops of the circle are `ℤ`: `winding`
  counteth the turns of a loop by transport in a family of types that goeth up by
  one along `loop`, and `winding_≡·` that joining loops addeth them. a
  composition with no sides is formal, so `winding` of a loop at hand is proved by
  `around_winding` and doth not reduce to a literal.
- `calculus/` holdeth derivatives and integrals.
- `relation/` holdeth equivalence relations, and functions as relations: which
  are injective, surjective, or bijective.
- `finite/` holdeth the types with a known number of values, `number/` the
  number types, `collection/` the containers of many values, and `level/` what
  changeth a type's universe. the theory of one type standeth beside it.
- `effect/`, `process/`, and `web/` hold the host's surface.
- `class/` holdeth the other classes, with those of functors on types in
  `class/functor/`, and `type/` the other types, with the text modules in
  `type/string/`.

- partial and total order are separate. lower and upper semilattices stand
  alone, each an `order` with bounds of two values; a lattice is both over one
  `≤`. each hath a form over a `preorder`, which lacketh antisymmetry:
  `presemilattice_lower`, `presemilattice_upper`, and `prelattice` have the same
  bounds, unique only up to `≤` both ways, and are parents of the full ones.
  `lattice_distributive` stateth `⊓_⊔` alone, and its module proveth `⊔_⊓` of
  every one.
- naturals and integers provide exact euclidean division. dividing by zero
  giveth the quotient zero and the dividend as remainder, as lean's
  `n / 0 = 0` and `n % 0 = n`. floats expose IEEE operations
  without claiming exact field or total-order laws.
- numbers: `number/natural.tung` declareth `ℕ`, and must declare it as the
  compiler knoweth it. it showeth `next` but not `zero`, which would clash with
  `hath_zero`'s. `ℕ` and `ℤ` are host types with structural models, `ℚ` in
  `number/rational.tung` is an exact field, and `ℝ` is constructive:
  `number/real_sequence.tung` giveth it and its laws in `=`,
  `number/real.tung` its order and the laws that hold up to `≈`, and
  `number/real_quotient.tung` the real line for proofs, where those laws
  hold in `=`. `ℂ` of `number/complex_real.tung` is `complex` over that line,
  not over `ℝ`, so that its ring laws hold in `=`.
- `number/arithmetic.tung` proveth the fundamental theorem of arithmetic with no
  axiom. `n factors` computeth the primes of `n` as a list, and
  `fundamental_theorem` saith that they are primes, that their product is `n`
  when `n` is above zero, and that any primes with that product have the same
  `bag`, which is how "but for their order" is said. it resteth on `euclid` of
  `natural_division.tung`, the prime case of gauss's lemma `coprime_∣`, and on
  `put_put` of `collection/bag.tung`.
- a bound in `ℚ` is proved with `0≤` of `number/rational_bound.tung`:
  write what each known bound leaveth spare with `⊑_0≤`, add them with
  `0≤_+`, and let `0≤_⊑` take the sum with an identity that
  `solve` of `algebra/ring_solve.tung` proveth. state that identity in a lemma
  over variable rationals, never over the approximations of a real: the checker
  would else compute them. `number/real.tung` doth so for its order, inverse,
  and limits.
- an order is a proposition `≤`, in `order`, or a boolean `⊑`, in
  `order_decidable`. they are separate: a type with both defineth each by
  itself, and `⊑_to_≤` saith that they agree. its `⊑_≤` and `≤_⊑` turn a proof
  of the one into a proof of the other. `ℝ quotient ≈`, functions into an
  ordered type, and `truth` have only `≤`, so subsets are ordered by inclusion.
  `order_total_decidable` standeth on `⊑`, since sorting, `set`, and `compare`
  must compute.
- `order_decidable` hath the parents `hath_⊑` and `≍_to_=`, which share one `≍`, so
  every decidable order hath sound equality, and `[@: A order_decidable; …]` needeth no
  `≍_to_=` beside it. antisymmetry is `⊑_=` alone.
- no bizen giveth `≤` from `⊑` for every type, since a type's own `≤` would then
  have a rival, and which of them search findeth would differ by the goal. the
  definition `order_decidable~to_order` maketh one where a type hath none.
- `⊑_to_≤` hath `⊑` and `≤` as requirements and not parents, so that a law over
  `[@: A order_total_decidable; @: A order; @: A ⊑_to_≤; …]`, as for lists,
  speaketh of one `⊑`.
- `a ≤ b` on `ℕ` is that some number added to `a` giveth `b`, not a definition by
  steps, which would unfold large literals. for these write
  `a ⊑_≤ b =1`.
- `order` is a `preorder` with antisymmetry, `≤_=`. a semilattice is an `order`
  and a presemilattice, whose laws say only that `a ⊓ b` is the greatest lower
  bound, or `a ⊔ b` the least upper. the equations, as `⊓_swallow`, `⊓_commute`,
  `⊓_⊓`, and `⊓_⊔_swallow`, are proved from those, and so is that `a ≤ b` just
  when `(a ⊓ b) = a`: `≤_to_⊓` and `⊓_to_≤`. so a type needeth its `order`
  first, and the generic bizens for a total order need `order` and `⊑_to_≤`
  beside `order_total_decidable`.
- `heyting` is a bounded lattice with an implication `⇨`, given by `⊓_≤_⇨` and
  `⇨_≤_⊓`: `a ⊓ b` is at most `c` just when `a` is at most `b ⇨ c`. `truth`,
  functions into one, and every bounded total order whose `⊑` decideth its `≤`
  are such. `a ⇨ ⟂` is the denial of `a`; it is no `complement`, since
  `mid ⊔ (mid ⇨ ⟂)` in `𝟛` is `mid`. `to_distributive` proveth the lattice
  distributive, and is no bizen, since a type may have a
  `lattice_distributive` of its own.
- `heyting_complete` is a `heyting` with a `lattice_complete`. its implication
  maketh `⊓` distribute over the join of any family, `⊓_⨆`; `⊔` need not
  distribute over every meet, and no theorem claimeth it. `truth` and functions
  into one are such, so subsets are.
- `boole` is a `lattice_distributive`, a `heyting`, and a `complement`, and hath
  no law of its own. `𝟚` and functions into one, so powersets, are such. each value hath one
  complement, `∁_unique`, whence `∁_∁` and de morgan's `∁_⊓` and `∁_⊔`.
  `⇨` is fixed by its laws, so `⇨_=` proveth that `a ⇨ b` is `(a ∁) ⊔ b`.
  `to_heyting` giveth a new `boole` the `heyting` it asketh, from a `complement`
  and a proof of distributivity; it is no bizen, for the reason of
  `to_distributive`. `truth` is no bizen of `boole`: that needeth `peirce`.
- `monotone` is a function and no bundle, since it is one law. `galois.tung`
  hath the galois connection `f ⊣ g` of two preorders, with the names of
  `oid/category/adjoint.tung`: `♯` and `♭` are its two halves. its fore function
  keepeth every join, `fore_⊔` and `fore_⨆`, and its hind one meets. `⊓_⊣_⇨` saith
  that a heyting algebra's `⊓` and `⇨` are one, and `image_⊣_preimage` and
  `preimage_⊣_image_only` that a function's preimage hath one on either side.
- `fixed.tung` hath the `least` and the `greatest` fixed point of a monotone
  function on a complete lattice, by knaster and tarski. subsets into `truth`
  are complete only for families smaller than themselves, so they do not serve;
  `lattice_complete_classical.tung` proveth with `peirce` that `𝟚`, and so every
  powerset, is complete for families of any size. it is a bizen that only a file
  bringing that one seeth, and `f ⨆` or `f ⨅` of booleans is what taketh the
  axiom: `⊔`, the order, and a join in `truth` do not, though the bizen be seen. no
  module whose theorems use no axiom may bring it.
- operations known by their equations alone make a lattice with `from_⊓` of
  `semilattice_lower.tung` and `from_⊓_⊔` of `lattice.tung`, whose `≤` is
  `(a ⊓ b) = a`. the order of a continuum is `calculus/order_continuum.tung`.
  none is a bizen, for the same reason.
- `⊓` and `⊔` are members of the lawless `hath_⊓` and `hath_⊔`, the parents of
  the presemilattices beside `preorder`. `ℝ` is a `prelattice` and no lattice:
  two sequences of one number are at most each other, and `=` keepeth them
  apart. its `⊓` and `⊔` take the lesser and the greater at each place, and obey
  a distributive lattice's equations, proved in `real_sequence.tung` under the
  lattice modules' names, as `real_sequence~⊓_commute`. a float hath neither.
- `⟂` and `⊤` are likewise members of the lawless `hath_⟂` and `hath_⊤`, the
  parents of the bounded semilattices. `table` and `tree`, which are no lattice,
  have `⟂` for the empty one, so no `∅` is shown beside it. `list` and
  `option` have constructors for theirs.
- a complete lattice, `lattice_complete`, is a `lattice_bounded` with the bounds
  of whole families. `f ⨆` and `f ⨅` are the least upper and the greatest lower
  bound of a family `f`, indexed by any type. `truth` is one, and so are
  functions into one, whence subsets have every union and intersection. `𝟚` is
  none, since no program decideth whether an endless family holdeth a `yea`.
  `from_⨆` maketh one from `⨆` alone, where a family's index may be as big as
  the carrier, which doth not hold for `truth`.
- a `topology` on `A` saith which parts of `A` are open. a part is a function
  into `truth`, so its order, meet, and join are those of the complete lattice
  `truth`: `f ≤ g`, `f ⊓ g`, `f ⊔ g`, `f ⨆`. a part of parts would lie a
  universe higher, so the inner of a part is not stated.
- `class/topology/` holdeth propositions about a `topology`. `separation.tung`
  hath `kolmogorov` (T₀), `frechet` (T₁), and `hausdorff` (T₂), each saying that
  values which open parts do not tell apart are equal, so that each implieth the
  one before with no axiom. `separate.tung` proveth `hausdorff` of the common
  definition, by disjoint open parts, where equality is stable. `compact.tung`
  hath `compact`, whose finite cover is a function from `size natural_below`, and
  proveth finite types compact and compactness kept by continuous functions onto
  a space. the cover given and the finite one are truncated: that of an interval
  is found by excluded middle, which chooseth no parts.
- `algebra/continuum.tung` is the class of an archimedean, complete
  ordered field, whose order is the predicate `0≤` and whose
  completeness is `place`, the value that digits in base two write.
  `a ≤ b` is that `b +- a` is `0≤`, and statements use it where they
  can; the class's own fields, which come before it, do not.
  `ℝ quotient ≈` is one through `number/continuum_real.tung`, which needeth
  `peirce`. `number/polynomial/root.tung` proveth the fundamental theorem of
  algebra over any such field by argand's argument, and stateth it for the
  real line as `fundamental_theorem_real`. a root is found by excluded middle,
  so nothing computeth it.
- `calculus/` holdeth the calculus of any `continuum`. `derivative.tung` hath
  `continuous` and the relation `∂`, where `g ∂ f a b` saith that `g` is the
  derivative of `f` at each point of `[a, b]`, one-sided at the ends.
  `integral.tung` hath riemann's integral: `c is_area f a b` saith that `c` is the
  integral, and `f ∫ a b` is that value, or `zero` where there is none. the
  fundamental theorem is `∫_∂`, that the integral of a continuous function up
  to `x` hath it for derivative, and `∂_∫`, that the integral of a continuous
  derivative is the rise of its function; `∂_area` needeth only that the
  derivative have an integral. a bound that is found, not given, is a
  truncated `radius`. the rules need no axiom: constant, identity, sum, and
  negation, and that a function with a derivative is continuous, are in
  `derivative_rule.tung`, and the product, chain, and power rules each in a
  module of its own. `bound.tung` hath the laws of `within` and `≤` that
  the rules and the integral share, and `size.tung`, `share.tung`, and `lesser.tung` the bounds
  that the rules choose. each such module hath one bundle and its `make`.
- `calculus/halving.tung` hath the one argument from completeness that the
  calculus useth, `halving`: what joineth over neighbouring intervals, and
  holdeth of each short one about each point, holdeth of the whole. the integral
  resteth on it, and so do `extreme.tung`, that a continuous function hath a
  greatest value on an interval, `intermediate.tung`, that it taketh every value
  between two of its own, and `compact_interval.tung`, that an interval is
  compact. each needeth `peirce`.
- `calculus/rolle.tung` and `mean.tung` have rolle's theorem and the mean value
  theorem, whose points are truncated, and `constant.tung` that a function whose
  derivative is zero is constant. `limit.tung` hath the limits of sequences and
  their laws, with no axiom. `convergent.tung` hath `limit_of`, the limit, or
  `zero` where there is none, as `∫` is, and `cauchy.tung` hath `converge`, that
  a cauchy sequence hath a limit. `series.tung` hath `sum`,
  the limit of the sums of a sequence, and proveth one cauchy by comparing it
  with a sequence that at least halveth from some place on.
- `calculus/series_power.tung` hath the series `u power x` whose `n`th term is
  `(n u) · xⁿ / n !`, for coefficients `u` that lie within one: that much is
  enough for `exponent.tung` and `sine.tung`, and maketh each converge
  everywhere. `∂_power` saith that the derivative moveth the coefficients down a
  place. every other law is proved by a derivative that is zero: `exponent_+`,
  `exponent_·_-`, and `sine_cosine`. the sums of angles, and that the sine cometh
  round again, are not proved. all of these need `peirce`, through `cauchy~converge`,
  `constant`, or `extreme~make`.
- `calculus/topology_line.tung` giveth each part `P` of a continuum its
  topology, `P topology_part`, on the values `P member`. it is a value and no
  bizen, since a line may have another, so theorems about it are stated with
  `opened`, `continuous_in`, `compact_in`, and `hausdorff_in`, which take the
  topology as an input. `continuous_to_open` and `open_to_continuous` say that the
  `continuous` of `derivative.tung` is that topology's. they need no axiom, nor
  doth `topology_part_hausdorff`.
- `relation/function.tung` hath the predicates `injective`, `surjective`, and
  `bijective`, and the type `⤖` of a function each way. the types of functions
  with their proofs are `↣` in `injection.tung` and `↠` in `surjection.tung`:
  a statement about any such function taketh `domain ↣ codomain`, and the
  predicate is for a function already at hand, as a functor's `¨`. a
  surjective function is told by `reacheth`, which is truncated, so a bijective
  one hath a function back only into a set. a bijection is an equivalence by `⤖_to_≃`. the injective functions are
  the `monic` morphisms of the category of functions.
- groups are studied in the multiplicative family, whose `·` need not commute, and
  the additive theorems are read from there through `multiplicative`, as
  `group_add.tung` taketh its own from `group_multiply.tung`. rings and modules
  need additive homomorphisms and subgroups, so `algebra/group_homomorphism_add.tung`
  and `algebra/subgroup_add.tung` state those bundles for `+`, with
  `to_multiplicative` for the rest: cosets, quotients, actions, and lagrange's
  theorem are stated for `·` alone. `unmake_⤖` maketh the wrapper of a finite
  group finite. `algebra/subgroup.tung` hath the bundle
  `is_subgroup` of a part, `normal`, which is one law and so a function, and the
  relation `p in_coset`. `algebra/group_quotient.tung` maketh the group of the
  cosets of a normal subgroup; `algebra/group_automorphism.tung` the group of
  the isomorphisms `a ≅ a` of an object of any `category_set`, where `i · j` is
  `i`, then `j`. the permutations of a set are those of the category of sets, so
  `algebra/group_permutation.tung` hath only cayley's theorem,
  `shift_homomorphism` and `shift_injective`. all these groups are values and no
  bizens, since search findeth no proof that a part is normal or that a type is
  a set. `algebra/monoid_endomorphism.tung` is the monoid of the morphisms `a → a`
  of any category, a value too, since functions multiply place by place
  already. `algebra/action.tung` hath actions from the right, orbits, and
  stabilisers.
- a monoid is a category with one object, and a group a groupoid with one. the
  classes stay apart, so that arithmetic nameth no object and a carrier with
  both `+` and `·` is no trouble, and wrappers relate them. `carrier deoidify`,
  in `oid/category/concrete/deoidify.tung`, is the category or groupoid of a
  `monoid_·` or `group_·`. it is
  no `category_set`, since search findeth no proof that a carrier is a set.
  `homomorphism_to_⟶` and `⟶_to_homomorphism` say that the homomorphisms of
  groups are the functors. the other way, `endomorphism` of
  `algebra/monoid_endomorphism.tung` and `algebra/group_endomorphism.tung` is the
  monoid or group of the morphisms `a → a`. `object core`, in
  `oid/category/concrete/core.tung`, is the groupoid of the isomorphisms of a
  `category_set`, and `automorphism` is `endomorphism` there.
- an ideal is an additive subgroup of its ring, with `is_subgroup` as its parent,
  so `held.is_subgroup to_multiplicative` giveth its cosets. it addeth only `·_in` and `in_·`.
- the first isomorphism theorem is `induced` in `algebra/group_quotient.tung`,
  for groups; a homomorphism of rings hath it through
  `f.homomorphism to_multiplicative`.
- `algebra/power.tung` hath the powers of any monoid, for numbers and rings alike,
  and `ring_commutative.tung` the power of a product. `n ↑ a` putteth the exponent
  first: it is `a` to the power of `n`. the library hath neither roots nor
  logarithms to a base. were they added, `a /↑ b` would be `(a /) ↑ b`, the `a`th
  root of `b`, and `a ↓ b` the logarithm of `b` to the base `a`.
- `order/preimage.tung` hath the preimage of a subset and what it keepeth, for
  `galois.tung` and `class/topology.tung` alike.
- `number/rational_bound.tung` proveth a bound on rationals from others by what
  each leaveth spare, which is `0≤`. it is apart from `rational.tung`,
  where `nonnegative` is the constructor of `ℤ`.
- `algebra/module.tung` proveth that a module's `+` commuteth, as
  `+_commute_module`: `+_commute`, which it showeth again, is the ring's.
- `algebra/lagrange.tung` proveth lagrange's theorem, `index_·` and
  `part_size_∣`, with no axiom. a subgroup is told there by a boolean, so that
  it can be counted, and the least value of a coset nameth it, so that no choice
  is made. `finite/count_part.tung` counteth the parts of a finite type.
- `finite/count.tung` counteth: `A finite n` is a bijection of `A` with
  `n natural_below`. sums, products, functions, and `option` are counted from
  their parts, a type hath one count, and `pigeonhole` holdeth between any two
  finite types.
- a bundle that extendeth another nameth it as its parent, and passeth it whole
  to the parent's theorems, as `f.homomorphism`: the homomorphisms of rings and
  of modules extend that of additive groups, and `limit` extendeth `cone`.
- `relation/equivalence.tung` hath the bundle `is_equivalence` of a relation. `exact`
  saith that values equal in the quotient by one are related, truncated.
- `algebra/ring_modulo.tung` is a commutative ring modulo a value `n`, whose
  relation `n congruent a b` carrieth the factor of the difference.
  `number/integer_modulo.tung` taketh it to `ℤ`, as `n ℤ_modulo`. for a prime
  it is a field, by the value `p field_prime primality` and not by a bizen,
  since search findeth no proof that a number is prime.
- `divisor_common_greatest_recur` of `number/natural_division.tung` is the way to
  prove a thing of the greatest common divisor: its base is `a` and `0`, and its
  step goeth from a divisor and its remainder. `number/bezout.tung` useth it for
  bézout's identity, a `combination` over `ℤ`.
- `algebra/sunzi.tung` proveth sunzi's remainder theorem over any
  commutative ring. two values are coprime there when `one` is a `combination` of
  them from `algebra/combination.tung`, which is stronger in a ring than having no common divisor; for `ℤ`
  `bezout` giveth it. `number/fermat.tung` proveth fermat's little theorem by the
  binomial theorem, for every integer as `little`, and for one coprime to the
  prime as `little_coprime`.
- `number/ring_polynomial.tung` hath the ring `carrier polynomial`: `carrier coefficients`,
  the constant first, where two are one when `l agreeth m`, at every place, zero past
  the end. `coefficients` is a type of its own and no `list`, whose `·` joineth, though its
  constructors have the same names and `to_list` maketh it one;
  it hath `+`, `-`, `·`, `zero`, and `one`, whose laws hold up to `agreeth`, as
  `·_commute_agree`. `number/polynomial/division.tung` worketh on the
  coefficients, so that it computeth: `divide` by a polynomial whose leading coefficient is one,
  given by its lower coefficients, needeth no field, and its remainder is as long as
  those. `remainder_value` and `factor` are that a polynomial leaveth its value, and that
  a root is a factor. the `value` of `number/polynomial.tung` is another, taken with
  the leading coefficient apart, for the fundamental theorem.
- `algebra/linear/` resteth on `module`. `module_homomorphism.tung` hath linear
  maps; `basis.tung` hath `combine`, `spanneth`, `independent`, and `is_basis`
  for families of `n` values, whose ring is found from what is in reach or
  named, as `v (is_basis @ℚ)`, and the standard basis of columns;
  `basis_universal.tung` proveth that a basis of a module is a universal
  morphism from its places to the functor that leaveth the module's set:
  `extend` is the one linear map that sendeth the basis as a function saith;
  `matrix.tung` hath matrices as a bundle, since functions into a ring already
  multiply place by place. square matrices are a ring, and `linear` and
  `linear_to_matrix` take a matrix to its linear map and back.
  `determinant.tung` expandeth along the first row and proveth that the
  determinant of the identity is `one`, that it is linear in each row, that it
  is `zero` where two rows are the same, and that it keepeth products,
  `determinant_·`. the last taketh the determinant as one of the forms with the
  two laws before it, and a form's value at the rows of `A · B` is the
  determinant of `A` times its value at `B`, by taking off the first row; no
  permutation is named. that `transpose` keepeth it is not proved.
- `algebra/linear/reciprocal.tung` hath the `adjugate`, with
  `multiply_adjugate`, and `reciprocate`, which giveth the reciprocal of a matrix
  whose determinant hath a reciprocal `u`, given as an input, so that `ℤ` and
  `ℚ` are served alike. `reciprocal_flip` saith that a square matrix's
  reciprocal on one side is its reciprocal on the other, over any commutative
  ring.
- `algebra/linear/eigenvalue.tung` hath the bundle `eigenvector` of a matrix and a
  value, and `characteristic`, the determinant of `value · one - A` as a function
  of the value, not as a polynomial. `characteristic_zero` and `eigenvector_exist`
  say that a value hath an eigenvector just where that is zero. as `fundamental`,
  they take that being `zero` is decided, and use no axiom. the determinant needeth
  a `ring_commutative`, so `field` inheriteth it beside `ring_division`.
- `algebra/linear/rank.tung` hath the fundamental theorem of linear algebra,
  `fundamental`: every matrix over a `field` hath `subspaces`, that is bases of
  its image, its rows, its kernel, and its transpose's kernel, where the image
  and the rows share the rank, and each rank and kernel fill up the columns or
  the rows. `image_orthogonal` and `orthogonal_in_image` say that the image is
  what is orthogonal to the transpose's kernel. it taketh as an input that being
  `zero` is decided, `{a ^ a ≍_decide zero}` where `≍` is lawful, so it
  computeth and useth no axiom. `dimension_unique` saith that two bases of one
  part have equally many columns, and needeth only a `ring_division`. both are
  stated for columns alone. a basis of a part is `basis_subspace.tung`.
  `finite/natural_below_sum.tung` hath the sums that these need.
- `Σ` and `∏` are for families over the numbers below a bound, the product being
  in `finite/natural_below_product.tung`. the sum and the product of a list or
  another collection are `…+` and `…·`, of `class/functor/catamorphism.tung`, so
  no list hath a `∏` of its own.
- `natural_below` hath the constructors `zero` and `next`, as `ℕ` hath, so a file
  that bringeth both writeth `natural~next` and `natural_below~next`, and
  `hath_zero~zero` for the zero of a ring.
- a proof over a quotient, or over any ring, should name the carrier, as
  `f @(n modulo)`, where a requirement would else be searched for before the
  quotient's relation is known.
- `algebra/ring_solve.tung` proveth an identity of commutative rings by
  comparing normal forms. a proof about a concrete ring should state such an
  identity over any `ring_commutative` first, since the checker otherwise
  unfoldeth the ring's own operations.
- collections: `powerset` is a characteristic function `[A; 𝟚]` and keepeth
  an unrestricted predicate. `set`, `bag`, and `table` are finite and
  list-backed; `set` and `bag` need a decidable total order and keep their
  constructors private, so equal contents are identical values, while
  `table` may hold duplicate keys, and so hath no order. `set` and `bag` are
  ordered by inclusion and are distributive lattices: a bag is at most another
  when it holdeth no value more often, and `⊓` and `⊔` take the lesser and the
  greater count. `bag_list.tung` hath the entry lists behind `bag`; a law of
  bags is proved at each count by `bag~extend`, `count_⊓`, and `count_⊔`.
  `list` and `unempty` are ordered lexicographically, in `list_order.tung` and
  `unempty_order.tung`. `tree` is a balanced table ordered by key.
- `oid/category/` holdeth category theory past the class
  `category`, one module for each concept and another for its dual. the dual concept
  and its module take the prefix `co`, as `colimit` in `colimit.tung`
  and `comonad` in `comonad.tung`, and its other names are those of the
  base module: two limits of a diagram in a dual, as two colimits, coproducts,
  coequalisers, pushouts, or initial objects, are compared by the one
  `colimit~unique`, as two limits by `limit~unique`. a comonad is built from its natural transformations by
  `comonad~make`, since its fields are a monad's on the dual. a dual with a name of its own keepeth it, in a module of
  that name: `limit/initial.tung` is the dual of `limit/terminal.tung`, and
  `limit/pushout.tung` of `limit/pullback.tung`.
  `universal.tung`, `cone.tung`, `limit.tung`, `adjoint.tung`,
  `equivalent.tung`, `algebra.tung`, `monad.tung`, and `kan.tung` declare no
  class but state structures as bundles whose fields are the data,
  its laws, and its uniqueness where it hath one; a module owneth one data
  type, so each structure hath its own. `monoidal.tung` and `closed.tung` are
  classes of one category, and `⊗` is a `bifunctor`.
- a category is found from its objects' type: `object category`, whose member
  `a → b` giveth the morphisms, so a type hath one category. functions are the
  fallback `* category`, with types as objects. another category on the same
  objects wrappeth them, as the dual `object dual` of `dual.tung`, whose objects
  are `a dual~make` and whose morphisms are the base morphisms turned round, or
  the kleisli `m kleisli` of `oid/category/kleisli.tung`, for a monad `m` of any
  category; a class `monad` on types giveth it through `to_monad`. pairs of
  objects, `A ∧ B`, have the product of the categories on `A` and `B`, of
  `product.tung`, whose morphisms are pairs of morphisms; it liveth under `oid/`
  with the rest of category theory, not beside `∧`. likewise `concrete/` holdeth
  the categories on particular types, not `type/`: `zero.tung` the empty
  category on `𝟘`, and `one.tung` the category on `𝟙`, whose one object hath
  only its identity. `category_group.tung`, `category_ring.tung`, and
  `category_module.tung` hold the categories of groups, of rings, and
  of the modules over one ring. `set.tung` holdeth the category of sets, whose
  `object` is a `carrier` with the proof `carrier_is_set`; it is complete, and
  its isomorphisms are the bijections. a type may be a group in many ways, so an
  object of the three is a set with its `structure`, whose bundle hath the set's
  as its parent. a ring homomorphism need not keep `one`. all three rest on the
  class `concrete` of `oid/category/concrete.tung`: `object concrete base` saith
  that an object is one of the category `base` with a structure, that `forget`
  leaveth, and that a morphism is known by its `forget_map`. its module proveth
  the category laws and `morphism_is_set` from those of `base`, holdeth the
  bizens of `semigroupoid`, `category`, and `category_set` for every `concrete`,
  and hath the functor `forget_⟶` to `base`, which is faithful. a new category
  of things with structure giveth a bizen of `concrete` alone.
  `category_arrow.tung`, the morphisms from an object to the images of a
  functor, `category_cone.tung`, the cones over a diagram, and
  `category_algebra.tung`, the algebras of a functor, are `concrete` over any
  `category_set`. they prove that a universal morphism, a limit, and an initial
  algebra are an initial arrow, a terminal cone, and an initial object of the
  algebras, and the other way round. `universal`, `limit`, and `algebra~initial`
  keep their own definitions, since those serve `*` too, which is no
  `category_set`. `category_functor.tung` holdeth the category on `A ⟶ B`, whose
  morphisms are the natural transformations. it needeth `B` to be a
  `category_set`: naturality then hath one proof, so its `extend` maketh natural
  transformations with equal components equal, which the category laws rest on.
  `*` is no `category_set`, so functors to `*` have no such category. it is a
  `category_set` itself, so functors to functors have one too. `≅_extend` maketh
  two functors isomorphic from isomorphisms of their objects. `equivalent`,
  `monad`, `⊣`, and `monoidal` are stated for every `category`, `*` among them,
  so they keep laws of components.
- `category_complete` is the class of the categories with a limit of every
  diagram whose shape is small, its `hath_limit`; the shape's levels are the
  class's own. `category_cocomplete` is that with a colimit, its `hath_colimit`,
  and the dual of such a category is `category_complete`, where coproducts and
  other duals are found by `hath_limit`. sets are both: a limit is the set of
  the diagram's families, and a colimit the `quotient` of its members. `*` hath
  no bizen of either: the values of the evident limit of types hold proofs of
  naturality, which are known to be unique for sets alone.
- `concrete/set_closed.tung` maketh sets a `closed` category, with their pairs
  `⊗`, the set of one value `unit`, and their functions `⇨`. sets are no topos:
  the truth values of one universe level are a set one level up.
- `category` doth not ask that morphisms form a set, since `*` is a category
  whose functions need not. `category_set` is the class of those whose
  morphisms do, so that an equality of morphisms hath one proof; a theorem
  that needeth this asketh for it, and every other asketh for `category`.
- `category_univalent` is the class of a `category_set` whose isomorphic objects
  are equal: what the hott book calleth a category, as `category_set` is its
  precategory and `category` a wild category. it asketh for a path of every
  isomorphism, `≅_to_≡`, and that the path carrieth `→1` back to the
  isomorphism, `≅_to_≡_≅`. that the path of an equality's isomorphism is the
  equality followeth, so `≡_to_≅_to_≡` is proved outside the class, and
  `univalence` maketh the equivalence. `limit_unique` maketh the apexes of two
  limits equal, where `limit~unique` maketh them isomorphic in any `category`.
  the category of sets is univalent, and so is the dual of a univalent
  category. `*` is not, being no `category_set`, and a kleisli category may have
  isomorphic objects that differ. groups, rings, and modules have no bizen yet.
- `oid/bicategory.tung` holdeth the class `bicategory`, a non-strict 2-category:
  it addeth 2-morphisms `⇒` between morphisms, with the identity `⇒1`, and with
  `▮` along one pair of objects and `▬` across two. its morphisms have the
  identity `→1` and compose by `○`, and `○_○`, `→1_○`, and `○_→1` are invertible
  2-morphisms, where `category`'s `→·_→·`, `→1_→·`, and `→·_→1` are equalities;
  only 2-morphisms obey equalities. there is no strict class: a strict one would
  ask that two composites of morphisms be equal, and every later law of
  2-morphisms would have to be carried along that equality. composites of
  functors differ in their
  proofs of the laws, so they do not reassociate by computation. the 2-morphisms
  are members of the class, not a category in a field, since a category in a
  field is not found by search; `hom` giveth that category of the morphisms from
  `a` to `b`. `bicategory/functor.tung` holdeth the bicategory of the categories
  whose morphisms form sets, functors, and natural transformations, and
  `bicategory/monoidal.tung` that of one object, `⊗ deoidify unit`, whose
  morphisms are the objects of a monoidal category.
- `bicategory/coherence.tung` holdeth the equations of 2-morphisms that every
  bicategory hath, as the triangles with `→1` first and last, and the steps that
  prove more; a monoidal category hath them through `⊗ deoidify unit`.
  `bicategory/adjoint.tung` holdeth the adjunction `f ⊣ g` of any bicategory, and
  `hom_⊣` of `adjoint_hom.tung` maketh of it an ordinary `⊣` between the
  morphisms from `x` to `a` and those to `b`. so a theorem of adjunctions is
  proved once, for categories, in `oid/category/adjoint.tung`, and a bicategory
  hath it through `hom_⊣`. `to_⊣` of `adjoint_functor.tung` goeth from functors to
  the bicategory. `⊣`, `monad`, and `equivalent` of `oid/category/` are not stated
  by the bicategory of functors, since they serve `*` too, which is no
  `category_set`, and their proofs at each object need no reassociating.
- a dual theorem of adjunctions is proved by `dual_⊣`, which turneth an
  adjunction round: so are `⊣_comonad`, `keep_colimit`, and
  `counit_couniversal`.
- composition is `·` after the arrow it composeth. morphisms of a category
  compose with `semigroupoid`'s `→·`, and `△` composeth them from the other
  side. functions are the morphisms of the category `*`, so `A → B` is `[A; B]`
  and they compose with `→·` too; `combinator.tung` hath neither arrow nor
  composition of its own. `(_ → R)` is the functions into `R`. where `→` or `→·`
  standeth alone, `@(*)` nameth the category. functors compose with `⟶·`, and natural
  transformations with `▮` along one pair of categories, vertically, and with
  `▬` across two, horizontally.
- a functor is a value, as a homomorphism is: `F: A ⟶ B` carrieth
  `F.main`, `F.map`, and their laws, built by `comatch`, so two functors
  between the same categories are told apart and composites are written,
  as `F ⟶· G` and `F dual_⟶`. a natural transformation is a value too:
  `s: F ⟹ G` carrieth `a s.main` and `f s.natural`,
  and a structure whose parts are natural, as an adjunction's
  unit or a monad's `unit`, holdeth them as such values. two with the same
  components may differ in their proofs unless the codomain is a
  `category_set`, so laws about them compare components. `bifunctor.tung` is still a class of three categories: a
  functor from their product, whose `map` taketh a pair of morphisms and
  whose `bimap` taketh the pair's parts apart, and which every bifunctor on
  types is, by a bizen there. `functor_faithful.tung` hath `faithful` and `full`,
  by the injective and surjective functions of `relation/function.tung`, and
  the bundle `full_faithful` of both. fullness is truncated, so `map_⤖` and
  `≅_unmap`, which take a morphism back, need a codomain that is a
  `category_set`. `functor` and `class/functor/` (`contravariant.tung`,
  `bifunctor.tung`, and `profunctor.tung`) are the cases on types, with
  value-first `¨`, `contramap`, `bimap`, and `dimap` that search findeth;
  `F to_⟶`, `F contravariant~to_⟶`, the `bifunctor` bizen, and
  `⇸ to_bifunctor` give the general concepts on types and their dual.
- universal morphisms, cones, and limits are values: `u: b universal F`
  carrieth `u.object`, `u.morphism` from `b` into its image, and `factor`;
  `c: F cone` over a diagram `F: A ⟶ B` carrieth `c.apex`, `c.project`, and
  `c.natural`, and `l: F limit` carrieth its own cone `l.cone` and `factor`,
  which taketh another cone. two values of one such type are told
  apart and compared by `unique`. a dual is the same structure over the duals
  of `dual.tung` and taketh the prefix `co`, as `couniversal`, `colimit`,
  `comonad`, `cokan`, and `coyoneda`; `≅_unmake` bringeth its isomorphism
  back. the final coalgebra of `coalgebra.tung` is `terminal`, the dual of
  the initial algebra `initial` of `algebra.tung`.
- `limit/` holdeth the special limits, each a limit of a diagram from a small
  shape: `object terminal` of the empty diagram from `𝟘`, `a₀ × a₁`, `f
equaliser g`, and `f pullback g`. `terminal`'s shape is the empty category of
  `concrete/zero.tung`; the others share the one shape of `limit/shape.tung`,
  `edge shape`, whose objects are an `a source` for each `a: A` and a `b target`
  for each `b: B`, and whose morphisms are `a edge b` beside the identities, `a₀
= a₁` and `b₀ = b₁`. a product hath two sources, `yea` and `nay`, and no
  target; an equaliser one source and one target with two edges; and a pullback
  two sources with one edge each to one target. the category's laws, the functor
  laws of `shape~diagram`, and the naturality of `cone_make` are proved there
  once. `shape~make` buildeth a limit whose factoring is stated of the sources
  alone, since each target is reached by an edge. each special limit showeth its
  `diagram` and a `make` that buildeth it from its usual parts, and all but
  `terminal` a cone from those parts for `factor`: `fan`, `fork`, and `square`.
  a dual, `initial`, which hath a `make`, an `apex`, and a `factor` of its own,
  `coproduct` of `coproduct.tung`, `coequaliser` of `coequaliser.tung`, or
  `pushout`, is the same limit in the dual category.
- `monic.tung` and `epic.tung` are classes of a morphism, as lean's `Mono`
  and `Epi`: `f monic` cancelleth `f` on the right of a composition and
  `f epic` on the left. each is its own module, as a class module owneth one
  class. the category is a requirement that `f`'s type useth, so it is a
  parameter of the class, which search findeth from `f`'s objects; bizens
  give `→1` and composites, and each module's `split`
  buildeth the dictionary of a morphism with a retraction or a section. both
  name their law `cancel` and their builder `split`, qualified where both are
  seen.
- a monad of a category is the type `monad` of `category/monad.tung`, beside
  the class `monad` of monads on types, so a module that bringeth both giveth
  the first an alias, as `category_monad~monad`. `category/function.tung`
  holdeth the category of functions' instances, among them `to_monad`, the
  monad of functions that a class `monad` giveth. `category/yoneda.tung` is
  the yoneda lemma for a functor `F: object ⟶ *`: `lift_⟹` giveth the natural
  transformation from `a hom_⟶` of a value; on types `F to_⟶` giveth it a
  functor. `category/coyoneda.tung` is the coyoneda lemma, whose
  `F coyoneda~to_⟶` is a functor for any `F`.
- a monad given by `unit` and `bind` is a bizen of `monad_bind`, whose three
  laws are all it proveth. its other bizens are `{ _ ^ monad_bind~to_applicative }`,
  whose functor is within, and `{ _ ^ monad_bind~to_monad }`, as `effect`,
  `fallible`, `hade`, and `freer` do. the applicative is given apart where `F`
  may yield types of a higher level than it taketh, as `freer` doth, since a
  monad's levels are equal and its functor's then too. no bizen giveth it from `monad_bind`
  by itself: its head would be a bare `F`, which search would try for every
  functor. a monad that flatteneth, as `list`, keepeth its own members.
- fallible operations return `option` or `string ∨ A`; nothing throweth.

## algebra

`algebra/` holdeth two families. each parent is required, so
`monoid_·` requireth `semigroup_·` and `hath_one`.

a definition about one structure nameth its type `carrier`, never `A`, in
`algebra/` and wherever else a structure is required. one about a function
between two nameth them `domain` and `codomain`, with `middle` between two
functions, and one about functions into a structure nameth where they start
`domain`. a definition about several, as a module `M` over a ring `R`, keepeth
a letter for each.

- the additive family is `semigroup_+`, `monoid_+` with `zero`, and `group_+`
  with negation `-` from `hath_-` (law `+_-`). the multiplicative family is
  `semigroup_·`, `monoid_·` with `one`, and `group_·` with inverse `/` from
  `hath_/` (law `·_/`). `hath_-` and `hath_/` each hold one unary inverse and
  no binary form.
- binary forms are named for what they do, left to right: `b -+ a` negateth
  `b` then addeth `a`, so it is `a` less `b`, and `b /· a` reciprocateth `b` then
  multiplieth by `a`. `a +- b` addeth `b` negated, `a + (b -)`, and `a ·/ b`
  multiplieth by `b`'s reciprocal, `a · (b /)`; where `·` commuteth not, these
  differ from the first two. all four are plain functions beside their classes,
  `-+` and `+-` in `hath_negate.tung` and `/·` and `·/` in
  `hath_reciprocate.tung`, so no type defineth them, and `-+_+` and `/·_·` unfold
  the first of each by `=1`. `p =·/ q` and `p =/· q` are the same forms for
  equalities, and `p ≡·/ q` and `p ≡/· q` for paths. write them for the longer forms, save where a law is
  about the unary inverse itself, as `+_-` and `·_/`. `group_add.tung` and
  `group_multiply.tung` prove `-+_cancel` and `/·_cancel`. `ℕ` hath no negation, so its subtraction that
  stoppeth at zero is `∸`.
- numbers multiply with `·`, and lists, strings, sets, `option`, `unempty`,
  functions, and the `lower` and `upper` wrappers combine with `·` too. `…·`
  foldeth a collection in the multiplicative family and `…+` in the additive family. boolean
  conjunction is `𝟚 lower` and disjunction `𝟚 upper`. the `first` wrapper of
  `A option` keepeth the first value that is not `none`, `reverse` swappeth
  the operands of any `semigroup_·`, `monoid_·`, or `group_·`, so that
  `(A first) reverse` keepeth the last, and `multiplicative` turneth `+`, `zero`, and `-` into
  `·`, `one`, and `/`. each wrapper is a type rather than a second operation on
  `monoid_·`.
- `semiring` requireth `monoid_+` and `monoid_·`. `ring` requireth `semiring`
  and `group_+`, and addeth no law: the two parents share one `monoid_+`, so a
  ring reacheth `+` through one dictionary, as pointwise function rings and
  modules need. a concrete ring commonly giveth its negation laws in a `group_+`
  bizen, and its `ring` bizen is empty. `module` is an additive `group_+` a ring
  acteth on by `∘`. the ring is an input, `[R, M: *; @: R ring; *]`, and no
  parent, so two modules in one theorem are over one ring, which the first
  `@: R module M` bindeth unwritten. every ring is a module over itself.
  `normed` addeth the norm laws over a totally ordered scalar ring and giveth
  every normed module a `hath_distance` bizen by the norm of a difference, which
  `ℚ` inhabiteth; `banach` addeth limits of regular cauchy sequences stated over
  `hath_distance`, and `hilbert` tieth the norm to `hath_inner`.

## naming and style

- `af ¨ f` of `class/functor.tung` is `f` of each value in `af`, for a list, an
  option, an effect, or any other `functor`, with the laws `¨_→1` and `¨_¨`.
  `map` is the word where no value is put through: `F.map` of a functor of
  categories giveth a morphism for a morphism, and `quotient~map` a function
  between quotients.
- `c ≬ a b` of `calculus/derivative.tung` saith that `c` lieth from `a` to `b`,
  the ends among them, and `≬_tight` of `rolle.tung` that it is neither end.
- a class that nameth one member and stateth no law is `hath_x`, after that
  member: `hath_+`, `hath_⊑`, `hath_≍`, `hath_zero`. a lawless class of
  several members is named for what they share, as `catamorphism` for `gather₀`
  and `gather₁` and `elementary` for the elementary functions, never `hath_`
  of a non-member. a class with laws, or combining lawful parents, is named for
  its structure, as `monoid_+` or `order_total_decidable`.
- declared names follow [`AGENTS.md`](../AGENTS.md#writing-rules). module paths
  keep ascii spellings: `+`, `-`, `/`, `·`, `÷`, `%`, `⌊`, `⌈`, `≤`, `⊑`, `⊓`, `⊔`, `⟂`,
  `⊤`, `=`, `≍`, `∋`, `⟶`, and `‖` are `add`, `negate`, `reciprocate`,
  `multiply`, `divide`, `divide_remainder`, `floor`, `ceiling`, `order`, `order_computed`, `meet`,
  `join`, `bottom`, `top`, `equal`, `equal_computed`, `contain`, `functor`, and
  `norm`, so `hath_+` liveth in `hath_add.tung`, `≍_to_=` in
  `equal_computed_to_equal.tung`, `⟶` in `category/functor.tung`, and `hath_‖`
  in `hath_norm.tung`.
- `computed` nameth a boolean operation, which need obey no law, beside the
  proposition of the bare name. `decidable` nameth a class of a boolean relation
  with its laws, as `order_decidable` and `order_total_decidable`.
- a shown name is read qualified, so it repeateth no module name:
  `collection/set.tung` showeth `put`, read `set~put`. a host binding taketh that
  name directly, with no second alias.
- a conversion between types is a bizen of `hath_to`, not a named function.
  `ℕ hath_to ℤ` turneth a `ℕ` into a `ℤ`, and its bizen defineth `convert`.
  a call useth `to`, whose first implicit input is the target, so it nameth
  the target alone: `n to @ℤ`, `s to @(unicode list)`. the member's own
  accessor taketh the class's inputs in class order, so `convert @ℤ` would
  name the source. a conversion that may fail hath an `option` target, as
  `ℤ hath_to (ℕ option)`. a conversion whose result type dependeth on its
  input, as `vector~from_list`, stayeth a function, and a host binding in
  `_foreign.tung` keepeth its host name.
- in a module that declareth `hath_to` bizens, its bizens call the private
  conversion helpers by name, not `to`: bizens of one class are not ordered
  against each other, and a cycle through a class member is ordered by names
  alone, so a bizen may be checked before the one whose `convert` it
  reacheth.
- a let whose body is one single-row lambda bindeth its inputs in the header:
  `let +_+: [f, g, h:;] ^ …`, not `let +_+ ^ {f, g, h ^ …}`. the lambda
  stayeth only where a header would need a type the lambda inferreth, as a
  pattern input after implicit type inputs, `{@B ^ {entries from_list ^ …}}`.
- a let whose body is a one-row match on its inputs destructureth them in the
  header: `let divide_step: [e: ℕ; q ⸴ r: ℕ ∧ ℕ; ℕ ∧ ℕ]`, not `p: ℕ ∧ ℕ` with
  `match p { q ⸴ r ^ … }`. an input keepeth its name only when a later slot
  or the result nameth it.
- a header leaveth out an input that a requirement bindeth by naming it:
  `[@: A order_total_decidable; a: A; …]`, not
  `[@A: *; @: A order_total_decidable; a: A; …]`, and `[@: object category; …]`, not `[@object: *; @: object category; …]`.
  an input stayeth when leaving it out would change the order of written `@`
  inputs, as `@B: *` in `to: [@B: *; @: A hath_to B; …]`, or when the
  requirement nameth it only inside a larger argument, as `@F: [*; *]`
  before `(F coyoneda) functor`.
- a requirement that three or more headers of a file begin with is shared by
  `have` after the brings, as `have R continuum`, in the order the headers would
  write it. it is left written where another header of the file nameth the
  same input but must not take it.
- a bracket leaveth out a requirement that another of its requirements
  inheriteth: `hilbert` nameth `R banach M, R hath_inner M`, not also `R normed M`, and
  `[@: F monad; …]`, not also `@: F functor`. each written one is a dictionary
  of its own, so a repeated one giveth a second, unrelated copy.
- a bizen's member is written in the bizen, not as a named let that the member
  only repeateth. a helper is kept when it calleth itself, which a member
  cannot, when `foreign` bindeth it, or when another declaration useth it.
- a let whose named inputs are matched at once is a case function over bare
  slots: `let f: [ℕ; ℕ; ℕ] ^ {m, 0 ^ m, …}`, not
  `let f: [m, n: ℕ; ℕ] ^ match n {…}`. an input keepeth its name when the
  type nameth it, as in a proof `[a: ℕ; (a ⊑ a) = yea]`.

## law proofs

the library hath no `sorry`. proofs use computation, constructor cases, or
checked induction; a bizen assuming a law with `sorry` would be reported, and
checking it would not establish the law. the
[class rules](../tongue/dependent.md#classes-and-bizens) specify law checking,
and [proof checking](../tongue/language.md#proof-checking) auditeth a theorem
or a declaration applying a chosen bizen's law.

- a class stateth no law that followeth from its other laws and its parents. the
  class's module proveth it instead, as a shown theorem, so no bizen giveth it:
  `-_+` in `group_add.tung`, `/_·` in `group_multiply.tung` and
  `ring_division.tung`, `→/_→·` in `groupoid.tung`, and `⟂_open` in
  `topology.tung`.
- an associativity law equateth the form nested to the left with the form
  nested to the right, in that order:
  `((a + b) + c) = (a + (b + c))`, as `+_+`, `·_·`, `⊓_⊓`, `→·_→·`, `⊗_⊗`, and
  `bind_bind` do.
- the library hath two equalities. `=` in `equal.tung` computeth on `=1`;
  paths in `homotopy/path.tung` give function extensionality and univalence, and
  `equal.tung` reacheth extensionality for `=` through them. a proof that
  coerceth along `=` doth not compute to `=1`.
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
  [`class/equal_computed_to_equal.tung`](class/equal_computed_to_equal.tung).

### assumptions

every assumption is a listed `axiom`, and every `ℚ` and `ℝ` law useth
none. the axioms left are about opaque host types, which paths do not
reach:

- [`effect.tung`](effect.tung) assumeth the monad laws of the host's
  `effect_unit` and `effect_bind`.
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
| `option`, `either`, `tuple`       | `option`, `∨`, `∧`                                | sums and products are library inductives                                           |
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
