# naming

audience: ai agents that name things in tung. purpose: how to choose a word
for a concept, and the words tung useth where they differ from the common
term. the rules hold for object-language names, keywords, host keys, `.tung`
paths, and library comments.

## choosing a word

- a concept with a standard mathematical symbol taketh the symbol where it is
  free and hath one meaning, as `∏`, `×`, `⌊`, and `⌈`. where a type is a lattice,
  its meet, join, and least value are `⊓`, `⊔`, and `⟂`, with no names of
  their own, as for `set` and `powerset`. an abbreviation such as
  `ker` or `det` is no symbol: write the word.
- a word the table below doth not list taketh its common spelling. a listed
  word may yet be replaced by its common term; once replaced, do not bring
  the old word back.

a name never saith `left` or `right`: those name a side of the page, which
a reader of a right-to-left script seeth the other way round. name the
order or the role instead:

- two things that stand as a pair are `fore` and `hind`: the operands or sides
  of a law, as `⊓_≤_fore`, two hypotheses of one shape, or a bundle's
  two halves. a law's name spells the expression in
  term order, as `zero_+_≈` and `+_zero_≈` or `·_⊑_0≤` and `0≤_·_⊑`.
- a search tree's children are `low` and `high`, by their keys.
- of two maps between two places, one goeth `forth` and the other `back`,
  as an equivalence's or an isomorphism's `forth` and `back`.
- a direction of folding or association is the order of its terms, as
  `<{` and `>{`.

prose may still use a fixed term of the literature, as `left adjoint`, beside
the name.

a name useth the plain verb, as `gather`, `negate`, and `sift`, unless it
must tell the agent, the patient, or the event apart. a verb that saith
something taketh its `-eth` form, as the next section telleth. an agent adjective,
describing the one who doeth, taketh `-and`; and an event
or an action taketh `-ing`. `-and` and `-ing` never stand for
each other. a patient is named by its past participle, as `sifted`.

## parts of speech

a name is read in its place, as `a name b`. a phrase that nameth a thing giveth
a term or a type, and a phrase that saith something giveth a proposition or a
boolean, which are named alike. the match is loose: a name that readeth well
beateth the table.

| what it giveth                              | part of speech                              | examples                             |
| ------------------------------------------- | ------------------------------------------- | ------------------------------------ |
| a value                                     | noun                                        | `identity`, `A determinant`          |
| a function that maketh or changeth, effects | plain verb                                  | `l reverse`, `a reciprocate`, `read` |
| a type whose values are used                | noun                                        | `A list`, `f subcover p`             |
| a proposition or boolean of one thing       | adjective, or intransitive `-eth`           | `p prime`, `b holdeth`               |
| a proposition or boolean of several         | transitive `-eth`, adjective or preposition | `l containeth a`, `a apart b`        |
| either of these, by a noun                  | `is_` and the noun                          | `p is_subgroup`, `c is_area f a b`   |

- `is_` is for a noun, or for a word that is already a constructor, as
  `is_empty`, `is_some`, and `is_inject₀`. an adjective or a verb taketh none.
- what `is_` speaketh of standeth first: `c is_area f a b` saith that `c` is the
  area.
- `given_` and a noun saith that what cometh after is that noun of what standeth
  first: `f given_limit l` saith that `l` is the limit of `f`.
- a bundle whose fields are taken and used is a noun, as `subcover` and
  `combination`. one that is evidence alone is named as a proposition, as
  `is_subgroup` and `is_equivalence`; an adjective may name either.
- a predicate that is mostly passed on whole, as a part of a type, is a noun, as
  `f kernel` and `act stabiliser a`.
- what hath the type `A is_set` is named `A_is_set`, with the `is_` kept, be it a
  proof argument, a field, or a theorem: `main_is_proposition`,
  `kernel_is_subgroup`. of a list the word is `are_`, as `l are_prime`.
- a name writeth the symbol its statement useth and not its word, as
  `Σ_0≤`, `within_+`, `¬_0≤`, and `one_≠_zero`. the word
  is for a function that hath it for its name, as `multiply_adjugate`.
- that a value is at least `zero` is `a 0≤`, and that it is above it is `a 0<`,
  alone and as a term: `0<_to_0≤`, `main_0<`. a name may begin with digits, so
  `0≤` is one name; the constructor of `ℤ` stayeth `nonnegative`.
- an adjective followeth what it qualifieth, in a noun as in a theorem:
  `divisor_least`, `kernel_normal`, `image_compact`. `is_` may stand between
  where the name is else unclear. it cometh first only where it is no qualifier:
  in the statement's own term order, as `0<_+`; as the concept whose law
  it is, as `independent_unique`; and in a conversion, as `hausdorff_to_frechet`.
- a private name taketh no mark of being private or a proof: the missing `show`
  and its type say so. where its name would be one the file already hath or
  useth from another, it saith more, as `limit_scale_open` beside
  `limit_scale`, or the other is read qualified, as `semiring~+_commute`. a
  bizen's member may be named like the proof that it taketh.
- a law that telleth how a concept goeth through an operation taketh the bare
  word, as `limit_+`, `+_coset`, and `contain_first`.
- symbols, classes, and the settled words of category theory are free of this,
  as `∣`, `ring`, `monic`, and `terminal`.

## words for laws and relations

one concept taketh one word across the library:

- a relation taken as an input is `∼`, and a second one `∼′`, where it is an
  equivalence or what a quotient is taken by. an order, or a relation that is
  only wellfounded, is not.
- a law that an operation's operands trade places is `_commute`, as
  `+_commute` and `distance_commute`.
- a relation or an arrow that a sign spelleth taketh `1`, `·`, and `/` after
  that sign, as a group hath `1`, `·`, and `/`: `1` is what every value beareth
  to itself, `·` joineth two end to end, and `/` turneth one round. so `=1`,
  `=·`, and `=/` are the proofs of `=`; `≡1`, `≡·`, and `≡/` the paths; `≤1`
  and `≤·`, `⊑1` and `⊑·`, `≈1`, `≈·`, and `≈/`, `<·`, `∣1` and `∣·`, `⤖·`, and
  `≅/` the same of other relations; `→1`, `→·`, and `→/` the morphisms of a
  category or groupoid, `⟶1` and `⟶·` functors, and `⟹1` and `⇒1` the
  identities of natural transformations and of the 2-morphisms of a bicategory.
  these two compose in two ways, so each way hath its own sign and no `·`: `▮`
  vertically and `▬` horizontally. the morphisms of a bicategory compose by `○`,
  not `→·`, since they associate only up to a 2-morphism. the values that the
  proofs join are implicit, as in `p ≤· q`. a lemma about them writeth the sign,
  as `≡·_≡1` and `→/_→·`. where `·` joineth two different relations it standeth
  between them: `ab <·≤ bc` proveth `a < c` of `a < b` and `b ≤ c`.
- a relation that a word spelleth hath the words, `_reflect`, `_transit`, and
  `_symmetry`, as `near_transit`, and so doth a law that is no such operation,
  as `-+_transit`, an equation between differences. a private proof that
  recurreth taketh its values explicitly, since recursion followeth no implicit
  input, and hath the word too: `a ⊑_transit b c ab bc` giveth `ℕ` its `⊑·`.
- `¨` putteth what standeth before it through the function after it: `l ¨ f`
  the values of a list or of any other `functor`, `p =¨ f` a proof of `=`, and
  `p ≡¨ f` a path. `F.map` of a functor of categories is a word, since it giveth
  a morphism for a morphism. `∘` is not used so, since bare `r ∘ a` scaleth,
  with the scalar first.
- a value cometh before the function it is given to, so a function that taketh
  both hath the value first and the function after, then the function's laws:
  `l ¨ f`, `t out B_is_set f respect` and `t map f respect` of a quotient,
  `a wellfounded_recur founded step`, `p image f` and `p preimage f` of a subset,
  and `k act A` of a matrix. `a map₂ b f` hath both values first. a statement about a function
  hath that function as its subject and first, as `f continuous a b`, and a type
  keepeth last the input that a functor of it varieth, as `F coyoneda a`.
- `∅` is the value with nothing in it that `‥` buildeth on, of lists, vectors,
  and written-out polynomials, and in a law's name, as `·_∅`. the least value of
  an order is `⟂`, also of sets and bags, and the type with no value is `𝟘`. the
  question is a word, `is_empty`.
- `=·/` and `=/·` join one proof to another turned round.
- a law that only one value hath a property is `_unique`, as `zero_unique`
  and `factor_unique`.
- the unary inverse of `·` where `+` standeth beside it is to reciprocate,
  as `/`, `reciprocate` of `ℝ` and of square matrices, and `ℚ`'s
  `reciprocate_ℚ`; an inverse with no such pair, as in a groupoid or an
  equivalence, is to invert.
- `reciprocate` is the verb, for a function that giveth a value and for the laws
  that write it, as `·_reciprocate`. `reciprocal` is the adjective, for a
  proposition and for what is said of the value, as `s reciprocal`,
  `fore_reciprocal`, and `reciprocal_0≤`.
- a law that taketh `(a f) = (b f)` to `a = b` is `f_injective`, as
  `next_injective`, whether or not it is stated by `injective`. for an operation
  of two sides it is `_cancel`, as `+_cancel`. `inject` only putteth a value in,
  as `inject₀`.
- `a_nonzero`, or `nonzero` alone, is a proof of `a ≠ zero`; `apart` is for any
  other two values that differ.
- a proof whose name carrieth no meaning is `held`; one of an equality may be
  `equal`, and one of a law is `law`. `ok` is only an outcome.
- a law that moveth one operand past another in a chain is `_commute_fore` or
  `_commute_hind`, by the pair it exchangeth, as `·_commute_hind` for
  `(a · b) · c = (a · c) · b`. `swap` exchangeth a pair, two sums, or two rows.
- what goeth between two objects of a category is a `morphism`, in names and
  prose alike, as `u.morphism` of a universal morphism `u`; `→` giveth
  them, functions among them. `arrow` nameth only that symbol.
- a boolean order, which a program decideth, is `⊑`, with `⊏` its strict form.
  an order that is a proposition is `≤`, with `<` its strict form, as in
  `order` and a `continuum`, and `<` on `ℕ`. the meet and the join of a
  lattice are `⊓` and `⊔`. prose and proof names say `below`, and `above` for
  the converse.
- a proof argument that is an equality, or an equality at every input, is
  `equal`, and a name for values that are equal saith `equal`, never `same`.
  the kronecker delta is `kronecker`, in `finite/natural_below_sum.tung`.
- extensionality is `extend`. `agreeth` is a relation: being equal at every place.
- what is left by division is the `remainder`; `leftover` is what is left of a
  list or of anything else.
- a sequence whose values draw together is `cauchy`.
- a proof about one part of a bundle nameth that part first, as `main_0<`,
  `main_injective`, or `remainder_bounded`.
- a module of one bundle calleth what buildeth it `make`, read `size~make`.
  so doth a file that maketh only one thing, whatever else is in it, read
  `polynomial~make` and `set_list~make`. where a file maketh several, each is
  the thing, then `make`: `cone_make` beside `make`, `mesh_make`, `fine_make`.
  `make` standeth first only in a law of a `make`, as `make_unmake`.
- the dual of a concept taketh the prefix `co`, in its name and its file's, as
  `colimit`, unless it hath a name of its own.
- a conversion between types is a `hath_to` bizen, whose member is
  `convert`, and a call useth `to`, naming its target: `n to @ℤ`. a law
  about one nameth `to` in term order, as `to_+`; a private helper behind
  one is `a_to_b`, as `ℕ_to_ℤ`.

## placeholder names

a value whose name carrieth no meaning taketh a letter from the start of the
alphabet: `a`, `b`, `c`, `d`, not `x`, `y`, `z`, `w`. this holdeth in code,
examples, documents, comments, and the names the checker invents when it
rendereth a type. a point of the line or the plane, in `library/calculus/` and
with the complex numbers, keepeth `x`, `y`, `z`, and so doth the unknown of a
polynomial.

- a list taken whole is `l`, or `l₀`, `l₁` when there are several; a list
  taken apart is `a ‥ a…`, `b ‥ b…`, so its head needeth no name until it is
  beheaded. a matched value's fields are `a′`, `b′`.
- numbering starteth at `₀`. values that share one role, as the terms of a
  sum or the two sides of an equation, are `a₀`, `a₁`, `a₂`. a few values
  that each come from the one before, as a predecessor or a doubled index,
  are `a′`, `a″`, `a‴`, `a⁗` after `a`, and no mark is skipped: `a″` needeth
  `a′`, so a lone derived value is `a′` however far it lieth from `a`. a lone
  value taketh no mark. a subscript that counteth arguments, as `lift₂`, is a
  count, not an index.
- functions are `f`, `g`, `h`; types are capital latin letters taken in
  order, `A`, `B`, `C`, and a value never taketh a capital name. a mnemonic
  letter may stand outside the order: `F`, `G`, `H`, `K` for type functions
  and functors, `R` for a ring, `M` for a module, `I` for an index, and `E`
  for an error. a type with a role of its own taketh a lowercase word
  instead, as `object` for the objects of a category. greek letters name no
  parameter.
- conventional letters keep their meaning: `m`, `n`, `k` for numbers, `p`, `q`
  for proofs or quotients, and a field name such as `key` or `leftover`.
- a bundle of one value and laws about it calleth the value `main` where the
  bundle's name saith what the value is, and a law that nameth the value useth
  that name too: a homomorphism hath `main` and `+_main`, a `radius` `main` and
  `main_0<`. where the name saith it not, the value hath a name of its
  own, as the `radius` of `far` and the `preimage` of `fibre`; so doth each of
  several values, as a cone's `apex` and `project`. a functor's function on
  objects is its `main`, beside `map` on morphisms.
- a name with a meaning beateth a letter: `width`, `count`, `seen`.

## words that differ from the common term

| common term         | tung     |
| ------------------- | -------- |
| absorb              | swallow  |
| change              | tweak    |
| condition           | kilter   |
| default             | fallback |
| eliminate           | recur    |
| example             | byspel   |
| exchange            | trade    |
| filter              | sift     |
| fixed (the keyword) | fast     |
| fold                | gather   |
| identity monad      | bare     |
| instance            | bizen    |
| language            | tongue   |
| record              | bundle   |
| remove              | rid      |
| result              | outcome  |
| separate            | shed     |
| single              | onefold  |
| state               | hade     |
| strict              | tight    |
| structure           | building |
| successor           | next     |
