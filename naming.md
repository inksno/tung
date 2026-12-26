# naming

audience: ai agents that name things in tung. purpose: how to choose a word
for a concept, and the words tung useth where they differ from the common
term. the rules hold for object-language names, keywords, host keys, `.tung`
paths, and library comments.

## choosing a word

- use an existing word with a germanic root when it naturally nameth the
  concept, as `next`, `leftover`, or `sift`.
- otherwise use the common word, whatever its root: `type`, `class`,
  `effect`, `function`, `axiom`, `proof`, `integer`, `map`.
- a concept with a standard mathematical symbol taketh the symbol where it is
  free and hath one meaning, as `∏`, `×`, and `⌊`. where a type is a lattice,
  its meet, join, and least value are `⊓`, `⊔`, and `⟂`, with no names of
  their own, as for `set` and `powerset`. an abbreviation such as
  `ker` or `det` is no symbol: write the word.
- a word the table below doth not list taketh its common spelling. a listed
  word may yet be replaced by its common term; once replaced, do not bring
  the old word back.

a name never saith `left` or `right`: those name a side of the page, which
a reader of a right-to-left script seeth the other way round. name the
order or the role instead:

- an operand or a side of a law is `former` or `latter`, as
  `lemma_ℕ_⊑_⊔_former`, or the name spelleth the expression in term order,
  as `zero_+_≈` and `+_zero_≈` or `·_⊑_nonnegative` and `nonnegative_·_⊑`.
- a search tree's children are `low` and `high`, by their keys.
- of two maps between two places, one goeth `forth` and the other `back`,
  as an equivalence's or an isomorphism's `forth` and `back`.
- a direction of folding or association is the order of its terms, as
  `<{` and `>{`.

prose may still use a fixed term of the literature, as `left adjoint`, beside
the name.

a name useth the plain verb, as `gather`, `negate`, and `sift`, unless it
must tell the agent, the patient, or the event apart. a proposition may take
the verb's `-eth` form, as `p holdeth` and `q representeth u d`. an agent adjective,
describing the one who doeth, taketh `-and`; and an event
or an action taketh `-ing`. `-and` and `-ing` never stand for
each other. a patient is named by its past participle, as `sifted`.

## words for laws and relations

one concept taketh one word across the library:

- a law that an operation's operands trade places is `_commute`, as
  `+_commute` and `distance_commute`; a law that a relation's sides trade
  places is `_symmetry`, as `symmetry` for `=` and `≈_symmetry`.
- a law that only one value hath a property is `_unique`, as `zero_unique`
  and `factor_unique`.
- the unary inverse of `·` where `+` standeth beside it is to reciprocate,
  as `/`, `ℝ`'s `reciprocate`, and `ℚ`'s `reciprocate_ℚ`; an inverse with no
  such pair, as in a groupoid or an equivalence, is to invert.
- what goeth between two objects of a category is a `morphism`, in names and
  prose alike, as `u.morphism` of a universal morphism `u`; `➝` giveth a
  category's morphisms. `arrow` nameth only the symbol `→` of a function
  type.
- a boolean order, which a program decideth, is `⊑`, with `⊏` its strict form.
  an order that is a proposition is `≤`, with `<` its strict form, as in
  `order` and a `continuum`, and `<` on `ℕ`. the meet and the join of a
  lattice are `⊓` and `⊔`. prose and proof names say `below`, and `above` for
  the converse.
- a proof argument that is an equality, or an equality at every input, is
  `equal`, and a name for values that are equal saith `equal`, never `same`.
  the kronecker delta is `kronecker`, in `finite/natural_below_sum.tung`.
- extensionality is `extend`.
- a conversion between types is a `hath_to` bizen, whose member is
  `convert`, and a call useth `to`, naming its target: `n to @ℤ`. a law
  about one nameth `to` in term order, as `to_+`; a private helper behind
  one is `a_to_b`, as `ℕ_to_ℤ`.

## placeholder names

a value whose name carrieth no meaning taketh a letter from the start of the
alphabet: `a`, `b`, `c`, `d`, not `x`, `y`, `z`, `w`. this holdeth in code,
examples, documents, comments, and the names the checker invents when it
rendereth a type.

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
  `main_positive`. where the name saith it not, the value hath a name of its
  own, as the `radius` of `far` and the `preimage` of `fibre`; so doth each of
  several values, as a functor's `object` and `map`.
- a name with a meaning beateth a letter: `width`, `count`, `seen`.

## words that differ from the common term

| common term    | tung     |
| -------------- | -------- |
| absorb         | swallow  |
| change         | tweak    |
| condition      | kilter   |
| default        | fallback |
| eliminate      | recur    |
| example        | byspel   |
| exchange       | trade    |
| filter         | sift     |
| fixed          | fast     |
| fold           | gather   |
| identity monad | bare     |
| instance       | bizen    |
| language       | tongue   |
| record         | bundle   |
| remainder      | leftover |
| remove         | rid      |
| result         | outcome  |
| second         | other    |
| separate       | shed     |
| single         | onefold  |
| state          | hade     |
| strict         | tight    |
| structure      | building |
| successor      | next     |
