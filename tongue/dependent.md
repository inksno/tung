# dependent tung design

audience: agents. purpose: how the checker realiseth the language: the
dependent core, elaboration, inductive families, pattern compilation, instance
search, and the logical boundary. each section stateth its algorithm,
rejection cases, and limits. [`language.md`](language.md) owneth what a
program author writeth and observeth, and this document linketh to it rather
than restating it. [`todo.md`](../todo.md) tracketh remaining work.

## implemented core

`Tung.Core` provideth a checked dependent lambda calculus, following
[lambda pi](https://www.andres-loeh.de/LambdaPi/) for products and the
[lean inductive rules](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)
for generated eliminators. its api is `infer`, `check`, `define`,
`validate`, and `normalise`; `defineInductive` checketh rigid declarations and
`inferInductive` first generaliseth valid universe constraints, with
`defineInductives` and `inferInductives` for mutual groups. applications keep
their visibility: inserting omitted source arguments belongeth to elaboration,
and runtime erasure is separate.

### terms and conversion

- one `Term` representeth universes, dependent products, annotated lambdas,
  applications, local bindings, and globals. locals use de bruijn indices and
  semantic neutrals stable levels.
- conversion useth beta reduction, local substitution, transparent
  definitions, function eta, structure eta, and exact universe equality; there
  is no cumulative subtyping.
- structure eta holdeth for a family with one constructor, no indices, and no
  field that nameth a family of its group, as lean's structures, and so for a
  fieldless one such as `𝟙`. a saturated constructor application equaleth any
  term whose fields equal its fields, compared after the structural cases, and
  an eliminator of such a family reduceth on a neutral that no hole blocketh by
  passing its fields as `Field` projections. the unifier useth the rule only
  against a rigid neutral, so a hole is still solved by assignment. a recursive
  family is excluded, since eliminating its neutral child would unfold without
  end.
- when such a family hath no fields, any two of its values are equal, as
  lean's unit-like structures, so `[a: 𝟙, b: 𝟙, a = b] ≔ reflect` holdeth.
  only types can tell this, so it is the last resort: where kernel conversion
  or the unifier would report a mismatch, or would fail to equate two
  applications part by part, it infereth both sides' types, with the context
  grown under each binder, and accepteth two values of a fieldless family.
  that inference keepeth no constraint or hole solution.
- evaluation is glued. a transparent global applied to arguments stayeth
  folded and unfoldeth only when forced. public results are forced at the
  head, except an application's argument, which only instantiateth the
  codomain and stayeth folded, so checking `t manyhood` computeth no closed
  `t`. folding changeth no equality. motives, inferred codomains, hole
  telescopes, stored annotations, lambda domains, the domains of a match's
  methods and reverted inputs, a case function's input domains, the binders
  of a built motive or trivial method, the parameters a split passeth to its
  eliminator, a match's bound fields and scrutinees, refined aliases, the
  term whose type decideth a fieldless family's eta rule, and the two sides
  of a type mismatch message keep definitions folded. a method's domain may
  be the whole goal, whose normal form unfoldeth every definition in it: one rational lemma's grew to 1.8 million nodes, and one real field's
  type to 46 million. the holes an equation or a requirement's type nameth,
  and the inputs a match reverteth, are read from folded forms too: a
  definition is closed, so its unfolding addeth no hole and no local. whether
  a parameter nameth an index local, or a structural input's type nameth an
  input, is read from the folded form first, and from the normal form only
  when the folded one nameth it: a real parameter such as `zero @ℝ` holdeth
  its whole regularity proof in normal form.
- a declared type is stored as written, as lean's are: a definition whose
  value is a type former unfoldeth, so a telescope, a class, and a family shew
  their heads, and every other definition stayeth by name. a lemma about
  rational products thus keepeth `a · b` rather than the case trees of `·`,
  `ℤ`, and `ℕ` beneath it, which made one such type 77,857 nodes instead of
  35, and every use unify them.
- kernel conversion compareth the two folded quotations by structure, as
  lean's kernel compareth arguments before it unfoldeth, so equal parts of
  two large applications are never unfolded. a pair that differeth, the
  smallest whose parts are not equal by congruence, hath both heads unfolded
  and is compared again; a pair that unfolding leaveth unchanged is compared
  by normal forms. two occurrences of one constant agree by structure only
  when their levels are already equal, since a definition's levels may vanish
  when it unfoldeth; others unfold, and normal forms oblige the levels of what
  remaineth.
- an unfolding instantiateth the definition's universe arguments lazily, so
  evaluation walketh only the parts of the body it reacheth: one method of a
  dictionary, not every proof beside it. the kernel hath checked that a
  stored body's levels are in range and solved.
- an eliminator reduceth once on its whole spine, both when an application is
  evaluated and when a stuck neutral is forced again. a shorter prefix is
  stuck and a longer one waiteth on the same scrutinee, so reducing each
  prefix in turn would only repeat the check. a neutral headed by a local or
  an inert constant is never forced again. a host binding or a hole still
  reduceth prefix by prefix, since either may compute at an exact arity.
- display quotation unfoldeth a definition only to reach a constructor,
  literal, record, or variable, and showeth a stuck elimination equal to an
  enclosing definition applied to the eliminated child as that application.
- public normalisation checketh its input first; raw NBE is private.
- only checked, closed declarations enter the environment. transparent globals
  are ordered and cannot reference themselves; there is no general recursion.
  inductive families, constructors, and eliminators are checked and inserted
  together. named assumptions and trusted host constants extend the axiom-free
  fragment under the [logical boundary](#logical-boundary); host constants
  enter only through the [catalogue](#effects-and-host-bindings).

### universes

- `Sort u : Sort (u + 1)`, and a product of domain `Sort u` and codomain
  `Sort v` inhabiteth `Sort (max u v)`.
- levels are never written. each surface `*` and global universe argument
  getteth a fresh level hole; direct hole equations are solved, and remaining
  holes become universe parameters qualified by their constraints. a program
  needing a relation inference cannot find is rejected.
- a value's hole that its type lacketh taketh its least value, the maximum of
  its lower bounds or zero, when every constraint with it on the right is a
  plain lower bound, as `a + 1 ≤ ?u`. every other constraint hath it only on
  the left, where a smaller level still holdeth, so the substitution keepeth
  exactly the relations among the remaining atoms. otherwise each proof would
  export the parameters of every constant it useth and each user would copy
  them: one rational lemma had grown 692,672 parameters. a type or type
  family keepeth every hole, since its unfolding appeareth in other types,
  where a fixed level could fail a later conversion. a hole under a maximum on
  the right also stayeth a parameter: lowering it would strengthen the
  constraint.
- maximum constraints keep their alternatives: inference never guesseth a
  branch. generalisation discardeth tautologies by the same canonical atom
  comparison as insertion.
- each global application instantiateth and checketh its exported constraints.
  a declaration's obligations share prepared assumption clauses and atoms. a
  conclusion clause holdeth when every alternative of one assumption clause
  hath a weaker counterpart in it; otherwise the exact solver refuteth its
  negation, keeping disjunctions and both directions of equality.
- the exact solver useth difference constraints with negative-cycle detection.
  a new edge restarteth bellman-ford from the current feasible assignment,
  which every older edge satisfieth: only the new edges are relaxed first,
  then only the edges leaving a vertex that changed. it
  accepteth an assignment satisfying every remaining clause before branching,
  rejecteth a maximum clause whose every alternative contradicteth the fixed
  graph, and skippeth clauses the assignment satisfieth. maximum constraints
  may still need exponential search.
- inconsistent constraints are rejected before normalisation proceedeth. the
  checker keepeth the constraint set's atoms and simplified clauses, a
  satisfying assignment, and the edges it was built on. a new constraint the
  assignment satisfieth is accepted at once. a violated one first extendeth
  that solution with its own edges and searcheth the disjunctive clauses from
  there; only when that faileth is the whole set solved again, from the last
  assignment, so no satisfiable set is rejected.
- the kernel rechecketh generalised terms with rigid parameters and proveth
  every generated obligation from the declared assumptions.

### logical boundary

the pure core is a fragment of predicative intensional dependent type theory
with universe polymorphism, strictly positive inductive families, and closed
records. `Sort 0` is an ordinary data universe, not an impredicative `Prop`,
and inference never permitteth `Sort u : Sort u`. recursion goeth through
checked eliminators; runtime effect loops do not reduce in conversion.

`sorry: [@α: *, α]` can inhabit an empty type, so the language with
unrestricted `sorry` is inconsistent as a proof system, and a runtime failure
doth not repair that. checking accepteth terms under it;
[checking](language.md#checking) stateth how `--check` reporteth it and
`--no-sorry` rejecteth it. a host binding is trusted as a program and not
reported by `--check`. an `axiom` is a named axiom, a constant with a
checked type and no body: a consistent proof may rely on the axioms it
lists, never on `sorry`.

proof auditing traverseth checked types and bodies across imports, including
selected dictionaries, host models, and inductive metadata and computation
rules. elaboration keepeth resolved input references before normalisation can
erase them; insertion storeth them, imports and cached interfaces preserve
them, and rejected speculative trials discard them with their state. the audit
reporteth reachable axioms, `sorry`, and host constants as a conservative
syntactic closure: a referenced dictionary keepeth all fields and a referenced
family its whole checked group, input references included. unused imports are
excluded, and no extra normalisation or name search decideth dependencies.
[proof checking](language.md#proof-checking) stateth selection and policy.

the report is relative to the checked kernel and host catalogue, not a proof
of their correctness. a modelled host operation stayeth a trust dependency,
since its native implementation's agreement with the model is trusted; the
[lean axiom boundary](https://lean-lang.org/doc/reference/latest/Axioms/#consistency)
draweth the same line. consistency of terms without `sorry` requireth correct
kernel rules, universe entailment, inductive generation, conversion, and host
operations. host data schemas are checked at binding boundaries. interfaces
are trusted compiler output reused under source, import, and build keys;
loading checketh their format and reference metadata without rerunning the
kernel. regression tests exercise these rules but are no machine-checked proof
of consistency or subject reduction.

## implemented source

`compileSnapshot`, `compileImports`, `inferSourceExpression`, and
`normaliseSourceExpression` are the library api. annotations and bodies share
one expression parser and lexical namespace, and every completed definition
and expression is rechecked by the kernel before insertion or public
normalisation.

### names and scheduling

- module definitions resolve to `SymbolId` in dependency order, so source
  order doth not matter. unknown names are errors.
- a declaration that useth a class member, or an imported name whose checked
  type requireth a class through an `@:` slot, waiteth for the module's bizens
  of that class, unless such a bizen needeth the declaration by name. a local
  name's requirement is not counted: each use is ordered by name, and the
  caller's own requirement often meeteth it. such waiting is soft: when it
  closeth a cycle, its declarations are ordered again by names and by each
  bizen's need for its parents' bizens alone, since each declaration meeteth
  such a use with its own `@:` requirement, as a monad transformer's
  operations use the inner monad beside the transformer's own bizens. a cycle
  of names or parents is still rejected.
- types, classes, constructors, members, and lets share one namespace; a module
  declaring a top-level name twice, as a class and its member, is rejected with
  `top-level name repeateth`.
- primitive names from the [language reference](language.md#declarations-and-types)
  are visible everywhere, and an imported or local name of the same spelling
  shadoweth them. `=` and `reflect` come from the ordinary module `is.tung`.
- local bindings are sequential and shadow visible names. binder annotations
  and local initialisers see only earlier bindings.
- a let whose body hath a free reference to its own name is recursive, unless
  a binding of that name is already visible, as an import, an outer local, or
  an active enclosing recursive binding, which the reference then denoteth. a
  header, lambda, product, case variable, or local let may rebind the spelling
  without making the let recursive. a recursive let needeth an annotation, and
  an ascribed body `let f ≔ (body: type)` counteth as one.

### binders, holes, and checking order

- bracket binders scope over later domains and results; bare and `_` slots add
  binder depth without a name. named header slots and `@:` requirements lower
  to lambdas and precede bare slots. a header slot may bind a pattern,
  `a ⸴ b: α ∧ β`: the lambda bindeth a hidden local the body matcheth. a
  bracket whose last slot bindeth, as `let f: [a:] ≔ a`, leaveth its result
  to inference.
- `function slots, result ^ body` elaborateth as `({binders ^ body} : [slots, result])`.
- `{}` is the case function on an empty family and `match a {}` matcheth one.
  before a match decideth that no constructor fiteth, instance goals with known
  class arguments are solved, so an impossible case seeth the selected
  dictionary compute.
- `{a ^ body}` needeth constraints or a function annotation; a typed binder,
  `{a:* ^ a}`, can infer its function type. unannotated domains are inferred
  only when constraints determine them and never introduce unwritten
  parameters.
- applications, `(expression:type)`, and `(let … yield expression)` use one
  expression form for types and values. `<{f, a, b, c}` and `>{f, a, b, c}`
  associate binary applications left and right and have no list
  representation.
- supplied `@` arguments may be types or values; the checked product spine
  consumeth implicit and explicit arguments in declaration order.
- omitted arguments become typed contextual holes solved by arguments and
  expected types. unused holes are errors, never defaults. no let is
  generalised over its holes: an open hole or waiting bizen requirement after
  elaboration and instance search is an error asking for polymorphic
  parameters or an annotation.
- arguments are checked in order, except a case function `{rows}` whose input
  type is still a hole: a hole standeth for it, later arguments are checked,
  and then the case function is checked against the fixed type. so
  `{ empty ^ 𝟘, _ ‥ _ ^ 𝟙 } transport p only` learneth its input type from
  `p`. a lambda whose body matcheth inside a larger expression is not
  postponed and needeth a binder annotation.
- an expected implicit product introduceth its binders before any expression
  that doth not bind them itself, as in agda, so a polymorphic name meeteth a
  polymorphic type. a polymorphic value checked against any other type, even
  an unknown one, is specialised.
- an ascription with holes first learneth from the expected type. a header
  binding its own implicit slots, as a local `[@α:, a:, f:] ≔ …`, is unified
  with the expected type first; when they agree the body is checked against the
  expected type, so untyped slots have known types, and otherwise against the
  written type, then specialised.
- argument visibility and runtime relevance are separate: types are erased,
  while implicit values and dictionaries may remain at runtime.

### inference boundary

term inference useth a typed higher-order pattern fragment. a hole applied to
distinct rigid locals is solved by abstraction, after local definitions are
substituted; occurs and scope checks reject cyclic or escaping solutions.

- a hole's telescope is the types of the locals it captureth, which are
  already checked, so a new hole checketh only its target. a candidate's
  lambdas are checked against that telescope, each domain equated with the
  hole's, rather than by inferring their type, which would quote the rest of
  the telescope at every binder: quadratic in a context that nested matches
  have grown to sixty locals.
- a candidate is checked before assignment. one whose check would leave a
  pending equation, as a dictionary projection before search fixeth the
  dictionary, or whose check faileth while it or its hole's type still holdeth
  unsolved holes, is undone and its equation stayeth pending. it is retried
  only after a blocking hole is solved; a failure with no unsolved hole is
  reported.
- a solution may mention another hole applied to locals the solved hole cannot
  see, as `?t = ?f a` where `?t` lacketh `a`. if that hole is applied only to
  locals and its type doth not depend on the hidden ones, it is pruned to a
  fresh hole over the inputs it may keep and the solution is quoted again,
  giving `?t = ?f′`.
- a hole is solved by the unforced other side, replaced by its folded
  quotation, so a bizen's parent dictionary stayeth `#instance_n`. because
  folded solutions name constants the elaborator never instantiated,
  generalisation addeth the instantiated universe constraints of every constant
  in the final term.
- two applications of one constant, folded or neutral, are first unified by
  their universe arguments and inputs, as lean's lazy delta reduction doth;
  only when that faileth or leaveth an equation waiting is either side
  unfolded. inputs whose equations waited are retried once the later inputs
  are unified, and an equation may still wait when one side is a bizen
  requirement's unfilled dictionary, itself or a parent projection of it:
  instance search filleth it once the types beside it are known, and
  dictionaries are coherent. so `one ≤_reflect` against `(one ≤ one) = yea`
  over `ℚ` fixeth the carrier through `≤`'s type input. the attempt may fix a
  hole through a definition that is not injective: `?a + 0 = b + 0` fixeth
  `?a` as `b` though another solution may exist, a guess lean and rocq also
  make. an annotation or `@` argument chooseth otherwise. a side whose forced
  form is a computation stuck on such a hole is unified by its inputs only
  against a computation stuck on a local, as `?m twice = b twice`, which
  unfolding never decideth; against anything else the equation waiteth, so
  `?y erase = right erase` waiteth until a later input fixeth `?y`, since
  `right erase` computeth. a stuck eliminator or host computation is no
  constant application at all, for its result determineth no input.
- a side whose head is a solved hole is read as the solution applied glued,
  as lean's instantiation substituteth syntax: forced, a solved motive
  `{q ^ (u + u) + q}` applied would unfold `+` into the rational
  implementation, and both sides would be compared there.
- a numeric literal meeting a constructor application exposeth its outer
  constructor in either orientation: `2` against `?n next` solveth `?n` as
  `1`, and integers use `nonnegative` and `next_negative` likewise. fields
  stay literals and literal comparison stayeth constant-time. induction and
  index matching share this view.
- nonpattern equations wait and are retried after each new assignment. when
  instance search or a pattern column can make no other progress, one equation
  between an applied hole and a rigid application is split by first-order
  approximation, as in agda and lean: `?f a = g b` becometh `?f = g` and
  `a = b`. it may miss a higher-order solution, so it is never tried earlier.
  a split whose parts contradict is undone and its equation waiteth, so a
  later fallback bizen may still solve it.
  while an annotation is settled, two applied holes `?f a = ?g b` split too.
  general higher-order unification is unsupported; remaining equations need
  annotations or explicit `@` arguments.
- an equation with a side stuck on a hole, as an eliminator, projection, or
  native operation of a hole, is not split, since none of these is
  injective. it holdeth at once only when both sides quote alike, folded or
  else normal, and otherwise waiteth. a stuck side's normal form keepeth its
  hole, and a side whose folded form hath no hole cannot gain one, so such a
  pair waiteth without either side being normalised: for rational arithmetic
  on variables the normal form unfoldeth every model's case tree.
- every term hole must vanish before the kernel check; universe holes may
  still generalise under valid constraints.

## inductive declarations and proofs

```tung
type ℕ: * {
  zero: ℕ,
  next: [ℕ, ℕ]
}

let rebuild: [a: ℕ, ℕ] ≔
  {_: ℕ ^ ℕ} unbuild ℕ zero {n, ih ^ ih next} a

type identity: [α: *, a: α, α, *] {
  refl: α identity a a
}

let transport: [@α: *, @a: α, @b: α, proof: α identity a b,
  family: [α, *], value: a family, b family] ≔
  {c, _ ^ c family} unbuild identity @α @a value b proof
```

### families

- `type name:signature { … }` declareth a family whose constructors share the
  ordinary namespace. the eliminator is not a name: `unbuild name` denoteth it,
  resolving `name` as a family; a name resolving to anything but a type or
  class is rejected.
- the named prefix of the outer bracket declareth uniform parameters; later
  bare slots and a nested result product declare indices. a header slot is a
  parameter only while every constructor's result passeth it unchanged, so the
  slots after it are indices, as in `type tag: [a: *, *] { integer: [ℤ, ℤ tag] }`.
  only parameters scope over constructor annotations. inherited constructor
  and eliminator parameters are implicit whatever their visibility in the
  family.
- every constructor stateth its type, as in a GADT, and returneth a saturated
  application of its family with unchanged parameters. fields must fit the
  family's universe.
- a constructor's signature is stored as a declared type is: a field that
  nameth no group family keepeth its definitions folded, so `valid: at
regular_holdeth` is not unfolded into the rational computation it nameth,
  which made checking `_real` run for minutes. uniform parameters, the result,
  and every field naming a group family are normalised, since parameter
  matching and positivity read their structure; a folded field hideth no
  family, for every definition it nameth was checked before the group.
- a recursive field is a group family, or a function ending in one whose
  inputs mention no group family, as `[ξ, φ freer α]`; it must occur strictly
  positively, after aliases are normalised. recursive occurrences supply every
  parameter and index, with shared parameters unchanged. negative occurrences
  and group families inside their own arguments are rejected.
- `unbuild name` taketh the implicit parameters, a motive over the indices and
  value, one method per constructor in order, the indices, and the value. each
  recursive field is followed by its hypothesis; for a function field `k` it
  is `[inputs, motive (inputs k)]`.
- induction computeth on constructors and stayeth neutral on variables.
  arbitrary recursive lets remain errors; source patterns compile to
  eliminators.
- the identity family above giveth intensional equality and path induction:
  `transport` computeth to its value on `refl`. there is no equality
  reflection or proof irrelevance.

### mutual groups

- a dependency cycle of `type` declarations alone formeth a group, ordered by
  source position; no keyword is needed. a cycle through any other
  declaration is rejected, so lets and imports stay acyclic.
- signatures are checked before the families enter the environment and cannot
  depend on group members. names and constructors are inserted atomically
  once the whole group checketh.
- members share one parameter telescope: counts and visibility agree, domains
  are definitionally equal after renaming, and result universes are equal.
  index telescopes may differ. signatures and constructors are generalised
  jointly over the group's canonical universe vector, and the group exporteth
  its shared constraints.
- the group's `unbuild name` taketh the shared implicit parameters, one motive
  per family in group order, every constructor method in group then written
  order, and the requested family's indices and value. a field's hypothesis
  useth the motive of its own family. each motive hath its own result
  universe, so the universe vector is the shared parameters then one per
  motive.

### nested containers

- a field may apply an already checked, unindexed inductive container to
  group families, as `rose list` or `(rose list) list`, after aliases are
  normalised. specialisation arguments depend only on shared uniform
  parameters, never on fields or function inputs; group parameters stay
  unchanged; each specialisation's result universe equaleth the group's.
  abstract container heads and indexed containers are rejected.
- nested induction is a native kernel extension certified by translation.
  original constructor signatures, phantom parameters included, are checked
  first. a finite worklist cloneth each specialised container's families and
  constructors under the shared telescope, and the ordinary mutual checker
  certifieth the translated group, so a negative container parameter faileth
  strict positivity. positive function fields keep pointwise hypotheses, and
  later dependent fields must check under the uniform translation; no
  container operation is rewritten.
- restoration putteth back the original container applications. private,
  checked transparent aliases label the specialised targets, adding no nominal
  type or conversion rule; public field types, constructors, and container
  operations stay ordinary, and temporary constructors are discarded. restored
  signatures, alias bodies, and computation rules are rechecked with the new
  recursors opaque; the positivity certificate, not the rule types, justifieth
  termination.
- a nested `unbuild` taketh root motives, then specialised container motives,
  then all methods in that target order. roots follow source order; targets
  follow first occurrence in normalised constructor signatures, with ordinary
  container peers added together, and the worklist closeth over their fields.
  repeated specialisations share a target, and each target dispatcheth its own
  constructor rules. ordinary matching supplieth trivial motives and methods
  for auxiliary targets.
- every induction rule is one checked core term per constructor over shared
  parameters, motives, methods, and fields; the normaliser and runner evaluate
  those terms and never rebuild hypotheses from metadata. recursive field
  metadata nameth its target, since a container head alone cannot identify its
  specialisation.

## pattern matching and recursion

[`match.tung`](../byspel/match.tung) showeth case functions, `match`, nested
patterns, and structural recursion.

### rows

- `{p, q ^ body, …}` is a case function with one column per pattern; one row
  of plain binders is an ordinary lambda. a row whose binder nameth a
  constructor is a pattern row. leading implicit binders stay lambda binders
  and only the explicit ones form the row, so a header slot named by a
  constructor, as `reflect:a = b`, matcheth its input.
- a case function needeth an expected type. a `match` without one inferreth a
  single result type for every row.
- every row hath one pattern per column, also inside recursive definitions.
  written rows are validated, and constructor arguments checked and aligned,
  before recursive clause collection projecteth columns or patterns are
  intersected.
- a name is bound once per written row. a name repeated in a lambda row or a
  let bracket becometh a pattern, so a constructor such as `reflect` may
  repeat, while a repeated variable is rejected.
- rows are tried in order. a missing constructor case and an unreachable row
  are errors.
- a pattern is `_`, a variable, a literal, or a constructor applied to
  sub-patterns in application order, as `n next` or `head ‥ tail`. explicit
  sub-patterns fill explicit fields in order, `@p` filleth implicit fields, and
  omitted implicit fields are wildcards.
- a name whose visible binding is not a constructor bindeth a variable, so a
  local shadoweth a same-spelled constructor; qualification still reacheth
  it. a name two imports show is rejected only when one is a constructor.
- `ℕ` is an inductive family with constructors `0` and `next`. a natural
  literal pattern `k` is `k` applications of `next` to `0`, and literals stay
  the representation: kernel and runner read a literal as its constructor and
  build literals from `next`. `ℤ` hath `nonnegative: [ℕ, ℤ]` and
  `next_negative: [ℕ, ℤ]`, `n next_negative` being `-(n + 1)`, so `+3`
  is `3 nonnegative` and `-4` is `3 next_negative`. integer, string,
  unicode, and float literal patterns compile to the primitive `literal_case:
[@α: *, @β, a: α, k: α, yes: β, no: β, β]`, which chooseth once `a` and `k`
  are literals.

### scrutinees

- `match a, b { rows }` matcheth scrutinees in order. one that evaluateth to a
  neutral local is matched in place. one that evaluateth to a stuck
  computation, as `a ≤ a`, becometh a new input: each occurrence of its normal
  form in the expected type, up to universe levels, is replaced by it, so each
  row's goal nameth the row's constructor, as agda's `with` doth. instance
  goals with known class arguments are solved first, so a dictionary inside
  the scrutinee is compared. the match is then applied to the scrutinee.
  the scrutinee's normal form is built only when the expected type's normal
  form nameth the scrutinee's head constant, for otherwise it cannot occur:
  forced, `a under_split c b ab` unfoldeth into a match on `ab` whose cases
  are the whole proof of `under_split`, which made one match run for minutes.
- when no occurrence is found, the replaced type is ill-typed, or reinstating
  the scrutinee doth not restore the expected type, and for constructor and
  literal scrutinees, the scrutinee is bound first as a transparent local.
- abstracting a known descendant computation also abstracteth each applicable
  enclosing recursion's record: the fresh value `c` and records of types `R c`
  form a checked telescope applied to the original computation and records,
  so row goals and descendant evidence name the same value. a fresh neutral
  gaineth no evidence by its type alone.
- repeated occurrences of one neutral local share a column; their patterns are
  intersected, constructor fields included, distinct names keep bindings to
  the same values, and contradictory patterns make the row unreachable while
  keeping its position for redundancy checking. equal non-local expressions do
  not share columns.

### splitting

- the compiler splitteth the first column whose first row hath a constructor,
  applying the family's eliminator with a motive abstracting the split local
  from the expected type, so the result may depend on the matched value.
- a field fixed by an index split carrieth its known constructor shape and is
  decomposed, unless an enclosing recursion carrieth a memo record for it;
  such records stay on the eliminator path so every applicable record keepeth
  its descendants' evidence.
- a variable matched against a constructor case denoteth the rebuilt value.
  ordinary scrutinees still need coverage of their whole type, even when the
  expression is a known constructor.
- a match on one family of a mutual group supplieth its motive and methods to
  the joint eliminator, with constant motives `[goal, goal]` and identity
  methods for peers. peer hypotheses cannot justify a direct recursive call;
  course-of-values recursion supplieth joint record motives instead.
- an unindexed family reverteth the inputs whose types mention the matched
  value, so in `{yea, known ^ …}` against `[b: 𝟚, (a p) = b, …]` the yea
  branch seeth `known: (a p) = yea`.

### indexed matching

- an indexed family is matched when each index of the scrutinee's type is a
  distinct local. the motive abstracteth indices with the value, and each input
  whose type mentioneth them is reverted and rebound by name in each branch at
  that branch's indices. an eta-expanded local `λ a. f a` is the local `f`, so
  `{n ^ n f} = {n ^ n g}` from `extend` is matched as `f = g`.
- an index may be a constructor over distinct locals, as `n s` in
  `α vec (n s)` or `b ‥ empty` in `(a ‥ empty) = (b ‥ empty)`. the split then
  unifieth it with each constructor's index by large elimination, without the
  identity type: the motive matcheth fresh indices against the written ones
  and replaceth each written variable by the matching part. a constructor with
  a clashing constructor at some position is impossible: its method is
  trivial, its rows may be omitted, and a row naming it is redundant. `{}` is
  accepted when every constructor is impossible, so `[yea = nay, 𝟘] ≔ {}`
  holdeth.
- splitting an earlier index reverteth every later bound input whose domain
  dependeth on it, transitively in telescope order, and rebindeth them at the
  refined domains. named index inputs use their refined values' types. the
  trivial type is `[reverted goal, reverted goal]`, in the goal's universe.
- a constructor's result index may constrain its own fields: matching `‥`
  at `n next` against index `2` forceth `n` to `1`, so the tail hath type
  `α vec 1`. the planner intersecteth shape requirements on each field without
  assigning locals or holes; each constrained field is split by its ordinary
  eliminator before later dependent fields and hypotheses are bound, and the
  method type computeth at the rebuilt field. written patterns see that value
  and index-variable names bind its parts. incompatible requirements reduce
  the motive to the trivial type, so their rows are unreachable.
- families destructured inside an index pattern must be unindexed. an
  undecidable index constructor, as a stuck call, is rejected, as is an index
  variable written twice or also among the parameters: unifying `a = a` would
  need axiom K, which tung leaveth unprovable.
- reverting an input also moveth its direct-child evidence and hypothesis
  level to the new binders, and applieth the substitution to accumulated row
  bindings, refined indices, carried descendant entries, and their records.
  visible local definitions mentioning a reverted input are rebuilt as checked
  lets, keeping names and shadowing; captured context slots are not
  overwritten. an indexed split carrying course-of-values records reverteth
  dependent inputs before binding its refined records; an unindexed one needeth
  no reversion.

### recursion

inside a recursive definition, a `match` on a named input rebindeth that name
to each step's value, and repeated named scrutinees intersect as ordinary
matches do. the compiler first trieth direct induction on each explicit input
of an inductive family, then course-of-values recursion on the same inputs,
indexed families and groups included. inputs the first row matcheth against a
constructor or literal come first, then the rest in order, so the case tree
splitteth where the first row sayeth: `{m, 0 ^ m, …}` maketh `a ∸ 0` reduce
to `a`. the first candidate whose branches and calls check is selected;
failed candidates restore inference state. calls resolve lexically and compare
normalised argument values with induction evidence, so aliases of descendants
are accepted and a shadowing variable is judged by its own value.

- implicit inputs before the structural input, and explicit inputs its type
  dependeth on, are fixed: calls pass fixed explicit inputs unchanged and
  supply no implicit arguments. implicit inputs after it are rejected.
- every other explicit input is rebound by the motive, so a call may pass any
  value for it, as an accumulator.
- a call supplieth the structural input, fixed explicit inputs, and explicit
  index leaf inputs, and may leave a trailing suffix of quantified inputs
  unapplied, yielding the checked hypothesis function at that descendant.
- `child f others` becometh the eliminator's hypothesis for `child` applied to
  `others`; a function child may be applied first, so `(a k) f others` useth
  the hypothesis of `k` at `a`. no fixpoint entereth the kernel.
- the runner useth call-by-need for arguments and fields, eliminator methods
  and hypotheses included: only the chosen method computeth, and a hypothesis
  computeth when first inspected.
- the passed value must be a proper descendant; the matched value or a rebuilt
  copy is rejected. the bare recursive name cannot be a value, and mutually
  recursive lets are rejected; explicit joint induction through `unbuild`
  remaineth.
- nested recursive definitions keep enclosing evidence. a local binder
  shadoweth a recursive name ordinarily; calls to an unshadowed enclosing
  function use its own evidence, and nested matches keep every applicable
  enclosing record.

indexed recursion: a recursive let may match an indexed value whose indices
are variables or constructor shapes over them. every variable leaf is a
distinct input bound before the structural input and unused by uniform
parameters; it is no pattern column, must be matched by a variable, and is
rebound in each branch to the matching index part. one motive builder
abstracteth the value and quantifieth other inputs for every candidate. the
result may depend on indices or the value. before using a child's hypothesis,
every actual child index is matched against the declaration's whole index
shape: explicit leaf arguments must equal their parts, and implicit leaf inputs
still need the shape to match. so a fixed `α vec 2` function cannot recurse on
its `α vec 1` tail, and one on `α vec (n next)` may recurse on a tail of index
`k` only after a split establisheth `k = m next`.
[`index_recursion.tung`](../byspel/index_recursion.tung) showeth fixed
indices, dependent results, and leaf inputs.

course-of-values recursion: a call on a deeper descendant, as
`(n next) next ^ ((n next) fibonacci) + (n fibonacci)`, useth records like
lean's `brecOn`. joint large elimination buildeth a `below` type for every
target, specialised containers included, holding each recursive field's
`r{below, now}` record; the structural family's `now` is the result motive
and every other target's the empty record. each target's motive bindeth its
own index telescope, and each child's record useth the child's actual indices
then its value. joint induction buildeth the records; no kernel rule is added.

- a function field's record is pointwise: it keepeth the field's dependent
  input telescope and plicities, ending in the applied child's record. a known
  application prefix must match in full before the rest is applied. aliases
  keep evidence by normalised value; an unrelated or shadowing function gaineth
  none. this worketh through nested containers and mutual peers.
  [`function_recursion.tung`](../byspel/function_recursion.tung) showeth
  dependent function fields and partial calls.
- a nested split of a descendant generaliseth over its record, so deeper
  records name their fields' records. ordinary container matches keep their
  eliminators, and each record's target label selecteth the specialised
  constructor metadata, so a `rose list` head is a recursive rose although the
  list eliminator hath no hypothesis for it. a helper quantified over an
  ordinary container gaineth no evidence for its input.
- a call projecteth `now` from the record of the value it passeth, compared
  after normalisation; the record's target must be the structural family, so a
  peer's empty `now` cannot justify a call. the child's index shape must match
  as for direct induction. outside that shape a root record's `now` is the
  inhabited `[goal, goal]`, which never justifieth a call, while its `below`
  still keepeth descendants that may re-enter the shape.
  [`index_memo.tung`](../byspel/index_memo.tung) showeth indexed descendants
  and re-entry.

## fields and kernel records

[fields](language.md#fields) owneth the syntax; [`fields.tung`](../byspel/fields.tung)
useth plain, parameterised, chained, and dependent fields.

- after an unindexed one-constructor type is checked, each named explicit field
  becometh a hidden global `type.field`, the same checked core projection as a
  class member, with implicit header parameters. earlier fields in its type
  become projections of the same value; constructor-local implicit fields keep
  their positions. `.` cannot occur in a source name, so only `value.field`
  reacheth it.
- `value.field` inferreth the value, readeth the type from its type's head, and
  applieth that accessor, solving parameters by unification; other values have
  no fields.
- types, goals, and audits display named projections recovered from the
  receiver's checked type, changing neither conversion nor checking.
- source hath no record syntax. the kernel keepeth closed records only for the
  `below` and `now` memos, and a family cannot occur inside a record field of
  its own constructor.

## modules

`ModuleId` and `SymbolId` keep nominal identity through aliases and
re-exports, so two imports of one identity do not conflict. interning
permitteth pointer comparison, with structural equality as fallback;
correctness never dependeth on sharing.
[development.md](development.md#projects-and-imports) owneth scheduling,
interfaces, and caching; the [language reference](language.md#files-and-modules)
owneth visibility and lookup.

## classes and bizens

[classes, bizens, and laws](language.md#classes-bizens-and-laws) owneth the
syntax; [`classes.tung`](../byspel/classes.tung) showeth these rules.

### classes

- a class parameter is `name:type`, or a named implicit `@name:type`, which
  the family taketh as an implicit parameter, so a requirement there is found
  where the class is applied. unnamed slots other than `@:parent` are
  rejected, an output parameter is explicit, and a class needeth a member or a
  parent.
- a class is a one-constructor family `name` over its parameters. its
  constructor `name_make` holdeth one implicit field per parent dictionary,
  then one explicit field per member in order; its eliminator is
  `unbuild name`.
- each member becometh a global accessor
  `member:[@parameters, @dictionary:(parameters name), type]`, a core
  projection `Field index dictionary` built from and checked against the
  constructor. it reduceth only on a constructor application and is otherwise
  a neutral `NField`, compared structurally. members are ordinary globals and
  cannot repeat another name.
- each parent becometh an inherited instance `name_parent_i` projecting the
  parent dictionary.
- member types use the ordinary elaborator; a law is a member whose type
  requireth an equality proof, as `[a:α, (a keep) = a]`, with no separate
  syntax tree. earlier members in its type refer to earlier fields, and
  patterns use an ordinary `match`. laws trigger no rewriting; their
  accessors supply proofs through a requirement.
- a constructor application checketh each law against its field type with the
  actual preceding fields, parent dictionaries included, substituted. `sorry`
  is accepted as for any term and reported for the bizen.
- `show class` publisheth the family, constructor, eliminator, accessors, and
  parent instances, and carrieth the instance registry to importers.

### requirements and bizens

- `@:type` is an anonymous implicit slot of any product; when its type applieth
  a class, an omitted argument is found by search. its names must already be
  in scope, and in a header it lowereth to a lambda before bare slots.
- a bizen's type is implicit slots ending in a class application, or the
  application alone; explicit slots are rejected.
- `bizen:type { let member ≔ body … }` lowereth members to local bindings and
  a dictionary constructor application. each member and law is supplied once;
  missing, repeated, and unknown members are rejected.
- class order fixeth checking and scope. expected field types supply omitted
  annotations, and written ones are ascriptions that must agree. later fields
  see earlier values, type fields included.
- a member's own right-hand side nameth its global accessor; earlier members
  are lexical bindings, with no global-then-sibling retry. a call for another
  carrier may qualify the accessor. recursive methods use recursive helpers.
- parent dictionaries are implicit fields. search findeth requirements or
  registered instances by class identity before supplied ancestor members build
  a missing parent inline under the same rules; an existing parent keepeth
  precedence even when another class hath same-spelled members.
- the head fixeth constructor parameters before members are checked, so case
  functions receive expected types. the dictionary is registered only after
  its whole term checketh; there is no kernel rule.
- a bizen is a global `#instance_n`, unnameable in source. every bizen is
  registered whether or not its class is shown, and importers see it wherever
  the class is visible.

### instance search

- an omitted implicit argument whose type applieth a class is a goal. a goal
  whose input heads are known is solved as soon as its application is
  elaborated, as lean doth, so a later equation meeteth the dictionary rather
  than its hole; other goals are solved after the declaration's unification
  and before the kernel check. a supplied `@` argument bypasseth search.
- an annotation is closed, so its goals are settled before the body: goals
  with known input heads are solved, and stuck equations are split by
  first-order approximation, against a rigid application and then between two
  applied holes. a body thus matcheth against computing members, as in
  `((l sift p) sift p) = (l sift p)`. fallback bizens wait for the whole
  declaration.
- a product solveth its known goals after each slot's type, before later
  slots add equations. waiting together, a type's dictionary holes made each
  solution retry every equation, and an approximation could join holes of
  different slots wrongly, so a type's fields checked only in some orders.
- a goal waiteth while any input parameter's head is unknown, as rocq's `!`
  mode; `* out` parameters are outputs search findeth, as lean's `outParam`.
  a waiting goal may still be solved by local requirements and their parents.
  when nothing else progresseth, a stuck equation is split (see the
  [inference boundary](#inference-boundary)), its parts at once again, so
  `?φ ?a b = ∧ α b` reacheth `?φ = ∧`. last come the class's fallback bizens,
  as lean's default instances; a goal still unknown asketh for an annotation.
- search trieth local dictionaries, innermost first, then registered bizens,
  then inherited instances; a later tier runneth only when no earlier candidate
  matcheth, so a direct bizen outranketh a parent path. inherited paths are
  not ranked by length, and the first successful one is chosen without
  comparing parent dictionaries. a path whose child requirement is met at once
  is tried first; only when none is, and only for the outermost goal, may a
  path's child requirement wait. waiting, a child with two parents of one
  class would keep its first parent whether that one fitteth or not.
- registered bizens go by priority, higher first, then latest first, as lean
  doth; the first match with its requirements solved winneth, so overlap is
  never ambiguous. equivalent instance patterns are rejected at registration,
  and again when imports are merged, since two modules that do not see each
  other may each register one; bring order never chooseth between them.
  failure reporteth the goal, local requirements, and a rejected candidate's
  reason when known.
- a found dictionary, for a goal or a candidate's requirement, is evaluated
  folded, so its hole is solved with the bizen's application, such as
  `#instance σ φ d`, not with the bizen's record. glued evaluation likewise
  yieldeth a solved hole's solution folded, so a later term that nameth the
  hole keepeth it as written, and zonking writeth each solution into the
  final term folded. a folded quotation meeting a solved hole quoteth its
  solution folded, and applying a solution such as `λ a. #instance_n` to its
  input evaluateth the body glued, so neither forceth the dictionary.
  forced, the record would carry every law's proof, and the kernel would
  recheck them all with the solution: over `effect`, a `hade` record ran to
  over a million nodes, and in the rational `ring` bizen a parent `semiring`
  dictionary to 1.2 million.
- a candidate's requirements are solved recursively to depth 16, and a goal
  repeating an ancestor faileth. a requirement with unknown inputs is first
  fixed by the one unifying local requirement of its class, as a parent
  projection from `ρ module μ` to `μ group_+` findeth its ring. a parent path
  tried at once taketh the first unifying local requirement instead. bizens are
  unique per type, so through bizens each path reacheth the same parent, but
  two local requirements may carry different parents; a class whose
  dictionaries must share one taketh it as a named requirement. otherwise it
  waiteth only under the outermost goal's candidate; nested, the candidate
  faileth, since waiting would commit search to an unchecked path.
- instance patterns and cycle keys compare global identities without universe
  instantiations; sort arguments stay significant and the kernel still
  checketh universes.
- candidates are filtered first: a bizen whose class arguments start with
  another family cannot match, and an inherited instance is tried only when
  its child class hath a local requirement or bizen with those heads.
- the compiler defineth no bizens; every bizen, each fallback included, is
  library or program code.

## ordinary lists

[`list_family.tung`](../byspel/list_family.tung) useth one
universe-polymorphic list at value and type levels. lists may index families
and compare by ordinary conversion; no native type-level list, element-kind
rule, or implicit import is needed. concatenation recurseth on its left input,
so `xs · ∅` stayeth neutral while `xs` is unknown and right identity needeth
induction; conversion addeth no rewrite for it and inferreth no splits.

## effects and host bindings

[`effect_loop.tung`](../byspel/effect_loop.tung) showeth host bindings, bounded
repetition, and an effect loop; [`host_tales.tung`](../byspel/host_tales.tung)
bindeth pure operations and [`host_effects.tung`](../byspel/host_effects.tung)
useth files, tasks, and strings.

normalisation and execution share one catalogue, `hostBindings` in
`Tung.Primitive`, and one failure convention: a fallible operation returneth
`optional` or `string ∨ α`. the library declareth every key, with its signature, in
`_foreign.tung` and the `effect/` modules.

`let name:type ≔ 'key' foreign`, at top level, bindeth one trusted host
constant. the kernel checketh the required annotation, then
`Tung.Core.Host` matcheth its normalised type against the catalogued
signature: implicit type inputs, explicit inputs the result doth not depend
on, and the result; universe levels are not compared. the program chooseth
every name.

- each key is bound at most once. unknown keys, different types, local
  bindings, and missing annotations are rejected.
- primitive types match by name. a host data type, such as `𝟙`, `𝟚`,
  `optional`, `∧`, `∨`, `list`, `table`, `_process_outcome`, `_request`, or
  `_response`, matcheth only the `type` of that name in its library file, as
  `type/optional.tung`; a lookalike elsewhere differeth.
- the catalogue fixeth each data family's parameters, constructor identities,
  and field types, including families used by fields. a canonical path alone
  justifieth nothing; empty, renamed, indexed, or retyped replacements are
  rejected.
- `effect` and `task` are opaque primitive families of kind `[*, *]` at each
  universe, without constructors or eliminators; `type/task.tung` re-exporteth
  the native task, and an ordinary `type task` cannot stand for it.
- primitive value types live in the base universe without universe
  parameters. a literal inhabiteth its kind's primitive type: `'x'` string,
  `42` ℕ, `+42` and `-7` ℤ, `1.5` float, `` `a `` unicode. integers always
  carry a sign; unsigned digits are naturals. equal literals convert, and
  floats compare by bit pattern, so a NaN literal equaleth itself.
- a pure operation computeth during checking when every input is a literal or
  a list of literals, so `+2 + +2` converteth with `+4`. otherwise a binding
  with a model unfoldeth it, glued so goals show the name, and one without
  stayeth neutral. results are built at the catalogued type, so a comparison
  yieldeth `yea` or `nay` and a partial operation `none` or `a some`.
  `pureOperation` in `Tung.Primitive` defineth these once for kernel and
  runner, and normalisation keepeth the actual result family's universe and
  type arguments, nested ones included.
- the model is the body after `foreign`, checked as a let of the binding's
  name against its checked type, so a self-call is structural recursion, and
  stored as the hidden global `model name`, shown as `name`. that type's
  universe parameters stay rigid, so the model shareth them even with several
  universe-polymorphic families, as `(ℕ ∧ ℕ) optional`. the model must be
  transparent with the binding's universe parameters and normalised type, and
  only pure operations may have one. `modelSource` in `Tung.Primitive` nameth
  the one library file that may give each operation's model, matched by its
  bring path or, for a file checked by itself, a full path ending in it.
  library tests compare those models with their native operations on
  generated literals, and the kernel trusteth that agreement as it trusteth
  the native operation. a model written anywhere else is rejected: proved by
  induction and carried to a literal by `transport`, a wrong model would
  contradict the native computation. module identity is the bring path, so a
  project file at that path, which shadoweth the library's, replaceth the
  trusted model too, as it would a host data type; the proof audit still
  listeth the operation as a host dependency.
- effect constants never reduce in checking: `a effect_pure effect_bind f` doth not
  convert with `a f`.
- a `fast` declaration is a kernel `Fixpoint`, which conversion never
  unfoldeth, so normalisation terminateth. its signature is elaborated and
  generalised first; the body is checked against it with the declaration's
  name bound to the signature's rigid universe parameters, as a host model
  nameth its binding. universe parameters that instance search addeth after
  those are passed on unchanged by every self-call. the kernel rechecketh the
  body with the fixpoint in scope, then counteth the inputs before the effect in
  the normalised type and rejecteth a type that endeth otherwise. it is sound
  because the standard model readeth every effect type, and so every function
  into one, as a one-element set. fast declarations are the only unbounded
  execution; bounded repetition useth induction.
- the standard model readeth primitive types as their runtime sets, pure
  operations as their total definitions, and effect types as one-element sets,
  given the checked schemas and catalogued operations. it addeth no inhabitant
  of `𝟘`, `sorry` excepted; no constant extracteth `α` from `α effect`, and
  positivity rejecteth a family hidden in an effect argument.
- evaluation eraseth types and universe levels; [effects](language.md#effects) and
  [running](language.md#running) state the runner's rules.

## proof construction

`is.tung` defineth identity as an ordinary indexed family; `transport`,
`leibnitz`, and `transit` prove substitution and composition without kernel
rules. `inspect` passeth a matched value and its branch equation to a case
function; a constant result family may need a written motive. function
extensionality is the axiom `extend`.

well-founded recursion is library code in
[`type/accessible.tung`](../library/type/accessible.tung):
`wellfounded_recur` recurseth structurally on accessibility evidence, and
`wellfounded_recur_by` taketh a result motive `[α, *]` and a measure
`[α, μ]`, its callback requiring a proof that the new measure is smaller.
identity elimination keepeth computed measures usable after a match without
axiom K. dependent inputs may be packed in a one-constructor type, or stay
curried in the motive when the measure ignoreth them.
[`wellfounded.tung`](../byspel/wellfounded.tung) showeth it; no
measured-recursion rule is added.

the [library guide](../library/reference.md#law-proofs) owneth library
proof coverage, [proof checking](language.md#proof-checking) its output, and
the [logical boundary](#logical-boundary) its trust.
