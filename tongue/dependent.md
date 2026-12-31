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
  term whose fields equal its fields, compared after the structural cases;
  against another application, as `c g`, the kernel useth the rule and not
  congruence of the two spines, which would compare `g` with the constructor
  applied to a field. an eliminator of such a family reduceth on a neutral
  that no hole blocketh by passing its fields as `Field` projections. the
  unifier useth the rule only against a rigid neutral, so a hole is still
  solved by assignment. a recursive family is excluded, since eliminating its
  neutral child would unfold without end.
- when such a family hath no fields, any two of its values are equal, as
  lean's unit-like structures, so `[a, b: 𝟙; a = b] ^ =1` holdeth.
  only types can tell this, so it is the last resort: where kernel conversion
  or the unifier would report a mismatch, or would fail to equate two
  applications part by part, it infereth both sides' types, with the context
  grown under each binder, and accepteth two values of a fieldless family.
  that inference keepeth no constraint or hole solution.
- evaluation is glued. a transparent global applied to arguments stayeth
  folded and unfoldeth only when forced. public results are forced at the
  head, except an application's argument, which only instantiateth the
  codomain and stayeth folded, so checking `t cardinality` computeth no closed
  `t`. folding changeth no equality. motives, inferred codomains, hole
  telescopes, stored annotations, lambda domains, the domains of a match's
  methods and reverted inputs, a case function's input domains, the binders
  of a built motive or trivial method, the parameters a split passeth to its
  eliminator, a match's bound fields and scrutinees, refined aliases, the
  term whose type decideth a fieldless family's eta rule, and the two sides
  of a type mismatch message keep definitions folded. a method's domain may
  be the whole goal, whose normal form unfoldeth every definition in it.
  the holes an equation or a requirement's type nameth,
  and the inputs a match reverteth, are read from folded forms too: a
  definition is closed, so its unfolding addeth no hole and no local. whether
  a parameter nameth an index local, or a structural input's type nameth an
  input, is read from the folded form first, and from the normal form only
  when the folded one nameth it: a real parameter such as `zero @ℝ` holdeth
  its whole regularity proof in normal form.
- a field of a folded value stayeth folded too, as lean's projection of a
  stuck term doth, and a field's type is instantiated by the folded earlier
  fields. forced, `(s make apart_zero).main` is a field of
  the quotient eliminator its definition is stuck in, and quoting it, as the
  type of `.law` nameth it, would quote every method closure.
- a declared type is stored as written, as lean's are: a definition whose
  value is a type former unfoldeth, so a telescope, a class, and a family shew
  their heads, and every other definition stayeth by name. a lemma about
  rational products thus keepeth `a · b` rather than the case trees of `·`,
  `ℤ`, and `ℕ` beneath it, which every use would otherwise unify.
- a binder's type stayeth folded, as lean storeth it as written: a pi type's
  domain is evaluated folded, and so is a slot's type while the slots after
  it are checked. a morphism `f₀: (a₀ ⸴ b₀) → (a₁ ⸴ b₁)` of the product
  category of `product.tung` thus keepeth its category, so `f₀ →· f₁` findeth
  it; forced, `f₀`'s type is a pair of morphisms, which no category's `→`
  can be read back from. an inferred expression meeteth its expected type
  folded too, though the forced type chooseth the checking rule. kernel
  values are otherwise forced at the head, so the kernel forceth a folded
  type where a rule needeth its head: a field's type may be such a domain,
  as the first field of `(b → c) ∧ b` hath type `b → c`.
- kernel conversion compareth the two folded quotations by structure, as
  lean's kernel compareth arguments before it unfoldeth, so equal parts of
  two large applications are never unfolded. a pair that differeth, the
  smallest whose parts are not equal by congruence, first meeteth where one
  side, unfolded a definition at a time, reacheth the other's head, a folded
  field being a head that unfoldeth with its value, as lean's lazy delta
  reduction doth: `s reciprocate apart_zero` meeteth
  `(s make apart_zero).main` in one step, while forcing both
  reacheth the quotient eliminator beneath and quoteth every method.
  otherwise it hath both heads unfolded and is compared again; a pair that unfolding leaveth unchanged is compared
  by normal forms. two occurrences of one constant agree by structure only
  when their levels are already equal, since a definition's levels may vanish
  when it unfoldeth; others unfold, and normal forms oblige the levels of what
  remaineth. the arguments of two applications of one head are compared as a
  trial that unfoldeth but never normaliseth; when it faileth, the head
  unfoldeth instead. `(p + q) to @ℝ` and `(p to @ℝ) + (q to @ℝ)` have equal
  sequences but different regularity proofs, which `approximate` discardeth,
  and normalising both proofs only to learn that they differ is costly. lean
  spareth that work by proof irrelevance, which tung lacketh.
- evaluation is a plain lazy function. it assumeth a checked term, so it hath
  no failure of its own: a term that breaketh a rule's ground is a fault of
  the compiler and endeth the run, accepting nothing.
- an unfolding evaluateth the definition's body at its universe arguments,
  which a closure carrieth beside its environment, so no body is copied and
  evaluation walketh only the parts it reacheth: one method of a dictionary,
  not every proof beside it. the kernel hath checked that a stored body's
  levels are in range and solved.
- an eliminator reduceth once on its whole spine, both when an application is
  evaluated and when a stuck neutral is forced again. a shorter prefix is
  stuck and a longer one waiteth on the same scrutinee, so reducing each
  prefix in turn would only repeat the check. a neutral headed by a local or
  an inert constant is never forced again. a host binding or a hole still
  reduceth prefix by prefix, since either may compute at an exact arity.
- forcing tryeth a stuck neutral again only because a hole solved since it
  was made may unblock it. the kernel's normaliser hath no holes, so there
  forcing leaveth every neutral as it is: each was made by a rule that found
  no step. evaluation forceth no eliminator's result either, since its rules
  force what they give and a stuck result was just found stuck.
- display quotation unfoldeth a definition only to reach a constructor,
  literal, or variable, and showeth a stuck elimination equal to an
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
  `Sort v` inhabiteth `Sort (max u v)`. universes are not cumulative, and
  there is no separate sort of propositions, as the
  [logical boundary](#logical-boundary) saith.
- a level is inferred unless written. each surface `*` and global universe
  argument getteth a fresh level hole; direct hole equations are solved, and
  remaining holes become universe parameters qualified by their constraints.
  a program needing a relation inference cannot find is rejected.
- `* @u` writeth a level, as lean's `Sort u` doth, where inference cannot
  say what is meant. a declaration's level names are its first universe
  parameters, numbered in order of first occurrence in its type: a let's
  annotation, or its body when it hath none, a type's signature, a class's
  parameters and members, or a bizen's type. a mutual group shareth one
  numbering, and generalisation numbereth holes after the written levels,
  even in a member that nameth only some of them. elaboration keepeth a
  written level rigid, so no equation solveth it and no hole lowering
  toucheth it, and a self reference passeth it on in its place. a written
  level holdeth for every level, as lean's universe names do: an exported
  constraint among written levels and zero alone, as `u = v` or `u ≤ 0`,
  is rejected, since it would hold for only some of them; one that also
  nameth an inferred level qualifieth that level. a level name is fresh,
  neither a local nor a visible global, and nameth no value, so dependency
  order ignoreth it.
- display writeth a type as source would. each definition a declaration
  maketh, its constructors and eliminator too, keepeth the written names of
  its first parameters, in the module interface with it. a written level
  showeth by name. inferred levels are taken in order of first occurrence,
  and each is held free when, with the written levels and those freed
  before it held, the hole lowering below giveth every other inferred level
  a least value under which each constraint is trivial for every value of
  the held ones. a free level taketh a fresh name, one that nameth no
  visible value: `u`, `v`, `w`, or `u₀`, `u₁`, … beyond three. any other
  showeth as its least value over the held ones, as `* @(u ⊔ v)`, or as a
  number when none is held. so a shown signature written back keepeth the
  polymorphism its source `*` had, up to levels a constraint boundeth, which
  no written level can express. a universe whose inferred level hath no
  least value showeth as `*`, which is what source would write.
- a definition's hole that its type lacketh taketh its least value, the
  maximum of its lower bounds or zero, when every constraint with it on the
  right is a plain lower bound, as `a + 1 ≤ ?u`. every other constraint hath
  it only on the left, where a smaller level still holdeth, so the
  substitution keepeth exactly the relations among the remaining atoms.
  otherwise each proof would export the parameters of every constant it useth
  and each user would copy them. a hole under a maximum on the right stayeth a parameter:
  lowering it would strengthen the constraint.
- the same holdeth for a definition whose value is a type. since universes
  are not cumulative, a hole that fixeth the type's own sort is equated with
  its type's level and stayeth. a lowered hole fixeth a level inside the
  unfolding: `let types ^ * list` holdeth only types of the least universe,
  and `let types ^ (* @u) list` keepeth `u`.
  keeping such holes would give each occurrence of a relation such as `≈`
  fresh levels, so two unfoldings of one relation would differ in every
  global's levels.
- an inductive family's sort is the least level its constructors' fields
  allow, as lean inferreth it: the group is first built with every hole a
  parameter, which giveth each field's bound on its family's sort, and a hole
  that no parameter, index, or field nameth then taketh its least value. a
  reference to the group nameth only its sort. `𝟚` and `ℝ` thus live in
  `Sort 0` alone, `list` hath only its element type's level, and a family
  with a field `content: *` hath that field's level and liveth one above it.
  a level written as a parameter stayeth one. keeping every hole would give
  a family levels that nothing fixeth, so two unfoldings of one relation
  would differ in levels alone.
- since universes are not cumulative, a type is raised to a higher universe
  by an explicit lift whose own level is free, as lean's `ULift` and agda's
  `Lift`: `level/raise.tung` declareth
  `raise: [A: * @u; * @(u ⊔ v)] { make: [A; A raise] }`. no field nameth
  `v`, so only a written level keepeth it; each use chooseth it.
  rocq's cumulativity would raise a type without a lift, but maketh
  conversion and unification directed; tung keepeth lean's symmetric
  conversion.
- maximum constraints keep their alternatives: inference never guesseth a
  branch. generalisation solveth a hole that a constant leaveth no level but
  zero, as both holes of `max p q = 0`, and discardeth tautologies by the same
  canonical atom comparison as insertion.
- each global application instantiateth and checketh its exported constraints.
  a declaration's obligations share prepared assumption clauses and atoms. a
  conclusion clause holdeth when every alternative of one assumption clause
  hath a weaker counterpart in it; otherwise the exact solver refuteth its
  negation, keeping disjunctions and both directions of equality.
- the exact solver decideth difference constraints with maximum
  alternatives, so maximum constraints may still need exponential search.
  inconsistent constraints are rejected before normalisation proceedeth, and
  no satisfiable set is rejected. `Tung.Core.Universe` keepeth a satisfying
  assignment and solveth each new constraint from it.
- a source obligation that no assignment meeteth nameth where its conflict
  was written. elaboration remembereth the written `*` or global name each
  universe hole came from; the failure findeth the least held constraints
  that conflict with the new one and carrieth the origins of their holes as
  related sites, which diagnostics render as `line:column` lines. a hole
  made only by inference hath no origin, and a conflict of such holes alone
  keepeth the plain message.
- the kernel rechecketh generalised terms with rigid parameters and proveth
  every generated obligation from the declared assumptions.

### paths

the core is a cartesian cubical type theory after
[ABCFHL](https://arxiv.org/abs/1712.01800), as
[redtt](https://github.com/RedPRL/redtt) and
[cooltt](https://github.com/RedPRL/cooltt) are. [paths](language.md#paths)
giveth the source syntax.

- the interval hath the points zero and one and its variables, with no
  operations: no meet, join, or reversal, so there are no connections, and
  squares that de morgan cubical type theory buildeth from them are built by
  composition. `Tung.Core.Interval` keepeth a point and a face.
- a face is a conjunction of equations between points, as `i = 0` or the
  diagonal `i = j`. `Tung.Core.Interval` solveth it by union of classes: a
  class with both endpoints maketh the face impossible, and otherwise each
  variable mappeth to the least point of its class, an endpoint if the class
  hath one, else its least variable. that substitution is the face's normal
  form, so equal faces are equal values and quote to equal equations; a face
  with no equations left holdeth.
- the interval `Interval` is no type: it is only the domain of a product or
  lambda, and a product over it inhabiteth its result's universe. functions
  out of the interval are kan, since coercion and composition act on them
  pointwise. the interval is no let annotation, and no function or path
  yieldeth an interval value, so an interval value never leaveth a function
  or path.
- an interval variable is an ordinary neutral local whose type is the
  interval, so holes capture it, pattern unification solveth over it, and η
  treateth it as any local. the endpoints are the only other interval
  values.
- `Path family left right` bindeth an interval variable in its family, which
  must be a type; the path type inhabiteth the family's universe. `left` must
  have the family's type at zero and `right` at one. the primitive
  `path: [A: [𝕀; *]; 0 A; 1 A; *]` is a checked transparent definition whose
  body is this term.
- `PathLambda body` bindeth an interval variable. its type is its body's type
  over that variable, from the body at zero to the body at one; the endpoints
  are evaluated glued.
- `PathApply path point left right` applieth a path at a point and nameth
  the endpoints of the path's type, which the kernel checketh against that
  type. at zero or one it computeth to the named endpoint whatever the path,
  so a variable path at an endpoint reduceth; a path lambda is instantiated;
  any other path is a stuck neutral that keepeth the endpoints. conversion
  and folded equality ignore the named endpoints, which typing fixeth.
- conversion compareth path types, path lambdas, and stuck path applications
  by structure under a fresh interval variable, and hath path η: a path
  lambda equaleth any path whose application at a fresh variable equaleth its
  body. the expansion taketh its endpoints from the lambda.
- elaboration checketh an interval value against the interval: `0` and `1`
  are read as the endpoints wherever an interval value is expected, since no
  function yieldeth an interval value. `𝕀` is read as the interval where no
  local or import shadoweth it, and only as a function input's type.
- a lambda checked against a path type is a path lambda; its body at each end
  is unified with the type's end. an application whose function's type
  forceth to a path type applieth the path at its next explicit input,
  checked as an interval value, and nameth the type's folded ends.
- a path checked where a function over the interval is expected becometh the
  lambda that applieth it, and such a function checked where a path is
  expected becometh the path lambda that applieth it, whose ends the expected
  type then fixeth. the tidier's η-reduction of `{i ^ i p}` to `p` thus
  keepeth its meaning.
- the unifier compareth interval values as points, path types and path
  lambdas under a fresh interval variable, and stuck path applications by
  their paths at equal points, with path η against a rigid side.
- `Coerce family from to value` is cartesian coercion, `coe`: it taketh
  `value`, of the family at `from`, to the family at `to`. the family is
  scoped over one interval variable; both points are checked as interval
  values. no face is needed, since coercion goeth between any two points.
  the primitive `coerce: [A: [𝕀; *]; r, s: 𝕀; r A; s A]` is a checked
  transparent definition whose body is this term, and
  `transport: [A: [𝕀; *]; 0 A; 1 A]` is coercion from zero to one.
- coercion computeth after ABCFHL. from a point to itself it is the value,
  whatever the line. otherwise the line's type former at a fresh variable
  chooseth the rule, and a level that no context hath serveth as that
  variable, distinct from every point the rule meeteth. a universe line, and
  a line of a family without parameters or indices or of a host value type,
  keepeth the value: such a line is constant whatever is substituted, so the
  rule is stable. a product over the interval coerceth its result
  pointwise. any other product from `r` to `s` taketh an input `x` of its
  domain at `s`, carrieth it to each point `k` by coercion from `s` to `k`
  along the domain, and coerceth the function's result at the input carried
  to `r` along the codomain at the carried inputs. a line of path types
  `i ↦ Path (A i) (a i) (b i)` taketh a path `p` to the path that at `j` is
  the composition from `r` to `s` along `i ↦ A i j` of `p` at `j`, whose
  cases are `a` where `j` is zero and `b` where `j` is one. a line of an
  indexed family without parameters carrieth every value formally, as the
  next rule saith, so a constructor, a path constructor at its points, and
  their ends agree. a line of any other family, whose parameters may move,
  taketh a constructor applied in full
  to the same constructor at the parameters at `s`: each
  field is coerced along its type at the moving parameters and at the
  earlier fields carried from `r` to each point, and a field whose type
  nameth no earlier field taketh its line from the parameters alone. in an
  indexed family the moved constructor's own indices `J k`, at the fields
  moved to each point `k`, need not be the line's indices `I k`, so it is
  then carried formally from `s` to `r` along the line at the parameters at
  `s` whose indices at `y` are the composition from `y` to `s`, along the
  index telescope at the parameters at each point, of `J y`, whose side is
  `I s` where `y` is `r`. that carriage must go between the coercion's own
  points: one from zero to one would remain where `r` and `s` meet, though
  the coercion is its value there, and computing before a face maketh them
  meet would then differ from computing after. the
  telescope composeth as an η-family's fields, an index whose type nameth an
  earlier one along its type at the earlier ones composed. such a line
  taketh a formal composition to the composition at `s` of the base
  coerced, its sides coerced at each point, as cavallo and harper give. it
  taketh a formal coercion from `a` to `b` along indices `x ↦ K x` through
  the square `Q x i`, the composition from `r` to `i` along the index
  telescope of `K x` whose side is `I k` where `x` is `b`: the value is
  coerced along `i ↦ Q a i`, then carried formally from `a` to `b` along
  `x ↦ Q x s`. any other line, as a neutral type, and a family's value that
  is none of these, is stuck as a neutral that keepeth its line, points, and
  value.
- a formal coercion `carry`, after cavallo and harper's `fcoe` and cubical
  agda's `transpX`, is a coercion along a line of an indexed family whose
  parameters stay put. the kernel typeth it as a coercion whose line, at a
  fresh point and at zero, is one indexed family with convertible
  parameters. from a point to itself it is its value; otherwise it is a
  neutral that only an eliminator taketh apart. coercion along a family
  without parameters maketh it of any value, and coercion pushing into a
  constructor of an indexed family with parameters maketh it, whether or
  not they move, since a rule that pushed only when they move would not
  be stable: a substitution that stilleth them would turn the pushed
  fields into fields coerced along a still line, which are not the fields
  themselves. whether a family hath parameters no substitution changeth. it hath no source form, and printeth as
  `A carry r s a`.
- the rules build their lines as functions of the interval value, a closure
  form beside the term closure: evaluation hath no depth from which to name
  a fresh variable, and quotation and folded equality apply such a line to a
  fresh local.
- conversion and the unifier compare stuck coercions by equal points, their
  lines under a fresh interval variable, and their values.
- a check under a face runneth in a restricted context: each variable that
  the face's substitution mappeth becometh its point there, which may be
  another variable, and every value and type of the context is quoted and
  evaluated again, so a let's value that nameth a substituted variable
  computeth. a quoted context value nameth only variables, since evaluation
  inlineth a let's value. a face that cannot hold needeth no check.
- `Compose type from to cases base` is homogeneous composition, `hcom`,
  from the point `from` to the point `to`. each case is a face, written as
  its equations, and a side scoped over the composition's interval variable.
  `type` must be a type and `base` of it. each side must have `type` over the
  variable only on its face, in the context restricted to the face, as in
  ABCFHL; a side whose face cannot hold needeth no type. under each case's
  face the side at `from` must equal the base, and under the meet of two
  cases' faces the two sides must be equal.
- composition computeth after ABCFHL. a case whose face cannot hold is
  dropped. from a point to itself the composition is its base; otherwise a
  case whose face holdeth giveth its side at `to`, before any rule of the
  type. otherwise each side is restricted to its face before a rule readeth
  it, since it is typed only there, and the forced type chooseth: a product composeth its result
  at each input, the sides applied there; a path type composeth the family
  at each point `j`, the sides and base applied at `j`, with the type's ends
  as two more cases where `j` is zero and one. a family with η, which hath one constructor,
  no indices, and no recursive field, composeth each field, the sides
  projected: a field whose type nameth an earlier field is composed
  heterogeneously along its type at the earlier fields composed to each
  point, and any other homogeneously in its type. in any other family
  without indices the composition is formal, named `composed` in these
  documents, after cavallo and harper, and it printeth as the `compose` it
  came from: a neutral that keepeth the type, the points, the cases without
  a repeated face, and the base. it is formal even when its base and sides
  are one constructor or one literal, since an eliminator computeth on it:
  were `{_ ^ {j = 0 ^ 3}} compose 0 1 3` the literal `3`, a face that later
  holdeth would give an eliminator's method at `3`, which the rule below
  turneth into a composition in the motive, and these differ without
  regularity. any other type is stuck as the same neutral.
- an eliminator computeth on a formal composition of its own family: the
  eliminator applied to `compose^{r→s}(M; φ ↦ N)` is the composition from
  `r` to `s` along the motive at `compose^{r→k}(M; φ ↦ N)` for each point
  `k`, of the eliminator applied to `M`, whose sides are the eliminator
  applied to each `N` restricted to its face. in an indexed family the
  motive taketh the composition's indices first. an eliminator computeth on
  a formal coercion `carry^{r→s}_{x.I x}(M)` as coercion from `r` to `s`
  along the motive at `I k` and `carry^{r→k}_{x.I x}(M)`, of the eliminator
  applied to `M` at `I r`. any later arguments are applied to the result. a
  composition whose type is another family, or one at a point from which
  the composition is its base, is not this case.
- composition in a universe from `r` to `s` is, after ABCFHL, the glue type
  of the base with a case for each side, its type the side at `s` and its
  equivalence coercion along the side from `s` to `r`, and a case where `r`
  equaleth `s`, the base itself by coercion along the constant line. so
  where a face holdeth it is that side at `s`, and from a point to itself
  it is the base.
- `coerce_≃: [A: [𝕀; *]; r, s: 𝕀; r A ≃ s A]` is coercion from `r` to
  `s` as an equivalence, an ordinary definition that the kernel checketh
  before any module, as it doth `path`, `coerce`, and `transport`.
  applied in full it is a folded value, as a transparent definition is: it
  is quoted, and folded equality compareth it, by its inputs, and it
  unfoldeth only when a field is read. so a type composed in a universe
  quoteth as large as its source. after ABCFHL, its function is coercion
  from `r`, and its other fields are the identity equivalence's at `r`,
  coerced along the line of their types for the function that coerceth
  from `r` to each point; the function there is coercion to that point,
  which is the identity at `r`, so each line beginneth at the identity's
  field type. the identity's contraction of a fibre's path is the square of
  the path at the meet of two points, built by composition as
  `homotopy/path.tung`'s `meet` is.
- coercion along a line of glue types readeth the line at a fresh
  variable and restricteth it to points; every later step taketh fresh
  variables below that one, since a restricted value would read a fresh
  variable of the same level as the one it replaced.
- heterogeneous composition along a line of types from `r` to `s`, which
  coercion's path rule useth, coerceth the base from `r` to `s` and each
  side from its own point to `s`, and composeth the results in the line's
  type at `s`.
- conversion compareth compositions by equal points and face terms, their
  types, their sides under a fresh interval variable, and their bases. sides
  are compared everywhere, though they matter only on their faces, so
  conversion is incomplete there; the unifier compareth stuck compositions
  alike. evaluation keepeth a glue term's parts folded, so a `coerce_≃` in
  them unfoldeth only when read.
- partial elements are not first-class, by design: a system existeth only
  inside `compose`, `glue`, and `englue`, and a face is never a variable,
  as in the cartesian cubical type theory of angiuli, brunerie, coquand,
  favonia, harper, and licata. univalence, higher inductive types, and
  canonicity need no more. a type of partial elements in a universe would
  let coercion build an element of `1 A` from the empty system at `0 A`,
  so it would need a sort of types without composition, as cubical agda's.
- elaboration readeth `sides compose r s base` where no local or import
  shadoweth `compose`, and rejecteth it with other inputs after its system. `sides` is a lambda `{i ^ …}` over a
  case function whose rows are systems' cases: each pattern is an equation
  `r = s` between interval values, and a row's face is where all its
  equations hold. a point is checked as an interval value under `i` and must
  not name `i`. each side is checked at the base's type, which a checked
  `compose` taketh from the expected type. `compose` goeth from `r` to `s`,
  and since `s` may be a variable, the filler from `r` is the path
  `{j ^ sides compose r j base}`, with no form of its own. the kernel's
  rule then checketh agreement, through the unifier.
- `≃` is a primitive inductive family `[*; *; *]`, with a universe level
  for each side and its result in their maximum, whose one constructor
  `equivalent` hath five fields, as `Tung.Core.Host` giveth them: the
  function `f`, the centre of each fibre, the centre's path, each fibre's
  point contracted to the centre, and its path contracted to the centre's
  path. a fibre over `b` is a point `a` with a path from `b` to `a f`. the
  kernel readeth the fields by index, so it dependeth on no library type.
- `Glue base cases` is a glue type. each case is a face, written as its
  equations, a type, and an equivalence. `base` must be a type; under each
  case's face, in a restricted context, the case's type must be in the
  base's universe and its equivalence of `≃` at that universe on both
  sides from the
  case's type to `base`; under the meet of two cases' faces their types and
  equivalences must be equal. a glue type inhabiteth the base's universe.
  a case is typed only on its face, unlike a composition's side.
- `GlueIn base cases value` is a glued value, each case a face, a type, an
  equivalence, and a side. `value` must be of `base`; under each face the
  side must be of the case's type and the equivalence's function applied to
  it must equal `value`; sides agree under meets. its type is the glue type
  of `base` and the cases without their sides. `Unglue base cases value`
  taketh `value`, of that glue type, to `base`.
- evaluation droppeth a case whose face cannot hold. a glue type with a case
  whose face holdeth is that case's type, and a glued value that case's
  side. `Unglue` of a value under a holding face applieth that case's
  function to it; of a glued value it is the base value; otherwise it is a
  stuck neutral that keepeth the glue type's base and cases.
- a value is restricted to a face by substituting its interval variables
  by their points and computing again each stuck form that the
  substitution unblocketh: applications, projections, path applications,
  coercions, compositions, and unglues. a term closure substituteth its
  environment before it runneth, and a native line its result, running
  with fresh variables below every replaced one: a replaced variable may be
  a probe, which the running rule would otherwise take for its own fresh
  variable. the glue rules use it to compute a case's parts only on its
  face, and composition to read a side on its face.
- coercion along a line of glue types computeth after ABCFHL. the line is
  probed at a fresh variable. the value is unglued with the cases at `r`
  and composed heterogeneously along the base's line, with a side for each
  case whose face nameth no line variable: the value restricted to that
  face, coerced along the case's type, and taken to the base. then under
  each case's face at `s`, a fibre of its equivalence over that composition
  is extended from the partial fibres already known, where a constant face
  holdeth or `r` equaleth `s`, by composing the fibre's centre along its
  contraction. the base value is composed from zero to one along each
  fibre's path, the known faces standing still, and glued with the fibres'
  points.
- composition in a glue type composeth each case's value in its type under
  its face, and composeth the base value, unglued, with the sides unglued
  on their faces and each case's composition taken to the base by its
  function as further sides; the result is glued with the cases'
  compositions.
- conversion compareth glue types, glued values, and stuck unglues by
  structure with equal faces, and hath glue η: a glued value equaleth any
  value whose unglue equaleth its base value and which equaleth each side
  under its face. the unifier compareth glue forms by structure alone.
- elaboration readeth `cases glue base`, `cases glued value`, and
  `value unglue` where no local or import shadoweth those names. `cases` is
  a case function whose rows are systems' cases, as for `compose` but
  without a variable of its own. a glue type's base is inferred, and each
  case is checked, in the context restricted to its face, as an equivalence
  from a hole of the base's universe to the base. a glued value is checked
  only against an expected glue type with as many cases: its value against
  the base and each side, restricted to its face, against its case's type;
  the kernel checketh the sides' images. `unglue` inferreth its value's
  type, which must force to a glue type.
- the runner runneth a path lambda as a function of a point and a path at
  zero or one as that end of its type. it hath no rules of its own for
  types or the cubical forms: a type, an interval point, and every
  coercion, composition, glue form, and path constructor are evaluated by
  the kernel's normaliser, with the runner's environment carried across.
  a runtime value crosseth as the kernel holdeth it: a literal as itself,
  a constructor with placeholders for its discarded parameters, since the
  kernel's rules read a family's parameters from the line, a function or a
  path as a native closure, which the kernel applieth with either
  plicity, and an effect, a task, or a failure as a constant that no
  global nameth, which standeth inert and is a failure when it returneth.
  a kernel value returneth as a literal, a function, or a path;
  a neutral headed by a constructor, a fixpoint, or a host operation is run
  by the runner's own entry for that head, and any other, as a type or a
  formal coercion, stayeth a kernel value, which an eliminator or a field
  handeth back to the kernel. a program's interval values are
  zero and one, so every face of a composition it reacheth is true or
  false; a formal composition left with no case is observed as its base,
  which its filler joineth to it, as any observation of a set must agree.

### logical boundary

the pure core is a fragment of cartesian cubical type theory, as ABCFHL,
redtt, and cooltt have, with glue types, univalence, and composition in
universes. along each axis:

- universes are predicative: `Sort u : Sort (u + 1)`, a product inhabiteth
  the maximum of its parts' universes, and inference never permitteth
  `Sort u : Sort u`.
- universes are not cumulative: conversion compareth levels exactly, so a
  type in `Sort u` is not in `Sort (u + 1)`. universe polymorphism standeth
  in for cumulativity, as in lean and agda: each `*` hath an inferred
  level, and a declaration is generalised over its levels.
- there is one hierarchy of universes and no separate sort of
  propositions. `Sort 0` is an ordinary data universe, not an impredicative
  `Prop` or a strict `SProp`. a proposition such as `a = b` is a type
  there, its proofs are values, they are not definitionally irrelevant,
  and matching on a proof may compute data without restriction. only
  structure eta maketh the values of a fieldless family, as `𝟙`, equal.
- equality is intensional: there is no equality reflection, and
  conversion is decided by evaluation. the inductive `=` hath no axiom K,
  which univalence would refute; the cubical paths give function
  extensionality, through which `equal.tung` proveth it for `=`.
- the cubical part hath a cartesian interval, without meet, join, or
  reversal; faces with diagonals; dependent paths; coercion between any two
  points; homogeneous composition; glue types and univalence; composition
  in universes; and formal composition in families and formal coercion in
  indexed families, which eliminators compute on, as [paths](#paths) saith.
  there is no regularity, so coercion along a line that standeth still is
  the value only up to a path. univalence is a theorem: the library
  proveth that `≃_to_≡` and coercion along a path of types undo each
  other, that being an equivalence is a proposition, and so that
  `(A ≃ B) ≃ ({_ ^ *} path A B)`; `≃` hath a universe for each side, so
  it joineth a universe and the one above without cumulativity. higher inductive
  types have path constructors of any dimension, in indexed and mutual
  families, as [higher inductive types](#higher-inductive-types) saith, so
  set truncations and set quotients are types. partial elements are not
  first-class: a system existeth only inside `compose`, `glue`,
  and `englue`, so a face is never a variable. canonicity is
  not proved: a closed value of a family should be a
  constructor, a formal composition, or a formal coercion, as in cavallo
  and harper's computational type theory.
- inductive families are strictly positive, with generated eliminators.
  recursion goeth through checked eliminators, and
  runtime effect loops do not reduce in conversion.

`sorry: [@A: *; A]` can inhabit an empty type, so the language with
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
of their correctness. a modelled host operation stayeth a trust dependency:
its model is checked against the operation's equations, but that the native
implementation satisfieth them is trusted; the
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
one expression parser and lexical namespace, and the kernel rechecketh every
completed definition and expression. a let's or bizen's recheck runneth beside
the elaboration of what followeth it, but no module, nor one that bringeth it,
is given out, saved, or run before the kernel hath accepted each of its
definitions. the first refusal in source order is the one told. an expression
is rechecked before public normalisation.

elaboration readeth the type of a term that it built from checked parts,
without checking those parts again, as lean's `inferType` doth. it checketh a
built term in full only where that solveth something, as the universes of an
eliminator applied to its parameters.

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
  shadoweth them. `=` and `=1` come from the ordinary module `equal.tung`.
- local bindings are sequential and shadow visible names. binder annotations
  and local initialisers see only earlier bindings.
- a let whose body hath a free reference to its own name is recursive, unless
  a binding of that name is already visible, as an import, an outer local, or
  an active enclosing recursive binding, which the reference then denoteth. a
  header, lambda, product, case variable, or local let may rebind the spelling
  without making the let recursive. a recursive let needeth an annotation, and
  an ascribed body `let f ^ (body: type)` counteth as one.

### binders, holes, and checking order

- bracket binders scope over later domains and results; bare and `_` slots add
  binder depth without a name. named header slots and `@:` requirements lower
  to lambdas and precede bare slots. a header slot may bind a pattern,
  `a ⸴ b: A ∧ B`: the lambda bindeth a hidden local the body matcheth. a
  let's bracket that endeth in `;`, as `let f: [a:;] ^ a`, leaveth its result to
  inference; one that endeth in a binding slot is rejected by the parser.
- the parser expandeth a slot group, `a, b: A`, to one slot per name, each
  with its own copy of the type's syntax, so `A` is elaborated once per slot
  in that slot's scope; core and its renderer never see a group, and the
  renderer joineth adjacent slots whose marker and printed type agree when the
  type mentioneth none of them.
- a header requirement bindeth its inputs before any step readeth a bracket:
  in a slot whose type applieth a visible class, each bare-name argument that
  no visible name and no slot of the bracket bindeth becometh a slot with an
  inferred type just before it, `@` arguments first as `@:` inputs, then the
  rest as written ones. the rewrite is on source, so uniform parameters, a
  bizen header's names, and lowered slots count the inputs as elaboration
  doth; a let's lowered lambda gaineth binders at the same places. the slot's
  class then addeth its own header's requirements, as `@:` slots. a class
  keepeth them, and all its ancestors, as `ClassUse`s: a class with the
  positions of its arguments among the explicit parameters, so what one
  requirement needeth and another giveth are compared as source. one with an
  argument that is no such parameter is not kept, and must be written. in a class
  header an input becometh an implicit class parameter. a parent, which
  standeth after the header, bindeth none.
  class members are not rewritten, since an input there would be a dictionary
  field, nor are brackets inside a slot.
- a class's parents, after its signature, are fields, not parameters, so no
  parameter's type can use one, while any other requirement of the header is a
  parameter that search findeth. yet a parent may be all that
  fixeth the type of a parameter written `A:`. the
  signature is elaborated first, then each parent under its parameters and
  the parents before it, as the constructor's fields are; the parents are
  dropped and only the equations they solve remain. an implicit class
  parameter is inferable when a later explicit parameter's type nameth it, or
  the type of a later inferable implicit one, as `@object: *` before
  `@a: object` and `f: a → b`.
- a class's parent that overlappeth an earlier one is merged by
  `Tung.Source.Parent`, as in lean's `extends`. two dictionaries overlap when
  one ancestor class is reached from both at arguments that unify and hold no
  hole; only parents already bound are compared, never a header requirement.
  such a parent is no field. its dictionary is rebuilt, recursively by its own
  parents: a parent that is already known is used, one that overlappeth is
  rebuilt in turn, and one apart, or a member, becometh a field of the new
  class. while the constructor is elaborated the rebuilt dictionary is a
  defined local, and the constructor's type hath it substituted. η on one-
  constructor types maketh `d.high` hold `d.low`'s ancestor
  by conversion, so the kernel hath no rule for it.
- `classPieces` keepeth, for each parent, `Nothing` when it is whole, else the
  path of each new field within the parent's dictionary. a merged parent's
  accessor is elaborated after the constructor, with the class's universe
  parameters rigid, and is an inherited instance like any other. later
  accessors' types name it in place of the rebuilt dictionary.
- a bizen findeth or buildeth a merged parent as it doth a whole one, then
  giveth the constructor its pieces, whose types must convert to the fields'.
  the check faileth when the parent's dictionary holdeth another ancestor than
  the parents before it.
- a bizen's parent whose class arguments are known is found before the
  members are checked, so a member's type computeth through it: `closed`'s
  members reach `→` through `monoidal` and `category`.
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
  type, or whose own type, is still a hole or waiteth on one, and a lambda
  whose own type, or an unannotated input's type, waiteth on one: a hole
  standeth for it, later arguments are checked, and then it is checked against
  the fixed type. so `{ ∅ ^ 𝟘, _ ‥ _ ^ 𝟙 } rewrite p only` learneth its
  input type from `p`. a function given a case function directly, as in
  `({a ⸴ b ^ =1} extend) =¨ f`, waiteth the same way while its input's type
  nameth a hole, but only for the later arguments, since the goal may hold
  larger terms; one given it deeper down doth not, since its inner application
  waiteth. a bare case function whose input the later arguments leave unknown
  waiteth until the result meeteth the expected type, so
  `{(a ⸴ b) ⸴ c ^ a ⸴ (b ⸴ c)}`, given for a morphism `a → b` of a
  category whose dictionary is still a hole, learneth from the goal's objects
  that it is a function, and `{f ^ only f}` in `yoneda.tung`'s
  `hom_⟶_representation` applieth such a morphism. a lambda whose input's type
  is only a hole is checked in place, since its body may fix the hole, so one
  whose body matcheth inside a larger expression needeth a binder annotation. a
  written binder type is unified with the goal's and is then the input's type,
  so the body may apply the input while the goal's type still waiteth.
- before a lambda or case function argument is checked, the instance goals
  whose inputs earlier arguments fixed are solved, since its inputs' types
  may wait on them: once `@(* dual)` is written, the morphisms `a → b` of the
  category on `* dual` compute to functions the other way round.
- an input checked after later ones filleth the hole that stood for it with
  its checked term, which is not checked or evaluated again, as the kernel
  rechecketh the final term: inferring it anew would meet its type's
  relation unfolded, and evaluating a proof runneth it, as `real~·_zero`'s
  chain of real identities.
- with an expected type, a function whose result nameth an omitted implicit
  family, a parameter whose type endeth in a sort, learneth the family from
  the goal before the explicit inputs whose types mention it are checked, as
  lean propagateth the expected type first. when the result applieth the
  family, as `rewrite`'s property, occurrence abstraction thus findeth it in
  the goal, as lean's `elab_as_elim`. when the result or the unapplied rest of
  the function's type only mentioneth it, as `map₂`'s `C quotient relation″`,
  the goal fixeth it by name: from an input, `?r a a` meeting `a = a` would be
  solved by abstraction as `{_, b ^ b = b}`, and `?r a b` meeting `a ≈ b`
  would meet `≈` unfolded and search the normal forms of real arithmetic. a
  family that a requirement mentioneth is a class carrier, found by instance
  search instead.
- an expected implicit product introduceth its binders before any expression
  that doth not bind them itself, as in agda, so a polymorphic name meeteth a
  polymorphic type. a polymorphic value checked against any other type, even
  an unknown one, is specialised. so an equation between polymorphic
  functions nameth its type, as `f = @[@a: A; a B] g` in `equal.tung`'s
  `extend_implicit`; `f = g` would compare `f` and `g` at a fresh implicit
  input.
- an ascription with holes first learneth from the expected type. a header
  binding its own implicit slots, as a local `[@A:; a, f:;] ^ …`, is unified
  with the expected type first; when they agree the body is checked against the
  expected type, so untyped slots have known types, and otherwise against the
  written type, then specialised. an expected type that is still a hole, as a
  constructor's input before its result meeteth the goal, saith less than the
  annotation, so the body is checked against the written type.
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
  the telescope at every binder, quadratic in the context's length. the body's
  type is read from its head, a local or a global, by the inputs it holdeth,
  as lean's is: its parts were checked where they were written, and checking
  a whole dictionary's proofs again at each attempt cost most of a hard
  proof. any other body is inferred, and the kernel rechecketh the final term.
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
  dictionaries are coherent. so `one ⊑1` against `(one ⊑ one) = yea`
  over `ℚ` fixeth the carrier through `⊑`'s type input. the attempt may fix a
  hole through a definition that is not injective: `?a + 0 = b + 0` fixeth
  `?a` as `b` though another solution may exist, a guess lean and rocq also
  make. an annotation or `@` argument chooseth otherwise. a side whose forced
  form is a computation stuck on such a hole is unified by its inputs only
  against a computation stuck on a local, as `?m twice = b twice`, which
  unfolding never decideth; against anything else the equation waiteth, so
  `?y erase = right erase` waiteth until a later input fixeth `?y`, since
  `right erase` computeth. a stuck eliminator or host computation is no
  constant application at all, for its result determineth no input.
- two applications of different constants are not forced at once: a folded
  side is first unfolded one definition at a time, each unfolding keeping the
  definitions it nameth folded, until its head is the other side's constant,
  and the two are compared there. where neither side reacheth the other's
  constant, they are compared at the first constant that both reach, as a bizen
  and a dictionary's parent that one function giveth do; only when there is none
  are both forced. a field of a folded value is a head too, and
  unfoldeth with its value: the field is read, still folded, from what the
  value unfoldeth to. so `#instance_n` against a parent projection of
  another bizen's dictionary meeteth at `#instance_n`, without either
  dictionary, nor the proofs of its laws, being taken apart; those proofs may
  compute far, as one through `extend` doth. one field of two
  unlike values, as the `preorder` that a type's `presemilattice_lower` and
  `presemilattice_upper` each hold, is followed on both sides to the first form
  that they share but for universe levels, which are then equated; where they
  share none, each side taketh one step. a bizen's parent found while its
  members are checked is such a projection in every member's type, so the
  laws of a `lattice_distributive` bizen meet their `⊓` this way rather than by
  comparing two dictionaries' law proofs.
- while one equation is unified, a pair of sides found unequal is
  remembered, and meeting it again faileth at once, as lean's
  definitional-equality cache doth. unfolding `(a -) + (a + e)` against
  `(a -) + (a + c)` copieth `a + e` and `a + c` into every field of the
  rational, integer, and natural models, and each copy would be compared
  afresh. a pair is remembered only when a side may unfold, its
  mismatch is no universe conflict, neither side hath a hole, and neither
  nameth a local bound inside the equation, since two binders at one depth
  may have different types and every value of a fieldless type is equal.
  a waiting equation retried meanwhile hath its own context and its own
  record, and a trial undone keepeth the pairs it found, which hold
  whatever it solved. the sides are quoted only to remember a failure or to
  look a pair up while some are remembered, since correct proofs rarely fail
  and quoting every equation's sides would cost more than the cache saveth.
- pairs found equal are not remembered, though lean's kernel doth so: tung's
  would have to keep a pair's universe obligations, which a trial undone
  droppeth. nor are proofs of `=` sealed: measured, it saved a tenth, and a
  sealed lemma would no longer compute on an equation that univalence gave.
- two applications of one constant whose inputs settled nothing are likewise
  remembered until a hole is solved: their unfolded sides often hold the same
  inputs, and trying those first at every level would double the work of the
  next. a trial undone keepeth only what it found before it solved a hole.
- two rigid sides each stuck as a field or an eliminator are first compared
  folded and blind to universe levels, a glued definition being unfolded
  only against a side that is not the same call; when they agree, the level
  pairs they differ in are obliged in one trial, as lean equateth the level
  holes of two occurrences of one constant. two unfoldings of a relation lifted out
  of `ℝ quotient ≈` are stuck eliminators whose universe-polymorphic globals,
  as `quotient` and `=`, carry fresh level holes at each use, and congruence
  would open their methods' closures node by node, each global's levels in a
  trial of its own. when the levels conflict, ordinary unification
  proceedeth.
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
- the exception is a field of a hole against the same field of a stuck value
  without holes, split at once by first-order approximation, as lean's
  `@hom ?c ?i a b =?= @hom c i x y` is: `?d.→ a b = e.→ c d` becometh
  `?d = e`, `a = c`, and `b = d`, undone if they contradict. the hole must be
  an instance goal's dictionary, since dictionaries are coherent, or else
  a hole whose type equaleth the stuck value's local's, which is equated
  first, as two bundles' fields of one index need not agree. so `f →· g` with two categories in scope taketh
  its category from `f`'s morphisms, and a component of type
  `(a F.main) → (a G.main)` fixeth the functors it nameth. it is a guess as lean's is: against
  `((b G.main) F.main) → b`, `(a ?F.main) → a` taketh `F` where
  `G ⟶· F` was meant, so such a call writeth the composite.
- a one-field wrapper's projection of a hole is not inverted: `?x unmake = ℤ`
  waiteth, so the dual objects behind a function, as `@(ℤ dual~make)`, are
  written.
- every term hole must vanish before the kernel check; universe holes may
  still generalise under valid constraints.

## inductive declarations and proofs

```tung
type ℕ: * {
  zero: ℕ,
  next: [ℕ; ℕ]
}

let rebuild: [a: ℕ; ℕ] ^
  {_: ℕ ^ ℕ} recur ℕ zero {n, ih ^ ih next} a

type identity: [A: *; a: A; A; *] {
  refl: A identity a a
}

let rewrite: [@A: *; @a, @b: A; proof: A identity a b;
  family: [A; *]; value: a family; b family] ^
  {c, _ ^ c family} recur identity @A @a value b proof
```

### families

- `type name:signature { … }` declareth a family whose constructors share the
  ordinary namespace. the eliminator is not a name: `recur name` denoteth it,
  resolving `name` as a family; a name resolving to anything but a type or
  class is rejected.
- the prefix of named slots and requirements in the outer bracket declareth
  uniform parameters; later bare slots and a nested result product declare
  indices. a header slot is a parameter only while every constructor's result
  passeth it unchanged, so the slots after it are indices, as in
  `type tag: [a: *; *] { integer: [ℤ; ℤ tag] }`. only parameters scope over
  constructor annotations. inherited constructor and eliminator parameters
  are implicit whatever their visibility in the family; one written
  `@: object: *` stayeth one that no call writeth, and counteth as a parameter,
  since no result can write it. so doth an unnamed requirement, as
  `@: A ring`, which search filleth: it needeth no name to scope over the
  constructors.
- every constructor stateth its type, as in a GADT, and returneth a saturated
  application of its family with unchanged parameters. fields must fit the
  family's universe.
- a constructor's signature is stored as a declared type is: a field that
  nameth no group family keepeth its definitions folded, so `valid: at
regular_holdeth` in `_real` is not unfolded into the rational computation it
  nameth. the family's signature and its uniform parameters stay folded too,
  since they name no group family and parameters are matched by conversion:
  normalised, `bundle reciprocal: [s: ℝ quotient ≈; *]` would unfold `≈`
  into real equivalence. the
  result and every field naming a group family are normalised, since
  positivity readeth their structure; a folded field hideth no family, for
  every definition it nameth was checked before the group.
- a recursive field is a group family, or a function ending in one whose
  inputs mention no group family, as `[X; F freer A]`; it must occur strictly
  positively, after aliases are normalised. recursive occurrences supply every
  parameter and index, with shared parameters unchanged. negative occurrences
  and group families inside their own arguments are rejected.
- `recur name` taketh the implicit parameters, a motive over the indices and
  value, one method per constructor in order, the indices, and the value. each
  recursive field is followed by its hypothesis; for a function field `k` it
  is `[inputs; motive (inputs k)]`.
- induction computeth on constructors and stayeth neutral on variables.
  arbitrary recursive lets remain errors; source patterns compile to
  eliminators.
- the identity family above giveth intensional equality and path induction:
  `rewrite` computeth to its value on `refl`. there is no equality
  reflection or proof irrelevance.

### mutual groups

- a dependency cycle of `type` declarations alone formeth a group, ordered by
  source position; no keyword is needed. a cycle of plain lets whose
  annotations name none of them is [lowered to one
  eliminator](#mutual-lets). a cycle through any other declaration is
  rejected, and imports stay acyclic.
- signatures are checked before the families enter the environment and cannot
  depend on group members. names and constructors are inserted atomically
  once the whole group checketh.
- members share one parameter telescope: counts and visibility agree, domains
  are definitionally equal after renaming, and result universes are equal.
  index telescopes may differ. signatures and constructors are generalised
  jointly over the group's canonical universe vector, and the group exporteth
  its shared constraints.
- the group's `recur name` taketh the shared implicit parameters, one motive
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
- a nested `recur` taketh root motives, then specialised container motives,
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

### higher inductive types

[`higher.tung`](../byspel/higher.tung) showeth a circle, a suspension, and a
sphere; [`homotopy/truncate.tung`](../library/homotopy/truncate.tung) the
propositional truncation; and [`homotopy/quotient.tung`](../library/homotopy/quotient.tung)
the set quotient.

- a path constructor is a constructor whose result, after its fields, is a
  path type of its own family, `{_ ^ D args} path l r`, or a path of such
  paths: a square `{_ ^ {_ ^ D args} path a b} path l r` hath dimension
  two, and each further layer one more. the innermost type is an
  application of the family at the unchanged parameters and at any
  indices, and no layer's line may name an interval variable: "a path
  constructor's path must stay in its own type".
- a path field is a field whose type is such a path of the family. it is
  recursive, taketh no inputs, and must stay in its own type; a field
  that taketh inputs and returneth a path of the family is rejected as "a
  path field cannot take inputs".
- an indexed family may have path constructors, as may a mutual group. a
  family that recurreth through a container may not, nor may the container,
  which nested recursion specialiseth into a private target, so `tree` hath
  no field of type `tree truncate`: "a path constructor's type cannot recur
  through a container" is reported after specialisation.
- constructors are checked in written order, each with the earlier ones
  known, so the ends `l` and `r` may name earlier constructors; a later one
  is unknown. elaboration likewise maketh each constructor's elaborated
  signature a provisional definition for those after it, its universe holes
  abstracted and supplied again by its name, and joint generalisation giveth
  every constructor named in an end the group's universe vector. the
  nested-container check that runneth first checketh each signature in the
  same order.
- an end is built from earlier constructors, point or path, applied to the
  parameters, the indices, and ends; from recursive fields, path fields
  included, and a mutual peer's fields inside a constructor's arguments;
  and, at dimension two and above, from path lambdas, path applications,
  and the interval variables those lambdas bind. any other end, as a
  function field applied, is rejected: "a path constructor's ends must be
  built from constructors, recursive fields, and their paths".
- the method of a path constructor taketh its fields and hypotheses as a
  point constructor's doth. a path field's hypothesis is a dependent path
  over the motive between the field's ends taken, a path of paths for a
  path field of a square's type. the method is a dependent path, layered
  as the constructor's result, over the motive at the constructor's
  indices: `{i ^ (i (c fields)) motive} path ⟦l⟧ ⟦r⟧` at dimension one.
  `⟦e⟧` is an end taken by the recursor: a recursive field becometh its
  hypothesis, a point constructor its method applied to its fields, each
  recursive one followed by its own end taken, a path constructor its
  method so applied and then to its points, and path lambdas,
  applications, and interval variables stay.
- induction applied to a path constructor at its points is the method at
  those points, whose type's ends are the recursor applied to the ends,
  lifted through each layer. at zero or one a path application is already
  that end, so the point rules compute it, and they agree with the
  method's ends: the rule check checketh the rule against the path from
  the recursor at `l` to the recursor at `r` with the recursors
  transparent, at each layer, so the point rules must give `⟦l⟧` and
  `⟦r⟧`.
- coercion along a line of a family without indices, whose parameters may
  move, taketh a path constructor at its points, after cavallo and harper,
  to the composition from `s` back to `r` of the constructor at its fields
  moved to `s`, at the same points, with a pair of sides for each layer:
  where that layer's point is zero or one, at each point `k`, the
  constructor's end there, its fields moved to `k`, coerced from `k` to
  `s`. so where a point is an end it is that end coerced. a family without
  parameters coerceth by the constant rule, and an indexed family without
  parameters by the formal one. in an indexed family with parameters a
  path constructor's ends lie at its own indices `J k`, not the line's, so
  the composition is formal in its indices as well, as cavallo and harper's
  `fcom` is. the square `R y x` is the composition from `y` to `x`, along
  the index telescope at the parameters at each point, of `J y`, whose side
  is `I x` where `y` is `r`: so `R y y` is `J y` and `R r x` is `I x`. each
  side coerceth its end at `y` along `x ↦ R y x` to `s` and carrieth it
  formally from `y` to `r` along `y ↦ R y s`, and the base, the constructor
  at its fields moved to `s`, is carried from `s` to `r` alike; the
  composition is at `I s`, which `R r s` is. where a point is an end the
  side's carriage is from `r` to itself, so the result is that end coerced
  along the line itself, as the point rule computeth it. a carriage along
  a line that standeth still is not its value without regularity, which is
  why the sides move with the composition rather than stand at `s`.
- `match` and case functions give a path constructor a row whose pattern
  nameth its points before it, the outer point first: `i loop`,
  `j (i surface)`, or `i (a squash b)`; trailing points, as
  `a squash b i`, are read alike. the row's body is checked at the
  constructor's points as variables, and the method bindeth them as path
  lambdas. each end of the body must unify with the result of the point
  rows at that end, which the match compileth first. a variable or `_` row
  that covereth a path constructor giveth its body at every point, so it
  must agree at the ends too.
- a path constructor's row without its points, as `loop ^ …`, is rejected:
  "a pattern of the path constructor loop taketh its points, as `i loop`";
  so is one with another number of points. rows of one path constructor
  must bind each point to one name: "the rows of loop must name each point
  alike", since an interval variable cannot be renamed by a `let`. an
  input whose type nameth the matched value is reverted beneath the
  method's points, so it is bound at the constructor at those points. a
  match on a type with a path constructor that must carry generalised
  records or a memo is rejected: "a match on a type with path constructors
  cannot carry records of its descendants".
- an index pattern that matcheth a value of a type with path constructors
  by its constructors, as `t: base tag` matched by `d tagged`, is rejected:
  "an index pattern cannot match a value of a type with path
  constructors". unification would eliminate the index into types, which
  needeth a path of types for each path constructor, and path constructors
  join constructors, so equal indices need not be one constructor.
- a recursive call in a path constructor's row may pass a recursive point
  field, as `f map a` in `i (a squash b)`, or a path field at points, as
  `f map (k p)` in `j (i (a flat b p q))`: the call is the field's
  hypothesis, a path over the motive, at the same points. a path built in
  the row, as `k (i (a flat b p q))`, is no direct child and is rejected.
- the runner runneth a path constructor through the kernel, so at zero or
  one it is that end, as any path there.

## pattern matching and recursion

the [walkthrough](../byspel/walkthrough.tung) showeth case functions, `match`, nested
patterns, and structural recursion.

### rows

- `{p, q ^ body, …}` is a case function with one column per pattern; one row
  of plain binders is an ordinary lambda. a row whose binder nameth a
  constructor is a pattern row. leading implicit binders stay lambda binders
  and only the explicit ones form the row, so a header slot named by a
  constructor, as `=1:a = b`, matcheth its input.
- a case function needeth an expected type. a `match` without one inferreth a
  single result type for every row.
- every row hath one pattern per column, also inside recursive definitions.
  written rows are validated, and constructor arguments checked and aligned,
  before recursive clause collection projecteth columns or patterns are
  intersected.
- a name is bound once per written row. a name repeated in a lambda row or a
  let bracket becometh a pattern, so a constructor such as `=1` may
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
- `ℕ` is the inductive family that `number/natural.tung` declareth, with the
  constructors `zero` and `next`, and its names are looked up as any other's.
  literals and `ℤ` need it before a module is loaded, so `Tung.Core.Host`
  defineth it beforehand under the same identity. the declaration is checked
  as if nothing were foretold, and is rejected unless it giveth the same
  definitions. a natural
  literal pattern `k` is `k` applications of `next` to `zero`, and literals stay
  the representation: kernel and runner read a literal as its constructor and
  build literals from `next`. `ℤ` hath `nonnegative: [ℕ; ℤ]` and
  `next_negative: [ℕ; ℤ]`, `n next_negative` being `-(n + 1)`, so `+3`
  is `3 nonnegative` and `-4` is `3 next_negative`. integer, string,
  unicode, and float literal patterns compile to the primitive
  `literal_case: [@A: *; @B: * @u; a, k: A; yes, no: B; B]`, which chooseth
  once `a` and `k` are literals.

### scrutinees

- `match a, b { rows }` matcheth scrutinees in order. one that evaluateth to a
  neutral local is matched in place. one that evaluateth to a stuck
  computation, as `a ⊑ a`, becometh a new input: each occurrence of its normal
  form in the expected type, up to universe levels, is replaced by it, so each
  row's goal nameth the row's constructor, as agda's `with` doth. instance
  goals with known class arguments are solved first, so a dictionary inside
  the scrutinee is compared. the match is then applied to the scrutinee.
  the scrutinee's normal form is built only when the expected type's normal
  form hath a subterm with the scrutinee's head, for otherwise it cannot
  occur: the same constant, or the same former, such as a coercion, a formal
  coercion, a composition, a projection, or a path application. forced,
  `a <_split c b ab` unfoldeth into a match on `ab` whose cases are the
  whole proof of `<_split`, and `same extend` is a formal coercion whose normal form unfoldeth every
  rational field that its line composeth.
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
  the joint eliminator, with constant motives `[goal; goal]` and identity
  methods for peers. peer hypotheses cannot justify a direct recursive call;
  course-of-values recursion supplieth joint record motives instead.
- an unindexed family reverteth the inputs whose types mention the matched
  value, so in `{yea, known ^ …}` against `[b: 𝟚; (a p) = b; …]` the yea
  branch seeth `known: (a p) = yea`.

### indexed matching

- an indexed family is matched when each index of the scrutinee's type is a
  distinct local. the motive abstracteth indices with the value, and each input
  whose type mentioneth them is reverted and rebound by name in each branch at
  that branch's indices. an eta-expanded local `λ a. f a` is the local `f`, so
  `{n ^ n f} = {n ^ n g}` from `extend` is matched as `f = g`.
- an index may be a constructor over distinct locals, as `n s` in
  `A vec (n s)` or `b ‥ ∅` in `(a ‥ ∅) = (b ‥ ∅)`. the split then
  unifieth it with each constructor's index by large elimination, without the
  identity type: the motive matcheth fresh indices against the written ones
  and replaceth each written variable by the matching part. a constructor with
  a clashing constructor at some position is impossible: its method is
  trivial, its rows may be omitted, and a row naming it is redundant. `{}` is
  accepted when every constructor is impossible, so `[yea = nay; 𝟘] ^ {}`
  holdeth.
- splitting an earlier index reverteth every later bound input whose domain
  dependeth on it, transitively in telescope order, and rebindeth them at the
  refined domains. named index inputs use their refined values' types. the
  trivial type is `[reverted goal; reverted goal]`, in the goal's universe.
- a constructor's result index may constrain its own fields: matching `‥`
  at `n next` against index `2` forceth `n` to `1`, so the tail hath type
  `A vec 1`. the planner intersecteth shape requirements on each field without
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
  computeth when first inspected. an eliminator given all its inputs runneth
  as a choice of one method's body, so the others are not even built; a value
  that is no constructor, as one that univalence gave, still goeth to the
  kernel.
- the passed value must be a proper descendant; the matched value or a rebuilt
  copy is rejected. the bare recursive name cannot be a value.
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
still need the shape to match. so a fixed `A vec 2` function cannot recurse on
its `A vec 1` tail, and one on `A vec (n next)` may recurse on a tail of index
`k` only after a split establisheth `k = m next`.
[`index_recursion.tung`](test/fixture/index_recursion.tung) showeth fixed
indices, dependent results, and leaf inputs.

course-of-values recursion: a call on a deeper descendant, as
`(n next) next ^ ((n next) fibonacci) + (n fibonacci)`, useth the internal
checked primitive η-families `#pair` and `#unit`, like lean's `brecOn`. joint
large elimination buildeth a `below` type for every target, specialised
containers included, holding each recursive field's `#pair below now` tuple;
the structural family's `now` is the result motive and every other target's
`#unit`. each target's motive bindeth its own index telescope, and each
child's tuple useth the child's actual indices then its value. joint induction
buildeth the tuples through ordinary inductive elimination and `Field`
projections; no separate kernel record rule is needed.

- a function field's tuple is pointwise: it keepeth the field's dependent
  input telescope and plicities, ending in the applied child's tuple. a known
  application prefix must match in full before the rest is applied. aliases
  keep evidence by normalised value; an unrelated or shadowing function gaineth
  none. this worketh through nested containers and mutual peers.
  [`function_recursion.tung`](test/fixture/function_recursion.tung) showeth
  dependent function fields and partial calls.
- a nested split of a descendant generaliseth over its tuple, so deeper
  tuples name their fields' tuples. ordinary container matches keep their
  eliminators, and each tuple's target label selecteth the specialised
  constructor metadata, so a `rose list` head is a recursive rose although the
  list eliminator hath no hypothesis for it. a helper quantified over an
  ordinary container gaineth no evidence for its input.
- a call projecteth field `1` (`now`) from the tuple of the value it passeth,
  compared after normalisation; the tuple's target must be the structural
  family, so a peer's `#unit` cannot justify a call. the child's index shape
  must match as for direct induction. outside that shape a root tuple's `now`
  is the inhabited `[goal; goal]`, which never justifieth a call, while its
  `below` still keepeth descendants that may re-enter the shape.
  [`index_memo.tung`](test/fixture/index_memo.tung) showeth indexed descendants
  and re-entry.

### mutual lets

top-level lets that call each other are elaborated in one run and enter the
kernel as separate closed definitions, each rechecked; no fixpoint and no
name of a peer remaineth in them.

- each member taketh one structural input. every choice of inputs, one for
  each member, is tried in the order that a single let trieth its own, and
  the first whose branches and calls check is selected.
- the structural types must be targets of one joint eliminator at the same
  parameters: a family, its mutual peers, or the containers it nesteth in.
- the inputs that stay fixed, the implicit ones and those that the structural
  types' parameters name, must be one telescope: their number, order, and
  types agree across the members.
- each index of a structural input is a variable bound by an earlier input.
  constructor-shaped indices are rejected, as are types with path
  constructors, along whose paths no record of descendants is built.
- a target's motive paireth `Below` with the results of every member that
  recurreth there, in source order; a target without a member hath `#unit`.
- a member's body is compiled once, to a step that taketh its inputs and the
  `Below` record of its structural input. a call of any member readeth that
  member's place in a descendant's record. the matched input's own record is
  known but not proper, so a call on it is refused.
- each definition is the joint eliminator, whose methods run every step,
  projected at its member's place. equations therefore compute on
  constructors, and proofs by mutual lets are checked likewise.
- an error in a group beginneth `in mutual lets 'a', 'b': `. cycles through
  `fast`, a type, a class, a bizen, or a let's annotation stay declaration
  cycles. no local block holdeth mutual lets.

## bundles

[bundles](language.md#bundles) owneth the syntax; the [walkthrough](../byspel/walkthrough.tung)
useth plain, parameterised, and dependent fields.

a bundle and a [class](#classes) are one kind of type to the compiler: one
hidden constructor that taketh the parents and then the members, and an
accessor for each. `familyShape` in `Tung.Source.Dictionary` giveth either's
parents, members, and accessors, and `value.name` and `comatch` read no more
than that. they differ where a class is searched for: its parents are implicit
and may be merged, its accessors are names of the module, and its values may
be registered as bizens.

- a bundle is an unindexed inductive declaration of one constructor, whose
  name `bundle.comatch.field₀.field₁…` no source can write, since `.` cannot
  occur in a name. the name carrieth the field names, so an importer, the
  runner's printer, and the audit need no other record of them, and
  `declaredNames` keepeth it from every scope.
- after the bundle is checked, each field becometh a hidden global
  `bundle.field`, the same checked core projection as a class member, with
  implicit header parameters. earlier fields in its type become projections of
  the same value. only `value.field` reacheth it.
- a parent is the constructor's leading field, named as its bundle after a
  colon, as in `smith.comatch.:wight.craft`. the mark telleth an importer which
  fields hold parents, and keepeth the input from capture by a field type's
  binder. `membersOf` followeth the parents to every member reached through
  one. while the constructor is elaborated, a name of such a field
  is bound to the accessors that lead to it from the parent's input, and to its former meaning
  before that input; `Tung.Source.Module` bindeth it too, so that it ordereth
  no declaration.
- `value.field` on an inherited field, and a row for one, lower to nested
  projections and to a comatch of the parent, so neither the kernel nor the
  runner knoweth of parents.
- a bundle in a declaration group is an error, since its fields could then
  recur and it would lose η.
- `comatch` forceth the target type to its bundle or class, applieth the hidden
  constructor to that type's parameters, and checketh the rows against its
  inputs in declared order, so a member's type is instantiated by the earlier
  values as in any application. a bizen's rows are read by the same function.
- a row's inputs are patterns whose head is the field. each becometh a lambda or
  a one-row case function, and where a row hath both `@` and other inputs, the
  field's type, at neutral earlier fields, giveth their order.
- a `_` row's value is checked against the target, or inferreth it where the
  target is unknown, and is bound by a `let` unless it is a bare name. each
  missing member is its projection, whose type must equal the constructor's
  next input at the values before it; a parent with some rows is built from
  them and the value's projected parent. in a bizen, search for a parent cometh
  before the value's. a row that keepeth everything is the value itself, not a
  rebuilt copy, unless that search findeth a parent unlike the value's. the
  kernel checketh the result as any other comatch.
- a comatch without a type, and an argument that yieldeth one through a
  lambda, a case function, a `match`, a block, or an application, waiteth while
  its input's type nameth a hole: later arguments and then the goal are met
  first, and the bare comatch cometh last. so in
  `l functor~¨ {a ^ comatch { value ^ a }}` the goal nameth the bundle. if
  the type is still a hole then, stuck equations as `?B ?F = w list` are split by
  first-order approximation, as at the end of a declaration; this is reached
  only where the comatch would otherwise fail.
- `value.field` inferreth the value, readeth the type from its type's head, and
  applieth the accessors that lead from it to the member, solving parameters by
  unification. a class whose parents share an ancestor reacheth a member by
  several ways, which must be convertible. other values have no members.
- types, goals, and audits display named projections recovered from the
  receiver's checked type, changing neither conversion nor checking.
- the kernel hath no separate record form: bundles, classes, and
  course-of-values tuples all lower to unindexed one-constructor inductive
  families projected by `Field`.

## modules

`ModuleId` and `SymbolId` keep nominal identity through aliases and
re-exports, so two imports of one identity do not conflict. interning
permitteth pointer comparison, with structural equality as fallback;
correctness never dependeth on sharing.
the headers of `Tung.Source.Module` and `Tung.Source.Cache` own scheduling,
interfaces, and caching; the [language reference](language.md#files-and-modules)
owneth visibility and lookup.

## classes and bizens

[classes, bizens, and laws](language.md#classes-bizens-and-laws) owneth the
syntax; [`classes.tung`](test/fixture/classes.tung) showeth these rules.

### classes

- a class parameter is `name:type`, or a named implicit `@name:type`, which
  the family taketh as an implicit parameter, so a requirement there is found
  where the class is applied. a named implicit that applieth no class, as
  `@object: *` in `compose: [@object: *; →: [object; object; *]; *]`, is
  inferred there instead, so a later explicit parameter's type must name it. an unnamed slot that is
  neither a requirement nor a parent is rejected, an output parameter is explicit, and a class needeth a member or a
  parent.
- a class is a one-constructor family `name` over its parameters. its
  constructor `name.class.member₀.member₁…`, hidden and printed as a
  [bundle's](#bundles), holdeth one implicit field per parent dictionary,
  then one explicit field per member in order. as a bundle, it hath an
  eliminator for the kernel, which `recur` refuseth to name.
- each member becometh a global accessor
  `member:[@parameters; @_:(parameters name); type]`, a core
  projection `Field index dictionary` built from and checked against the
  constructor. it reduceth only on a constructor application and is otherwise
  a neutral `NField`, compared structurally. members are ordinary globals and
  cannot repeat another name. an accessor's header requirements and
  inferred implicits are `@:`, since search or inference findeth them
  wherever the class is applied; its other parameters and its dictionary may
  be written.
- each parent becometh an inherited instance `name.parent_i` projecting the
  parent dictionary, which only `value.parent` reacheth.
- member types use the ordinary elaborator; a law is a member whose type
  requireth an equality proof, as `[a:A; (a keep) = a]`, with no separate
  syntax tree. earlier members in its type refer to earlier fields, which
  its accessor's type projecteth through their own accessors, as lean's
  structure projections do: `→·`'s accessor taketh `a → b`, whose head
  unifieth with a written `→` by its inputs, where a raw field of the
  dictionary would be stuck on the dictionary's hole. patterns use an
  ordinary `match`. laws trigger no rewriting; their accessors supply proofs
  through a requirement.
- a constructor application checketh each law against its field type with the
  actual preceding fields, parent dictionaries included, substituted. `sorry`
  is accepted as for any term and reported for the bizen.
- `show class` publisheth the family, constructor, eliminator, accessors, and
  parent instances, and carrieth the instance registry to importers.

### requirements and bizens

- `@:type` is an anonymous implicit slot of any product that no call writeth;
  `@_:type` and `@name:type` are implicit slots that a call may write. when a
  slot's type applieth a class, an omitted argument is found by search. its
  names must already be in scope, and in a header it lowereth to a lambda
  before bare slots.
- the core keepeth an implicit binder's `@:` mark as lean keepeth binder
  information: equality and order of terms ignore it, and the interface
  storeth it.
- a bizen's type is implicit slots ending in a class application, or the
  application alone; explicit slots are rejected.
- `bizen:type { a member ^ value, … }` lowereth members to local bindings and
  a dictionary constructor application, by `comatch` in
  `Tung.Source.Expression`. written as `comatch`, the rows bind no member, and
  a parent that they give is not searched for. a row's inputs become a function as a
  [bundle's](#bundles) do, ordered by the member's type. each member and law is supplied once;
  missing, repeated, and unknown members are rejected.
- class order fixeth checking and scope. each member is checked against its
  field's type, and an ascription in its value must agree. later fields
  see earlier values, type fields included.
- a member's own right-hand side nameth its global accessor; earlier members
  are lexical bindings, with no global-then-sibling retry. a call for another
  carrier may qualify the accessor. recursive methods use recursive helpers.
- parent dictionaries are implicit fields. search findeth requirements or
  registered instances by class identity before supplied ancestor members build
  a missing parent inline under the same rules; an existing parent keepeth
  precedence even when another class hath same-spelled members, and a row that
  no parent or member then taketh is rejected. a row named as
  the parent's class is the dictionary itself, checked at the parent's type.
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
  and before the kernel check. a written `@d` bypasseth search: written `@`
  arguments fill the implicit slots not marked `@:` in declaration order,
  whatever their types, and a bare `@` leaveth its slot to inference or search. an
  argument with no slot left is rejected.
- an annotation is closed, as lean's declaration header is, so its goals are
  settled before the body: goals with known input heads are solved, and
  stuck equations are split by first-order approximation, against a rigid
  application and then between two applied holes. a body thus matcheth
  against computing members, as in `((l sift p) sift p) = (l sift p)`. last,
  the goals the annotation made try local requirements and then fallback
  bizens, so a bizen of `(initial @ℤ) monic` nameth the category on
  functions while its members apply the morphisms as functions. a class with a
  fallback is settled before the others, so in `(f →· g) continuous` the
  category of `→·` telleth the type whose topology is sought, before the only
  local topology is taken as a guess; goals that
  waited before the annotation wait on for the enclosing declaration.
- a product solveth its known goals after each slot's type, before later
  slots add equations. waiting together, a type's dictionary holes would
  make each solution retry every equation, and an approximation could join
  holes of different slots wrongly.
- a goal waiteth while any input parameter's head is unknown, as rocq's `!`
  mode; `* out` parameters are outputs search findeth, as lean's `outParam`.
  a waiting goal may still be solved by local requirements and their parents.
  when nothing else progresseth, a stuck equation is split (see the
  [inference boundary](#inference-boundary)), its parts at once again, so
  `?F ?a b = ∧ A b` reacheth `?F = ∧`. last come the class's fallback bizens,
  as lean's default instances; a goal still unknown asketh for an annotation.
- search trieth local dictionaries, innermost first, then registered bizens,
  then inherited instances; a later tier runneth only when no earlier candidate
  matcheth, so a direct bizen outranketh a parent path. inherited paths are
  not ranked by length, and the first successful one is chosen without
  comparing parent dictionaries. a path whose child requirement is met at once
  is tried first; only when none is, and only for the outermost goal, may a
  path's child requirement wait. waiting, a child with two parents of one
  class would keep its first parent whether that one fitteth or not.
- registered bizens go latest first, as in lean, and no bizen setteth a
  priority; the first match with its requirements solved winneth, so overlap is
  never ambiguous. equivalent instance patterns are rejected at registration,
  and again when imports are merged, since two modules that do not see each
  other may each register one; bring order never chooseth between them.
  failure reporteth the goal, local requirements, and a rejected candidate's
  reason when known.
- a declaration remembereth the dictionary that it found for each goal without
  holes, since its applications ask for the same few again and again. the goal
  is known again by its folded term and by the class requirements of its
  context, each with its place, whatever plain binders were added; universe
  levels are left out of both. a remembered dictionary is given fresh levels,
  inferred, and unified with the goal, so it is trusted for nothing, and one
  that doth not fit is sought anew. it holdeth no hole, so a failed trial
  forgetteth none. a fallback search and a search among local requirements
  alone neither read nor add any.
- a found dictionary, for a goal or a candidate's requirement, is evaluated
  folded, so its hole is solved with the bizen's application, such as
  `#instance S F d`, not with the bizen's record. glued evaluation likewise
  yieldeth a solved hole's solution folded, so a later term that nameth the
  hole keepeth it as written, and zonking writeth each solution into the
  final term folded. a folded quotation meeting a solved hole quoteth its
  solution folded, and applying a solution such as `λ a. #instance_n` to its
  input evaluateth the body glued, so neither forceth the dictionary.
  forced, the record would carry every law's proof, and the kernel would
  recheck them all with the solution.
- a candidate's requirements are solved recursively to depth 16, and a goal
  repeating an ancestor faileth. goals are compared folded: the normal form of
  `(ℝ quotient ≈) hath_+` unfoldeth `≈` into rational arithmetic on a
  variable, which is huge. a repetition that only normal forms show is
  stopped by the depth. a requirement with unknown inputs is first
  fixed by the one unifying local requirement of its class, as a parent
  projection from `R module M` to `M group_+` findeth its ring. a parent path
  tried at once taketh the first unifying local requirement instead. when
  the whole search faileth, a goal whose own inputs are known is searched once
  more, now following the parents of the local requirements for such a
  requirement, before any may wait: `R ring` is found under `R normed M`
  through its parent `R module M`, whose `M` the goal nameth not. so a header
  need not name a class that another of its requirements inheriteth, and one
  that it nameth is still preferred. bizens are
  unique per type, so through bizens each path reacheth the same parent, but
  two local requirements may carry different parents; a definition whose
  dictionaries must share one taketh one class that hath both as parents, or
  the shared one as a named requirement. otherwise it
  waiteth only under the outermost goal's candidate; nested, the candidate
  faileth, since waiting would commit search to an unchecked path. it waiteth
  not where the goal nameth no hole and this is the candidate's one requirement, as
  a parent's dictionary is, since nothing later could fix its inputs.
- instance patterns and cycle keys compare global identities without universe
  instantiations; sort arguments stay significant and the kernel still
  checketh universes.
- candidates are filtered first: a bizen whose class arguments start with
  another family cannot match, and an inherited instance is tried only when
  its child class hath a local requirement or bizen with those heads.
- the compiler defineth no bizens; every bizen, each fallback included, is
  library or program code.

## ordinary lists

one universe-polymorphic list serveth at value and type levels. lists may index families
and compare by ordinary conversion; no native type-level list, element-kind
rule, or implicit import is needed. concatenation recurseth on its former
input, so `l · ∅` stayeth neutral while `l` is unknown and the right
identity needeth induction; conversion addeth no rewrite for it and inferreth
no splits.

## effects and host bindings

the [walkthrough](../byspel/walkthrough.tung) showeth an effect loop and a task,
[`host_numbers.tung`](test/fixture/host_numbers.tung) bindeth pure operations,
and [`host_effects.tung`](../byspel/host_effects.tung) useth files.

normalisation and execution share one catalogue, `hostBindings` in
`Tung.Primitive`, and one failure convention: a fallible operation returneth
`option` or `string ∨ A`. the library declareth every key, with its signature, in
`_foreign.tung` and the `effect/` modules.

`let name:type ^ 'key' foreign`, at top level, bindeth one trusted host
constant. the kernel checketh the required annotation, then
`Tung.Core.Host` matcheth its normalised type against the catalogued
signature: implicit type inputs, explicit inputs the result doth not depend
on, and the result; universe levels are not compared. the program chooseth
every name.

- each key is bound at most once. unknown keys, different types, local
  bindings, and missing annotations are rejected.
- primitive types match by name. a host data type, such as `ℕ`, `𝟙`, `𝟚`,
  `option`, `∧`, `∨`, `list`, `table`, `process_outcome`, `request`, or
  `response`, matcheth only the `type` or `bundle` of that name in its library file, as
  `type/option.tung`; a lookalike elsewhere differeth.
- the catalogue fixeth each data family's parameters, constructor identities,
  a bundle's field names in order, and field types, including families used by fields. a canonical path alone
  justifieth nothing; empty, renamed, indexed, or retyped replacements are
  rejected.
- `effect` and `task` are opaque primitive families of kind `[*; *]` at each
  universe, without constructors or eliminators; `type/task.tung` re-exporteth
  the native task, and an ordinary `type task` cannot stand for it.
- primitive value types live in the base universe without universe
  parameters. a literal inhabiteth its kind's type: `'x'` string,
  `42` the library's `ℕ`, `+42` and `-7` ℤ, `1.5` float, `` `a `` unicode. integers always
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
  universe-polymorphic families, as `(ℕ ∧ ℕ) option`. the model must be
  transparent with the binding's universe parameters and normalised type, and
  only pure operations may have one.
- a model that differed from the native operation on one literal would prove
  `𝟘`: a law proved on variables by the model and carried to that literal
  contradicteth the computation. so no model is trusted, whatever file it
  standeth in: `Tung.Core.Model` holdeth defining equations for each key that
  may have one, as `m + 0 = m` and `m + (n next) = (m + n) next`, and the
  kernel checketh by conversion, on variables, that the model satisfieth
  them. they cover every literal, and conversion is closed under
  substitution, so by induction the model agreeth with the native operation
  wherever that computeth. an equation whose model is stuck on a term, as on
  a comparison of variables, is checked at each value of that term, put for
  it in the model's normal form. a string's model is checked as a function of
  its lists of scalars. a refactored model must keep the equations by
  computation, not only by proof. a key without equations may have no model,
  and one whose equations name another key needeth that one bound first. a
  `sorry` that an equation meeteth faileth it. the
  equations and the native functions are trusted to agree, which the
  library tests exercise on generated literals.
- effect constants never reduce in checking: `a effect_unit effect_bind f` doth not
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
  of `𝟘`, `sorry` excepted; no constant extracteth `A` from `A effect`, and
  positivity rejecteth a family hidden in an effect argument.
- evaluation eraseth types and universe levels; [effects](language.md#effects) and
  [running](language.md#running) state the runner's rules.

## proof construction

`equal.tung` defineth identity as an ordinary indexed family; `rewrite`,
`=¨`, and `=·` prove substitution and composition without kernel
rules. `inspect` passeth a matched value and its branch equation to a case
function; a constant result family may need a written motive. function
extensionality `extend` is a theorem through paths: `=_to_≡` matcheth
`=1` to the path that standeth still, a path of functions is a path at
each input, and `≡_to_=` coerceth `=1` along `{i ^ a = (i p)}`. that
coercion carrieth `=1` formally, so a proof built with `extend` is no
`=1` by computation, but an eliminator computeth on it by coercion in
its motive, and matching on it still unifieth its sides. so `=` stayeth an
ordinary indexed family whose eliminator computeth on `=1`, rather than
a swan identity type, and `=_to_≡_to_=` proveth that an equality made a
path and back is itself. [`homotopy/path.tung`](../library/homotopy/path.tung) proveth
path induction, `induction`, by coercion along a path and its `meet`
square; the meet and join squares by compositions whose sides are fillers;
and reversing twice and `≡·`'s units and associativity by squares and
induction.

well-founded recursion is library code in
[`type/accessible.tung`](../library/type/accessible.tung):
`wellfounded_recur` recurseth structurally on accessibility evidence, and
`wellfounded_recur_by` taketh the input, a result motive `[A; *]`, and a measure
`[A; M]`, its callback requiring a proof that the new measure is smaller.
identity elimination keepeth computed measures usable after a match without
axiom K. dependent inputs may be packed in a one-constructor type, or stay
curried in the motive when the measure ignoreth them.
[`wellfounded.tung`](test/fixture/wellfounded.tung) showeth it; no
measured-recursion rule is added.

the [library guide](../library/reference.md#law-proofs) owneth library
proof coverage, [proof checking](language.md#proof-checking) its output, and
the [logical boundary](#logical-boundary) its trust.
