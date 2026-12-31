# tung language reference

audience: agents. purpose: what a program author writeth and observeth:
syntax, names, libraries, the runner, and command-line output.
[`dependent.md`](dependent.md) owneth checking algorithms and the logical
boundary; [`development.md`](development.md) owneth implementation and
commands. [`byspel/walkthrough.tung`](../byspel/walkthrough.tung) is the
checked introduction to every feature.

## keywords

[`book/keyword.md`](../book/keyword.md) listeth every keyword, each primitive
name, and the common library names. `fallback` and `out` are keywords only in
`bizen fallback:` and `B: * out`; elsewhere they are ordinary names.

## files and modules

a `.tung` file containeth declarations, private unless shown:

- `show let …`, `show type …`, `show bundle …`, and `show class …` export
  declarations; `show type` also exporteth its constructors and eliminator, and
  `show bundle` its fields.
- `show name` re-exporteth a visible name; `show ns~name` exporteth it as
  `name`. a plain `bring` re-exporteth nothing.

lets, types, bundles, constructors, classes, and members share one namespace, and a
module declareth each top-level name once. declared names are unqualified.
the library nameth the one constructor of a module's type `make`, read
through the module as `dual~make`, and the function that taketh a
one-field `make` apart `unmake`, as `dual~unmake`, and useth `hath_zero`
beside member `zero`, to avoid collisions.

### libraries and imports

`bring path.tung alias` importeth a module. without the optional alias, the
namespace is the last path segment before its first dot.

```tung
bring collection/list.tung
bring collection/table.tung hashmap

let l ^ list~∅
let entries: string table ℕ ^ ⟂ hashmap~put 'tung' 1
```

- an imported name may stay bare while unambiguous; otherwise qualify it.
- two direct imports cannot claim one namespace. imports must be acyclic.
- local names shadow imported bare names, including constructors in patterns;
  qualification still reacheth the import.
- re-exports keep their defining identities. shared dependencies must agree on
  them; one dependency reached along several paths is fine.
- missing, conflicting, and cyclic imports are reported at the owning `bring`.

lookup searcheth relative to the importing file, then declared library roots,
then `TUNG_PATH`. one import path resolving to different files is ambiguous.
`often.tung` is an optional import; there is no automatic prelude.

### manifests

`tung.yaml` declareth local libraries or pinned git repositories:

```yaml
dependencies:
  library:
    path: library
  example:
    repo: https://example.org/example.git
    hash: "0123456789012345678901234567890123456789"
    subdir: library
```

- `path` is a live directory, absolute or relative to its manifest.
- `repo` is a git URL or local repository path and requireth `hash`, a full,
  quoted, 40- or 64-digit hexadecimal commit. a dependency hath either `path`
  or `repo` with `hash`.
- optional `subdir` selecteth a directory within the pinned checkout; it may
  not contain `..` or escape the checkout through symlinks.
- `bring` paths are relative to the selected library root.
- an optional `proof` field holdeth the [axiom policy](#proof-checking).

tung findeth the nearest manifest above the source file; each dependency may
have its own. git checkouts live in `.tung/libraries/` beside the root
manifest and work offline after their first fetch.
`tung --library-paths [project-path]` listeth the resolved roots.

resolution checketh the whole graph, including unused libraries. matching pins
or local paths share one root. these conflict, and the root cannot override
them:

- one dependency name with different sources or commits;
- one repository locator and subdirectory with different names or commits;
- one canonical local path with different names.

different subdirectories may name different libraries. local paths are
canonicalised, relative git paths lexically normalised, and remote locators
compared as written. `TUNG_PATH` is outside conflict checking, but duplicate
import paths stay ambiguous.

the standard library is an ordinary library in [`library/`](../library/). an external
project may pin `https://github.com/inksno/tung.git` at a published hash with
`subdir: library`.

## names, comments, and literals

most non-space, non-reserved characters may occur in names. a name may begin
with digits but not be digits alone: `0≤` is one name, and `0 ≤` is the number
and then the name `≤`. punctuation:

| spelling | meaning                             |
| -------- | ----------------------------------- |
| `~`      | imported namespace, as `list~∅`     |
| `.`      | field projection, as `wight.name`   |
| `^`      | names or patterns, then their body  |
| `*`      | universe, only when standalone      |
| `_`      | discarded input, or a lambda's hole |

outside import paths, a name hath at most one `~`, with nonempty, slash-free
parts. `‥`, `·`, `→`, and `=` are ordinary names; there is no general infix
escape. names are snake_case, including host keys and paths; `-` remaineth
legal. generic polymorphic parameters use capital latin letters, as `A`.
[`naming.md`](../naming.md) owneth word choice.

`#` starteth a line comment; `/* … */` is a non-nested block comment.
consecutive `##` lines document the next declaration.

| literal                  | type      | example           |
| ------------------------ | --------- | ----------------- |
| unsigned integer         | `ℕ`       | `42`              |
| signed integer           | `ℤ`       | `+42`, `-7`, `+0` |
| decimal                  | `float`   | `0.5`, `-2.0`     |
| backtick character       | `unicode` | `` `a ``          |
| single-quoted characters | `string`  | `'hello'`         |

`ℕ` and `ℤ` have arbitrary precision. an unsigned literal needeth no `bring`,
but the name `ℕ` doth, as `number/natural.tung` declareth it. `+ 1` applieth the name `+` to natural
`1`. natural subtraction stoppeth at zero. characters and strings accept
`\n`, `\r`, `\t`, `\'`, `\\`, and decimal escapes such as `\23383;`. a
character is one unicode scalar.

## application

functions are curried. in an unmarked sequence the second term is the
function and the others are its arguments in order:

```tung
a f           # f a
a f b c       # f a b c
a f $ g b     # g (f a) b
```

`$` groupeth its left side and putteth the next function first. a function
that is itself an application is put in parentheses, as `a $ (m map)`. for values and types alike:

- `<{f, a, b, c}` meaneth `(a f b) f c`, and `>{f, a, b, c}` meaneth
  `a f (b f c)`. each needeth a function and at least two operands, and the
  marker toucheth `{`.
- `_` as an explicit input maketh its innermost application a function of
  each `_`, left to right: `_ ‥ k` is `{a ^ a ‥ k}`, and `_ + _` is
  `{a, b ^ a + b}`. a nested application is a function of its own holes, so
  `+1 ‥ (+2 ‥ _)` giveth the outer `‥` a function. a lone `_` is no term; in
  patterns and binders `_` still discardeth an input.
- `_` is never inferred: an implicit input is
  [skipped](#implicit-arguments-and-polymorphism) by a bare `@`.

evaluation is call-by-need: inputs, lets, globals, and constructor fields are
shared and computed when inspected. `match` computeth only its selected branch,
and unused `sorry` doth not fail. pure native operations compute their inputs
fully; [effects](#effects) compute host inputs and results fully.

## declarations and types

types and values share one expression syntax. `*` is a universe with an
inferred level; universes are predicative and not cumulative, and there is no
separate universe of propositions. when no levels can be inferred, as for
`let U ^ * yield U {A: U ^ A}`, the error nameth by line and column each
written `*` and global whose universe would contain itself. hover and
`--name` show a type as source writeth it, so a shown signature written back
keepeth its polymorphism: a written level showeth by its name, and an
inferred level that may stay free by a fresh name, `u`, `v`, and `w` in
order of first occurrence, or `u₀`, `u₁`, … when there are more. a fresh
name nameth no value, so `[@A: *; A; A]` showeth `[@A: * @u; A; A]` and
`let u: * ^ *` showeth `u: * @(v + 1)`. a name spelt `*` and digits, as
`*1`, is a parse error. a declared
type liveth in the least universe its constructors' fields allow, so `𝟚`
and `ℕ` are in `* @0` alone, and `A list` is in the universe of `A`. the
[logical boundary](dependent.md#logical-boundary) nameth the type theory.
`[*; *]` is a function from types to types. transparent definitions unfold
when types are compared.

### written levels

a level is written only where inference cannot say what is meant, as an
implicit argument of `*`: `* @u` is the universe at level `u`. a level is a
level name, a natural number, `u + n`, or `u ⊔ v`, the greater of two;
a number there is at most 32.
operators group only by parentheses, as `* @((u ⊔ v) + 1)`. a universe so
written is applied in parentheses, as `(* @u) list`, since `* @u list` would
give `*` a second argument.

```tung
show type raise: [A: * @u; * @(u ⊔ v)] { make: [A; A raise] }
let bigger: * @1 ^ 𝟚 raise
let types ^ (* @u) list
```

a level name is fresh: it nameth no value in scope. it is bound by its
first occurrence in the declaration's type, a class's parameters and
members, or the body of a `let` without a type; the rest of the
declaration may name only those. a type group
shareth its names. a written level holdeth for every level, so a
declaration that would need `u = 0`, `u = v`, or `u ≤ 0` of written levels
alone is rejected. `raise`, from `level/raise.tung`, nameth `v` in no
field, so each use chooseth it: `𝟚 raise` is in `* @1` where `* @1` is
wanted. with `*` alone, `raise` would live in the universe of `A`, and
`types` would hold only types of `* @0`. hover showeth `raise` as
`[* @u; * @(u ⊔ v)]`. an inferred level that a constraint keepeth from
staying free showeth as its least value over the named levels:
`quotient`'s sort, bounded by the levels of `A` and of its relation, as
`[A: * @u; [A; A; * @v]; * @(u ⊔ v)]`, and a level that a written level
boundeth above as `* @0`. a universe with no least level showeth as `*`.

### let declarations

```tung
let count ^ 42
let answer: ℤ ^ +42
let identity: [@A: *; a: A; A] ^ a
let call: [@A, @B: *; f: [A; B]; a: A; B] ^ a f
let add_after: [a:; b: ℤ; ℤ] ^ a + b
```

`let name ^ body` inferreth a type; `let name: annotation ^ body` checketh
against one. the header is one name; inputs belong in the annotation:

- a bare type annotateth a value. a bracket listeth inputs, then a final bare
  result type, separating its slots with `;`; a bracket of one bare
  expression is that expression.
- names before one `:`, separated by `,`, share its type:
  `[a, b: A; c: B; C]` is `[a: A; b: A; c: B; C]`. each name keepeth its own
  marker, as in `@A, @B: *` or `@: object₀, @: object₁: *`, and in a let's annotation
  patterns may share a type alike, as `a lower~make, b lower~make: A lower`. the type
  is read again for each name, at its place. a `,` between whole slots, as
  in `[a: A, B]`, is rejected.
- `name: type` bindeth an input and `name:` inferreth its type from use.
  `pattern: type` destructureth it ([patterns](#patterns)); `_: type`
  discardeth it. `_` is never a type.
- bare input types bind no names; the body supplieth their function.
- named and implicit slots precede bare slots. a bracket always endeth in its
  result: `[a: A]` is rejected. a let's annotation may instead end in `;`, which
  leaveth the result to inference from the body, as in
  `let next_two: [a: ℕ;] ^ a + 2`. no inner bracket may do so, nor may a class
  member's type.
- the tidier writeth `a: A`: no space before `:`, one after, and likewise
  for `,` and `;`. it joineth adjacent slots that write one type and name
  inputs alike, all marked `@` or none, or are all patterns, so
  `[@A: *; @B: *; a: A; b: A; A]` becometh `[@A, @B: *; a, b: A; A]`; a slot
  whose type nameth one of the names stayeth apart.

a let's type must be determined: unknown types are never implicitly
quantified, so write polymorphic parameters. every name in an annotation is
already in scope or bound earlier in it.

`{binders ^ body}` is a function expression. a binder is `name`,
`name: type`, `@name`, or `@name: type`; typed binders let it stand without an
expected type, and `(body: type)` stateth its result. a let returning `*` is
an ordinary transparent type function; it may take value inputs or
requirements and be partially applied:

```tung
let identity ^ {@A: *, a: A ^ a}
let powerset: [A: *; *] ^ [A; 𝟚]
let integer_type: * ^ ℤ
```

`(term: type)` ascribeth any expression. `A ∧ B` is the product type and
`a ⸴ b` a product value. `A → B` is `[A; B]`: `→`, of the class
`semigroupoid` and re-exported by `often.tung`, giveth the morphisms of any
category, and those of `*` are functions. it hath no special associativity, so
write `A → (B → C)`. it may be passed unapplied, as in `(R →) functor`; alone it
needeth its category, as `(→ @(*)) profunctor`.

### implicit arguments and polymorphism

an implicit input is written one of four ways:

- `@name: type` bindeth an implicit input that the body may name;
- `@_: type` is one that the body doth not name;
- `@: type` is one that only [instance search](#classes-bizens-and-laws)
  filleth: no call writeth it;
- `@: name: type` is one that no call writeth but the body nameth. inference
  filleth it, or search when its type applieth a class. it bindeth a type
  that a later input's type fixeth, as the objects in
  `[@: object: *; @→: [object; object; *]; …]`, so a written `@` argument
  still reacheth `→`.

a requirement may name inputs that nothing bindeth yet. in a declaration's
header, a slot whose type applieth a class bindeth each bare-name argument
that no visible name and no slot of its bracket bindeth, just before itself,
with the type the class giveth it, and a written one:

```tung
let twice: [@: object category; @a: object; f: a → a; a → a] ^ f →· f
```

is `[@object: *; @: object category; @a: object; f: a → a; a → a]`, and
`add_two twice @*` nameth the category on functions. a name written after `@`
in a class application becometh an input that no call writeth: for a class
`compose: [@object: *; →: [object; object; *]; *]`, `[@: → compose @object; …]`
is `[@: object: *; @→: [object; object; *]; @: → compose; …]`, so the objects
precede the morphism and a written `@` reacheth the morphism.

a slot also bindeth what the header of its class requireth: with
`class module: [R, M: *; @: R ring; *]`, the input `@: R module M` bindeth
`@: R ring` before itself, as an input that no call writeth. a requirement that
another of the same or an earlier bracket giveth, itself or as an ancestor, is
not bound again, so `[@: R module M; @: R module N; …]` hath one ring for both
modules, and `[@: R field; @: R module M; …]` the field's. nor is one that
nameth anything but the header's own inputs, as `ℤ ring` for `@: ℤ module M`,
which a bizen must meet. one that a later requirement giveth is an error: that
requirement must come first.

both hold in let, type, constructor, bizen, axiom, and foreign headers and their
later brackets. a class's header and members bind no input so, nor doth a bracket inside a slot's type.

### shared inputs

`have` giveth the declarations after it an input that they would each repeat:

```tung
have @object: *
have object category

let twice: [@a: object; f: a → a; a → a] ^ f →· f
let thrice: [@a: object; f: a → a; a → a] ^ f →· (f →· f)
```

- `have R ring` shareth a requirement, as the slot `@: R ring`, and
  `have @A, @B: *` implicit names. an explicit input is not shared, since a
  call would then hide what it must give. `have` standeth only at the top
  level, is never shown, and holdeth to the end of its file.
- a declaration taketh a shared input when its header nameth it: a shared
  name when the header useth it unbound, and a requirement when the header so
  nameth each of its variables. a variable is a bare-name argument that no
  visible name is, as `R` and `M` in `R module M`. so `[a: M; M]` taketh
  neither `R module M` nor `R ring`.
- only the header counteth, and never the body: a let without an annotation
  taketh nothing, and a body that nameth `R` where the header doth not is
  rejected as an unknown name. a bundle's header is its signature, parents, and
  fields; a constructor taketh what its type's signature doth not bind.
- shared inputs stand before the header's own, in the order of their
  `have`s, and a call seeth them as written ones.
- a header that bindeth a name itself keepeth its own. a requirement is left out
  when the header, or a later `have`, writeth one that giveth it: under
  `have R ring`, the slot `@: R field` is the only ring of its declaration.
- a class taketh no shared input, since its header bindeth none that is not
  written.

type parameters are `@A: *`, a unary type constructor `@F: [*; *]`; they may
also range over values.

calls may supply implicit inputs: written `@` arguments fill implicit
parameters in declaration order, even after value arguments, skipping those
written `@:`, and a function without one rejecteth `@`. an `@` that toucheth
nothing leaveth its input to inference or search, so `f @ x` skippeth one and
giveth `x` as a written input, where `f @x` giveth `x` as the implicit one.
`@_` is only a binder that discardeth its input. omitted inputs are inferred, or searched when their
type applieth a class. a supplied input must have its declared type, even when
unused.

```tung
let f: [@A, @B: *; a: A; _: B; A] ^ a
'x' f ∅
'x' f @string ∅
'x' f @string @(string list) ∅
'x' f @ @(string list) ∅
```

type inputs carry no data at run time: the runner keepeth them only for
coercion and composition, which compute by types. implicit value inputs stay
runtime arguments. declared parameters are in scope in the body and may be forwarded
as `@A`.

quantifiers may occur at any rank; higher rank needeth annotations:

```tung
type pair: * { pair_of: [ℤ; string; pair] }
let both: [f: [@A: *; A; A]; pair] ^ (+1 f) pair_of ('x' f)
let make: [_: ℤ; [@A: *; A; A]] ^ {a ^ a}
```

`both` requireth one function for every `A`, instantiated at each call;
`make` returneth such a function. nested quantifiers scope over their bracket
and may shadow outer variables.

### local blocks and recursion

a local block holdeth declarations and endeth with `yield`:

```tung
let seven ^ (
  let six ^ +2 · +3
  yield six + +1
)
```

imports, exports, types, axioms, `have`, foreign bindings, and fast declarations
are top-level only.

a let whose body nameth itself is recursive and needeth an annotation,
possibly on its body. its name shadoweth imports in that body, where
qualification still reacheth them, but an outer local of that name keepeth
precedence. recursion descendeth structurally: a
call supplieth a checked descendant, fixed explicit inputs, and explicit
indices, and may leave trailing other inputs unapplied. the bare recursive
name cannot be passed on.

top-level lets that call each other are recursive together, in any order and
with no keyword. each is annotated and recurreth over one input, and those
inputs are of one type, of mutual types, or of a type and the containers it
nesteth in. every call among them passeth a descendant of the caller's matched
input, as in a single recursive let:

```tung
let size: [@A: *; A tree; ℕ] ^ {_ node f ^ (f sizes) next}

let sizes: [@A: *; A forest; ℕ] ^ {
  empty    ^ 0,
  t more f ^ (t size) add (f sizes)
}
```

- their implicit inputs agree in number, order, and type, as do explicit ones
  that are parameters of the structural type.
- each index of a structural input is itself an input, as `n` in
  `[n: ℕ; n row; ℕ]`; an index such as `n next` is rejected.
- a type with path constructors is rejected.
- lets of a local block cannot call later ones, so none are mutual there.
- a cycle through anything but plain lets, or through a let's annotation, is
  rejected as a declaration cycle, as is one that useth `fast`.

[pattern matching and recursion](dependent.md#pattern-matching-and-recursion)
stateth the indexed, mutual, nested-container, and function-field rules.

`fast name: annotation ^ body` declareth a fixed point. its header is a let
header, and `show fast` exporteth it. its body may name it anywhere, called,
partly applied, or passed on, with no structural check:

```tung
fast gather: [seen: string list; (string list) effect] ^ read bind {
  none      ^ seen unit,
  line some ^ (line ‥ seen) gather
}
```

a fast declaration is rejected when:

- it hath no annotation;
- its type, after normalisation and its inputs, endeth in anything but an effect,
  as `nat`, `[nat; nat]`, or a type wrapping an effect. only effects may run
  without bound;
- its body never nameth it; that is a let;
- it bindeth `foreign` or standeth in a local block.

there are no mutual fast declarations. checking never unfoldeth one, so
nothing is proved by its body; [effects](#effects) stateth how one runneth.

well-founded recursion is library code in `type/accessible.tung`:
`wellfounded_recur_by` taketh an input, a result motive, a measure, a
well-foundedness proof, and a step, and the step's recursive call
requireth a smaller-measure proof. `number/natural.tung` provideth
`<_wellfounded` and `collection/list_theorem.tung`
`‥_cardinality_<` for list tails;
[`wellfounded.tung`](test/fixture/wellfounded.tung) is an example.

## types

`type name: signature { constructors }` declareth a family whose signature
endeth in `*`. constructors are comma-separated, with no comma before `}`, as
in every brace, and state full result types:

```tung
type list: [A: *; *] {
  ∅: A list,
  ‥: [A; A list; A list]
}
```

- constructors are curried and return the family at full arity. header
  parameters scope over them.
- a constructor may add leading implicit parameters, which cannot redeclare
  owner parameters; when matched they are existential and cannot escape.
- constructors may select result indices, and matching refineth them in that
  branch:

```tung
type tag: [A: *; *] {
  integer: [ℤ; ℤ tag],
  textual: [string; string tag]
}
let unpack: [@A: *; A tag; A] ^ {
  n integer ^ n,
  s textual ^ s
}
```

mutually dependent types form one group: uniform parameters agree in type and
visibility, result universes agree, and indices may differ. signatures cannot
depend on group members. negative occurrences and cycles through non-type
declarations are rejected.

one list family holdeth values, types, or type constructors;
[ordinary lists](dependent.md#ordinary-lists) hath checked examples.

### patterns

`match a, b { rows }` examineth values; `{ rows }` is a curried pattern
function. each row hath one pattern per input:

```tung
let not: [𝟚; 𝟚] ^ {yea ^ nay, nay ^ yea}
let chosen ^ match yea, nay {
  yea, b; b, yea ^ b,
  nay, _ ^ nay
}
let classify: [string; ℤ] ^ {'yes' ^ +1, _ ^ +0}
```

- a row's `^` separateth patterns from the result; `;` joineth complete alternative
  rows that share one result.
- a variable bindeth once per row; `_` discardeth.
- constructors follow second-is-function order, as `a ‥ leftover`.
- natural, integer, and string literals match exactly; integer and string
  literal rows need a catch-all. `0` and `n next` cover the naturals. a
  natural number in a pattern is at most 1000, since the match goeth that
  deep; compare a greater one with `≍`.
- rows must be exhaustive and non-redundant; impossible constructors need no
  row. `{}` eliminateth an annotated uninhabited input.
- a case function that destructureth constructors needeth an expected type.

a named annotation slot may hold a constructor pattern without parentheses,
`[a ⸴ b: A ∧ B; A]`; literal patterns belong in `match`. matching
`=1: a = b` refineth the result, while `_: a = b` discardeth the proof.

`number/natural.tung` declareth `ℕ` as any other type, with the constructors
`zero` and `next`, and showeth `ℕ` and `next`; `zero` is written `0`. `n next`
matcheth a positive natural and bindeth its predecessor, and as a term addeth
one. another type may have a `next` too: where both are brought, the bare name
is ambiguous, and `natural~next` and `some_file~next` tell them apart.
`n nonnegative` and `n next_negative` cover nonnegative and negative
integers; `3 next_negative` is `-4`.

matching a computed scrutinee replaceth its occurrences in the expected result
with the branch constructor. an indexed constructor may determine fields: a
tail of `A vec 2` hath index `1`. index patterns must be linear constructor
shapes; stuck computed indices are rejected. the
[dependent rules](dependent.md#pattern-matching-and-recursion) state the
precise restrictions.

`inspect` from `equal.tung` also passeth the branch equation:
`e inspect {p, known ^ body, …}` giveth `known: e = p`, matching a fresh input
rather than refining `e`. when its result family cannot be inferred, write
`e inspect @A @{_ ^ B} {p, known ^ body, …}`.

### induction

`recur name` is the eliminator of a type, but not of a class or a bundle,
which is read by its members; `name` may be qualified,
and other names are rejected. a single-family eliminator taketh implicit
parameters, a motive, one method per constructor, indices, and the value:

```tung
let doubled: [l: ℕ list; ℕ list] ^
  {_: ℕ list ^ ℕ list} recur list ∅ {a, _, leftover ^ a ‥ (a ‥ leftover)} l
```

mutual induction taketh one motive per family, then methods in family and
constructor order; nested recursive containers add their own motives and
methods. [inductive declarations](dependent.md#inductive-declarations-and-proofs)
defineth the method signatures.

## bundles

`bundle` declareth a type by its fields. `value.field` projecteth one; chains
read leftward. `comatch` buildeth a value by one row per field, as `match`
taketh a value apart by one row per constructor.

```tung
bundle wight: * {
  name: string,
  eld : ℤ
}
let someone: wight ^ comatch { name ^ 'naoki', eld ^ +35 }
let older ^ comatch wight { name ^ someone.name, eld ^ (someone.eld + +1) }

bundle smith: * wight { craft: string }
let wayland: smith ^ comatch { name ^ 'wayland', eld ^ +40, craft ^ 'iron' }
let whole: wight ^ wayland.wight
```

a declaration:

- the signature endeth in `*`. its slots before that are named parameters or
  class requirements; an unnamed slot, an index, is an error.
- each field is `name: type`, and commas part them, as a `type`'s
  constructors. a field's type may name the parameters and earlier fields. a repeated
  name is an error, but separate bundles may share field names, and no field is a name of the module.
- a field's type cannot name the bundle itself, nor a type that nameth it: a
  recursive structure is a `type`.
- a bundle may name parents between its signature and its brace, as a class
  doth: `bundle name: [parameters; *] parent, parent { fields }`. each applieth
  a bundle, to the parameters or to the fields of the parents before it.
  - a parent is a field named as its bundle, without its module, so
    `value.parent` is the parent whole, and is written where one is wanted.
  - a parent's fields, and those of its own parents, are read as the bundle's:
    `value.field` is `value.parent.field`. a later parent and each field's type
    name them bare. the parent's own name keepeth its meaning there, its type.
  - parents that overlap are not merged: a name that cometh twice among the
    parameters, the parents, and all their fields is an error.
- a bundle hath no constructor to name and no pattern to match: it is read by
  its fields. it hath η, so `p` equaleth the comatch of its fields.

a value, `comatch R { field ^ value, a field ^ value, … }`:

- `R` is the whole bundle type, as `ℤ duo string`. it may be left out where
  the expected type, or later arguments of the application, name it.
- a field that is a function may take its inputs left of `^`, where they stand
  as they do when the field is applied: `f natural @a₀ @a₁ ^ e` is
  `natural ^ {@a₀, @a₁, f ^ e}`. an input is a pattern as in a case function, a
  compound one in parentheses, as `(a ⸴ b) forth ^ a`; an `@` input is a name.
  the field's type ordereth the `@` inputs among the others, as in an
  application.
- a parent is given whole, as `wight ^ someone`, or by a row for each of its
  fields, not both.
- every field is given once, in any order. the values are checked in declared
  order, each against its type at the earlier ones.
- a field's name before `^` is not a pattern, and is not in scope in any row:
  a value that needeth an earlier field bindeth it with `let` first.

a [class's](#classes-bizens-and-laws) value is built and read in the same way.
other types have no fields: a name that a `type` giveth a constructor's input
documenteth it and may serve later inputs, but is not projected. there is no
anonymous bundle, and a field hath no default.

a row `_ ^ value` keepeth, from a value of the whole type, every field that no
other row giveth, so a value is copied with some fields changed:

```tung
let older ^ comatch { eld ^ (someone.eld + +1), _ ^ someone }
let aged: smith ^ comatch { eld ^ +99, _ ^ wayland }
```

- it may stand in any place, once, and taketh no inputs. it is an error where
  the other rows give everything.
- without a written type or a known goal, its value nameth the bundle.
- a row may give a field of a parent; the parent's other fields are kept.
- a kept field must have the type that the other rows leave it. where its type
  nameth a changed field, as a proof about it, it needeth its own row.
- the value is computed once at most, however many fields are kept.

## classes, bizens, and laws

`class` declareth a type class and `bizen` an instance. headers end in `*`,
with named parameters and shared requirements, and a class may name its
parents after that `*`:

```tung
class hath_≍: [A: *; *] {
  ≍ : [A; A; 𝟚],
  ≍1: [a: A; (a ≍ a) = yea]
}

class hath_⊑: [A: *; *] A hath_≍ {
  ⊑: [A; A; 𝟚]
}

bizen: 𝟚 hath_≍ {
  ≍  ^ {yea, yea ^ yea, nay, nay ^ yea, _, _ ^ nay},
  ≍1 ^ {yea ^ =1, nay ^ =1}
}
```

- class parameters omit `@`; members may add their own implicit parameters.
  an implicit class parameter that applieth no class, as `@object: *` in
  `compose: [@object: *; →: [object; object; *]; *]`, is inferred where the class is
  applied, so a later explicit parameter's type must name it; accessors and
  constructors take it as `@: object: *`.
- a named requirement, as `@category₀: object₀ category`, is a parameter that
  search findeth wherever the class is applied, so every dictionary over the
  same arguments shareth it. `@: object category` is one that no call writeth,
  and a later parameter's type may use it, as `g: b → c` doth its `→`. the
  name `_` bindeth nothing, so
  `class bifunctor: [A, B, C: *; @_: A category; @_: B category;
@_: C category; F: [A; B; C]; *]` shareth its categories with every user of
  them, as a monoidal category's `→·` and its bifunctor's `bimap` must.
- a class is `class name: [parameters; *] parent, parent { members }`,
  or `class name: [parameters; *] { members }` without parents. the signature
  is one term, so all between it and `{` is parents. each part useth only what cometh before it: a
  parent may use every parameter and the parents before it, but bindeth no
  name, and a parameter's type may use no parent, which needeth a requirement
  instead. a parent that holdeth a `{` is put in parentheses. each dictionary
  carrieth its own dictionary of every parent, so laws of two dictionaries
  over one parent class cannot be joined.
- parents of one class that overlap are merged: when two of them reach one
  ancestor class at the same arguments, they share its dictionary, so with
  `class grid: [A: *; *] A low, A high {}`, where `low` and `high` each have the
  parent `order`, one `≤` serveth the laws of both. an ancestor at other
  arguments, as `R hath_+` and `M hath_+` in `R module M`, stayeth apart, and
  so doth a requirement in the header. a bizen of `grid` needeth its `low` and
  `high` dictionaries to hold the same `order`, and is rejected otherwise.
- an output parameter is written without `@`.
- `@: A hath_≍` requireth a dictionary that search findeth, and `@_: A hath_≍`
  or `@d: A hath_≍` one that a call may also pass as an `@` argument.
  in a class header, requirements may interleave with implicit parameters
  but name only preceding ones, and a requirement bindeth what it nameth
  first as an implicit class parameter, so
  `class monic: [@: object category; @b, @c: object; g: b → c; *]` is
  applied as `g monic`. elsewhere a requirement bindeth what it nameth
  first as an implicit input, as
  [above](#implicit-arguments-and-polymorphism).
- a dictionary is a value: `comatch` buildeth it and `value.member` readeth it,
  as they do a [bundle's](#bundles), so with `G: A group_·`, `G.one` is an `A`
  and `G.monoid_·` the parent whole.
  - a class hath no constructor to name.
  - `value.member` nameth a member of the class or of any ancestor, or a parent
    by its class. parents that share an ancestor give one member. a member that
    two parents give at different arguments is ambiguous, and the parent must be
    projected first.
  - `comatch (A group_·) { … }` taketh the rows that a bizen's braces do, but no
    row seeth another's value: in one, a member's name is the global accessor.
    a parent of which no row giveth anything is found by search, and one that
    the rows give is built from them, whatever search would find.
- a definition may thus build a dictionary where a bizen
  cannot, as `to_bifunctor` doth for a profunctor, whose bifunctor's objects
  are an unwrapped lambda, and a call passeth it:
  `bifunctor~map @(* dual) @* @* @{A, B ^ (A unmake) ⇸ B} @(⇸ to_bifunctor)`.
- a member's accessor taketh the class's parameters, then the dictionary as
  `@_:`, then the member's own inputs. a header requirement is `@:` there, so
  `identity @* @ @ℤ` nameth the objects' type, leaveth the dictionary to
  search, and nameth the object.
- a member is `name: type`, and commas part them. a law is a member whose type
  requireth a proof; it hath no separate syntax, is no rewrite rule, and is
  never evaluated when unused. laws concern the methods actually supplied.
- a bizen head is a class application in second-is-function order, after its
  parameters and requirements in one bracket:
  `bizen: [@: A hath_≍; (A list) hath_≍] { … }`, where the requirement
  bindeth `A`. bizen parameters are implicit.
- a bizen defineth its members by rows parted by commas, as `comatch` doth a
  [bundle's fields](#bundles): `name ^ value`, or `a name b ^ value` with inputs
  as patterns, whose types come from the class. each required name is given
  once, in any order; missing, unknown, and repeated members, and duplicate
  instances, are rejected. members are checked in class order.
- later members may use earlier ones; a member's own body referreth to its
  global accessor, so recursive methods need ordinary recursive helpers.
- `_ ^ value` in a bizen keepeth every member that no other row giveth from a
  dictionary of the bizen's own type, as in a
  [bundle's comatch](#bundles). a class member hath no default: members that
  several bizens share are one dictionary, built by a definition, as
  `monad_bind~to_monad` is, and `bizen: effect monad { _ ^ monad_bind~to_monad }`
  taketh it. a parent that search findeth is still taken before the value's.
- in a bizen a parent that search findeth taketh precedence, so rows for its
  members are an error; otherwise they construct the parent inline. a row named as a parent's
  class giveth it whole, as `magma ^ m`, over what search would find; giving a
  parent both whole and by members is an error.

search trieth local dictionaries, then registered bizens, then inherited
instances. registered bizens go newest first, and the first success is
chosen; no bizen setteth a priority.
duplicate instance types are rejected. `B: * out` marketh an output parameter
for search to determine; unknown input heads postpone search. a
`bizen fallback: …` may resolve an otherwise stuck goal, and a goal still
unsolved needeth an annotation. an annotation's own stuck goals take their
fallback before the body is checked, as a bizen's head's before its members,
so the members of a bizen of `(initial @ℤ) monic` apply the category on
functions' morphisms as functions.
[classes and bizens](dependent.md#classes-and-bizens) stateth cycles, candidate
requirements, and depth limits.

## equality and assumptions

`equal.tung`, re-exported by `often.tung`, defineth the ordinary indexed identity
type `=` with sole constructor `=1`, which proveth an equation that
holdeth by computation. matching it rewriteth one endpoint to the other;
matching equal constructors equateth their fields, and different constructors
make the branch impossible. `≍` is boolean equality; `^` defineth a name.

```tung
bring equal.tung
let one: ℕ ^ 1
let checked: one = 1 ^ =1
let =/: [@A: *; @a, @b: A; p: a = b; b = a] ^
  match p {=1 ^ =1}
```

`equal.tung` also provideth `p =¨ f`, which putteth an equality through a
function, `=/`, which turneth one round, `=·`, which joineth two, `rewrite`,
`inspect`, `=_to_≡`, `≡_to_=`, and `=_to_≡_to_=` between equalities and
[paths](#paths), dependent function extensionality `extend`, which it
proveth through paths, the type negation `A ¬`, which is `[A; 𝟘]`, and
`a ≠ b`, which is `(a = b) ¬`.

computation includeth η. a function equaleth the lambda that applieth it, and a
value of a bundle, or of a type with one constructor, no indices, and no field
of its own type, equaleth that constructor applied to its fields, so a match on
an unknown pair computeth and every `𝟙` is `only`:

```tung
let swap: [@A, @B: *; A ∧ B; B ∧ A] ^ {a ⸴ b ^ b ⸴ a}
let swap_swap: [@A, @B: *; p: A ∧ B; ((p swap) swap) = p] ^ =1
```

- `sorry` inhabiteth any expected type as an unfinished assumption. inspecting
  it faileth at runtime; leaving it unused doth nothing.
- `axiom name: type` declareth a named axiom without a body. its
  annotation bindeth no inputs; it may be shown. reaching it at runtime faileth
  with `reached axiom 'name'`.
- checking accepteth both; [`--name`](#proof-checking) auditeth them. the
  [logical boundary](dependent.md#logical-boundary) stateth what this entaileth.

## paths

the core is cubical, in the cartesian style; it hath paths, coercion,
composition, and glue types, so univalence is a theorem. the interval
`𝕀` runneth from `0` to `1`. it is no type: it is only the input of a
function, as `[𝕀; A]`, or of a path. an interval value is a variable, `0`,
or `1`; there is no meet, join, or reversal of interval values.

`A path a b`, with `A: [𝕀; *]`, is the type of paths from `a: 0 A` to
`b: 1 A`. a path is a lambda checked against a path type, and `i p` is the
path `p` at `i`. a path at `0` or `1` is that end, whatever the path, so the
ends of a path type are definitional:

```tung
let extensionality
  : [@A, @B: *; @f, @g: [A; B]; h: [a: A; {_ ^ B} path (a f) (a g)];
    {_ ^ [A; B]} path f g]
  ^ {i ^ {a ^ i (a h)}}
let diagonal: [@A: *; f: [𝕀; 𝕀; A]; {_ ^ A} path (0 (0 f)) (1 (1 f))]
  ^ {i ^ i (i f)}
```

`homotopy/path.tung` nameth a path along a type that standeth still: for `a`
and `b` of type `A`, `a ≡ b` is `{_ ^ A} path a b`, so a square is `p ≡ q`.
`A` is implicit and learnt from the ends; where they do not show it, as for
lambdas or a constructor of a type with parameters, `a ≡ @A b` stateth it. a
line that moveth, as `{i ^ (i p) ≡ (i q)}`, is written as a lambda.

- a path lambda's body at `0` and at `1` must be the type's ends.
- a path standeth where a function `[𝕀; A]` is expected, and such a function
  standeth where a path between its own ends is expected.
- `𝕀` written as a value or annotation, an interval value where another type
  is expected, and any other value where an interval value is expected are
  rejected.
- `A coerce r s a`, with `A: [𝕀; *]`, `r` and `s` interval values, and
  `a: r A`, carrieth `a` to `s A`. from a point to itself it is `a`. along a
  constant line of a type without parameters, as `ℕ`, or of a universe, it
  is `a`; along a line of functions it coerceth the result at the input
  carried back; along a line of paths it composeth at each point; along a
  path of types `{i ^ i p}` it coerceth. along a line of a family without
  indices, as `{i ^ (i p) list}`, it taketh a constructor to the same
  constructor, each field coerced along its type: `a ‥ rest` becometh
  `(p transport a) ‥ ({i ^ (i p) list} transport rest)`. along a line of
  an indexed family the moved constructor is then carried along its
  indices by a formal coercion, which printeth as `carry` and hath no
  source form; a match on it computeth by coercing the match's results.
  an indexed family without parameters carrieth every value so, a path
  constructor at its points too. so
  `{i ^ a = (i p)} transport =1` is no `=1`, but a match of it
  that giveth `3` for `=1` giveth `3`. a line of a type variable, and
  a family's value that is no constructor or formal form, stay stuck. `A transport a` is `A coerce 0 1 a`, and
  `{i ^ A coerce 0 i a}` is the path over `A` from `a` to `A transport a`.
- `{i ^ {j = 0 ^ u, j = k ^ v}} compose r s a` composeth `a` from the
  interval value `r` to `s`. each case of the system is a face: its
  equations between interval values, as `j = 0` or `j = k`, all of which
  must hold, as in `{j = 1, k = 0 ^ u}`. each side is a value of `a`'s type
  over `i` on its face, where the face's equations hold, that at `i = r` is
  `a`, and two sides agree where both faces hold; a face never nameth `i`. from a point to itself the
  composition is `a`, and where a face holdeth it is that side at `s`. a
  path is reversed and two paths are joined by composition:

  ```tung
  let ≡/: [@A: *; @a, @b: A; p: {_ ^ A} path a b; {_ ^ A} path b a]
    ^ {i ^ {j ^ {
      i = 0 ^ j p,
      i = 1 ^ a
    }} compose 0 1 a}
  let ≡·
    : [@A: *; @a, @b, @c: A; p: {_ ^ A} path a b; q: {_ ^ A} path b c;
      {_ ^ A} path a c]
    ^ {i ^ {j ^ {
      i = 0 ^ a,
      i = 1 ^ j q
    }} compose 0 1 (i p)}
  ```

- reversing a path twice is the path only up to a square, not by
  computation, since the interval hath no reversal. `homotopy/path.tung` proveth
  that square, and the squares that a meet and a join of interval values
  would give, by composition.
- a composition's second point may be a variable, so
  `{j ^ sides compose r j a}` is the path that at `j` composeth from `r` to
  `j`: it is `a` at `r`, and its ends are `sides compose r 0 a` and
  `sides compose r 1 a`. so `{i ^ {k ^ … compose 0 k (i p)}}` is the
  square that `≡·` filleth.
- `compose` without its two points and a base is rejected.
- a composition in a function type composeth at each input, in a path type
  at each point, and in a bundle each field. in a family with one
  constructor, no indices, and no recursive field it composeth each field,
  so with `type box: [A: *; *] { put: [A; A box] }`,
  `{i ^ {j = 0 ^ (i p) put}} compose 0 1 (a put)` is
  `({i ^ {j = 0 ^ i p}} compose 0 1 a) put`. in any other family without
  indices the composition stayeth as it is written where no face holdeth,
  even `{_ ^ {j = 0 ^ 3}} compose 0 1 3`, and a match on it composeth the
  match's results: with `size` matching `none` to `0` and `_ some` to `1`,
  `({_ ^ {j = 0 ^ a some}} compose 0 1 (a some)) size` is
  `{_ ^ {j = 0 ^ 1}} compose 0 1 1`. coercion along such a family carrieth
  the composition's base and sides. in a type variable it stayeth stuck. a
  face that nameth `i`, a case that is no equation, and sides that disagree
  are rejected.
- `A ≃ B` is an equivalence: a function `f: [A; B]` whose every fibre is
  contractible. `A` and `B` may lie in different universes, and `A ≃ B`
  lieth in the greater; it is given as `f equivalent g g_path contract contract_path`.
  `b g` is the centre of the fibre over `b`, `b g_path` a path from `b` to
  `(b g) f`, `b contract a p` a path from `b g` to any point `a` of the
  fibre with `p: {_ ^ B} path b (a f)`, and `b contract_path a p` the square
  between `b g_path` and `p` over it. `homotopy/equivalent.tung` giveth `forth`,
  `back`, `≃1`, `≃·`, and `≃/`; `f invert_to_≃ g f_g g_f` is an equivalence of
  functions that undo each other, and `a forth_to_≡ b r` joineth two
  equivalences whose functions `r` joineth.
- `{j = 0 ^ e, j = k ^ f} glue B` is a glue type: each case of the system
  is a face and an equivalence from some type to `B`, and where a face
  holdeth the glue type is that case's type. a case need only be an
  equivalence on its face, and two cases agree where both faces hold.
  univalence, `homotopy/equivalent.tung`'s `≃_to_≡`, is a glue type:

  ```tung
  show let ≃_to_≡: [@A, @B: *; e: A ≃ B; A ≡ B] ^ {i ^ {
    i = 0 ^ e,
    i = 1 ^ ≃1
  } glue B}
  ```

- `{j = 0 ^ a, j = k ^ c} englue b`, checked against a glue type with a case
  for each side, is a value of it: `b` is of the base, each side is of its
  case's type on its face, and the case's function taketh the side to `b`
  there. `g unglue` taketh `g` of a glue type to its base: where a face
  holdeth it applieth that case's function, and of a glued value it is `b`.
  a glued value without a glue type expected, one with the wrong number of
  sides, and `unglue` of any other value are rejected.
- coercion and composition in a glue type go through each case's
  equivalence, so transport along `e ≃_to_≡` is `e`'s function: along
  `{i ^ [i (e ≃_to_≡); B]}`, transport of a function precomposeth `e`'s
  `back`. the steps that transport taketh stand still only up to a path,
  which `≃_to_≡_transport` giveth: in `bool`, transport along
  `flip ≃_to_≡` of `yea` is `nay` under two compositions without cases,
  `{_ ^ {}} compose 0 1 ({_ ^ {}} compose 0 1 nay)`.
- a composition in a universe is a glue type: the base glued along each
  side by coercion back along it. so paths of types join and reverse, and
  transport along a joined path is transport along each:
  `((e ≃_to_≡) ≡· (e ≃_to_≡)) transport a` is `e`'s function
  applied twice, under compositions without cases. `A coerce_≃ r s` is coercion from `r`
  to `s` along `A: [𝕀; *]` as an equivalence `r A ≃ s A`.
- univalence is proved: `p ≡_to_≃`, coercion along a path of types as an
  equivalence, undoeth `≃_to_≡` on both sides, by `≃_to_≡_to_≃` and
  `≡_to_≃_to_≡`, and `univalence: (A ≃ B) ≃ (A ≡ B)` is
  the pair as one equivalence, whose right side lieth a universe above its
  left.
- a higher inductive type hath path constructors, whose type endeth in a
  path of their own type between ends built from earlier constructors and
  recursive fields:

  ```tung
  type circle: * {
    base: circle,
    loop: {_ ^ circle} path base base
  }
  let around: [circle; ℕ] ^ {c ^ {_: circle ^ ℕ} recur circle 0 {_ ^ 0} c}
  ```

  `recur` taketh a path constructor's method as a path over the motive
  between the point methods' results, so `{_ ^ 0}` above goeth from `0` to
  `0`, and `(i loop) around` computeth to `0` at every `i`. a recursive
  field that is an end is taken by its hypothesis.

- a path constructor's result may be a path of paths: a square, or any
  higher cube, whose ends are paths built from constructors, recursive
  fields, interval variables, and path lambdas. a field that is a path of
  the family, as `p` and `q` in a square's `[a; b; p; q; …]`, is a
  recursive field whose hypothesis is a path over the motive. a path
  constructor may build an indexed family, whose method's path lieth over
  the motive at the constructor's indices, and a mutual group, whose ends
  may hold a peer's fields. nested recursion through a container, a path
  field that taketh inputs or is no path of its own type, and an end that
  nameth a later constructor or is built otherwise are rejected.
  [`homotopy/quotient.tung`](../library/homotopy/quotient.tung) is the set quotient,
  whose `squash` is a square.
- `match` and case functions give a path constructor a row that nameth its
  points before it, one for each dimension:

  ```tung
  let around: [circle; ℕ] ^ {base ^ 0, i loop ^ 0}
  let map: [@A, @B: *; f: [A; B]; A truncate; B truncate] ^ {
    a inside       ^ (a f) inside,
    i (a squash b) ^ i ((f map a) squash (f map b))
  }
  ```

  `j (i surface)` nameth a square's two points, and a row may recur
  through a path field at a point, as `f map (k p)` in
  `j (i (a flat b p q))`. the row's body at each
  end must be the point rows' result there, so `{base ^ 0, i loop ^ 1}` is
  rejected. the result may depend on the matched value, and an input whose
  type nameth it, as `t: c tag`, is carried into each row at the row's
  points. a path constructor's row without its points, with too few, rows
  of one constructor that name the points apart, a match on such a type
  that must keep records of every descendant, and an index pattern that
  matcheth a value of such a type by its constructors are rejected.
  [`higher.tung`](../byspel/higher.tung) hath a suspension and a sphere, and
  [`homotopy/truncate.tung`](../library/homotopy/truncate.tung) the propositional
  truncation.

- the runner computeth coercion, composition, glue, and path constructors
  by the kernel's rules, keeping the types they read. a program's interval
  values are `0` and `1`, so each face is true or false, and a formal
  composition that keepeth no case is observed as its base. transport along
  `e ≃_to_≡` runneth `e`'s function. an effect or a task inside a value
  that a coercion taketh apart faileth.
- `path`, `coerce`, `transport`, `compose`, `glue`, `englue`,
  `unglue`, `≃`, `equivalent`, `coerce_≃`, and `𝕀` are primitive names, so a local or
  an imported name shadoweth them.

## effects

`A effect` is a runner action returning `A`, like haskell `IO` or purescript
`Effect`. evaluating, storing, passing, and combining effects performeth nothing.
a performed effect's host inputs and results are computed fully, including
constructor fields; contained functions and effects stay unperformed.

`effect.tung` provideth the monad operations:

- `unit` wrappeth a value; `¨` changeth the result; `bind` chooseth the
  next effect from it; `then` performeth two and keepeth the latter result, and
  `>{then, a, b, c}` performeth several in order.
- `lift₂`, `apply`, and `each` perform effects left to right.
- a [fast declaration](#local-blocks-and-recursion) loopeth without bound;
  bounded repetition useth induction. calling a fast function buildeth an effect
  and performeth nothing. performing it evaluateth its inputs to their outer
  form and then unfoldeth its body, so a loop's accumulator holdeth no chain of
  pending computations, and a self-call outside any bind loopeth only when
  performed.

```tung
let main: 𝟙 effect ^ read bind {
  line some ^ line write_line,
  none ^ 'no input' write_line
}
```

fallible operations return values: `option` for absence, or `E ∨ A` with
`inject₀` for failure and `inject₁` for success. file and process operations
use `string ∨ A`; `read` returneth none at end of input. library wrappers keep
this sequencing:

- `effect/fallible.tung`: `E fallible A` wrappeth `(E ∨ A) effect`;
  `fail` faileth, `handle` handleth a fault, and `bind` stoppeth at it.
- `type/hade.tung`: `S hade F A` wrappeth `[S; (A ∧ S) F]` for any monad `F`;
  `get`, `put`, and `tweak` read and change the state. `S hade effect A` may
  perform effects, and `S hade bare A`, with `bare` from `type/bare.tung`, is
  pure.
- both provide `lift` and `unmake`, which giveth the step beneath; qualify
  them when both are imported.

tasks are opaque: `fork`, `wait`, `wait_for`, and `cancel` control them.

## host bindings

an annotated top-level let may bind a foreign operation:

```tung
let write: [string; 𝟙 effect] ^ 'write' foreign
let add_natural: [ℕ; ℕ; ℕ] ^ 'add_natural' foreign {
  m, 0      ^ m,
  m, k next ^ (m add_natural k) next
}
```

- the string key and complete type must match the host catalogue. a binding
  without arguments needeth an effect type.
- a pure operation may give a checked structural model after `foreign`; effect
  operations cannot, and named annotation inputs require one. literal inputs
  compute natively during checking and other inputs unfold the model; the
  runner always useth the native operation. a model that doth not compute as
  the native operation doth is rejected.
- `ℤ`, `float`, `unicode`, and `string` are primitive types whose
  operations and bizens come from library imports, usually `often.tung`.
  `effect` and `task` are opaque primitive families of kind `[*; *]` without
  constructors or eliminators.
- host data families such as `ℕ`, `list`, `option`, `table`, and `𝟙` are the
  types declared at their library paths; a same-spelled type elsewhere is a
  different type.

[host binding rules](dependent.md#effects-and-host-bindings) state the required
schemas; the [library guide](../library/reference.md) owneth library
contracts.

## command line

`tung --version` printeth `tung` and the version, and `tung --help` the commands.

### running

a runnable file declareth a local `main: 𝟙 effect`; functions and other result
types are rejected. the runner performeth it once, leaving unused definitions
alone, and printeth nothing beyond the program's output. parse, type, and
runtime errors print diagnostics and return status 1. trailing command
arguments reach `arguments`. `exit` endeth the run, or only its task inside
one. a final interactive `yield` performeth an effect or fully computeth a value
before printing it.

### checking

`--check` and `--check-stdin` check a module or a program: a file without
`main` is a module, and a declared `main` must be runnable as above. status is
0 on success and 1 on rejection. output includeth:

- `type ok` after success;
- `sorry: name` for each shown declaration, bizen, or `main` depending on
  `sorry`;
- `axiom: name: type` for each axiom declared in the checked file;
- the [hole goals](#holes-and-recovery).

`--no-sorry` before any command turneth reachable `sorry` into failure and
refuseth to run a `main` that dependeth on it. axioms stay allowed.

### holes and recovery

each `sorry` recordeth its expected type and named local context. `--check`
printeth `path:line:column:line:column: goal: type`, then indented `name: type`
lines, and the editor showeth the same. goals keep useful definition names,
including recursive calls.

diagnostics may keep independent goals beside a parse or type error. failed
declarations and their dependants stay unavailable, and broken imports provide
no partial names. recovery resumeth at unindented declarations outside
balanced delimiters; unfinished strings, comments, or delimiters may limit it.
running and `--name` require strict checking.

### proof checking

`tung --name name file.tung` auditeth one named declaration, without needing
`main`; qualified imports and private names may be selected. the whole file
must check. its report beginneth `name: …` and `type: …`, listeth the reachable
dependencies, and endeth `name ok` or `name error: …`:

- `axiom`: named axioms, checked against the axiom policy;
- `sorry`: unfinished definitions, a failure under `--no-sorry`;
- `host`: trusted host constants, reported under neither policy.

the closure includeth types, bodies, checking references, selected
dictionaries, host models, and inductive rules across imports, and excludeth
unrelated declarations. a referenced dictionary keepeth all fields and an
inductive family its checked group. private transitive names appear as
`path::name`. a successful audit certifieth a term under its listed
assumptions, not their consistency.

the root manifest may restrict axioms:

```yaml
dependencies: {}
proof:
  axioms: [effect~effect_unit_bind]
```

- an absent policy alloweth every axiom; `axioms: []` alloweth none.
- entries resolve to visible axioms by identity. unknown, ambiguous,
  duplicate, and non-axiom entries are errors; a private transitive
  axiom must be made visible before it can be allowed.
- `--allow-axiom name`, repeated before `--name`, replaceth the project policy;
  `--no-axiom` selecteth the empty one. they cannot be combined.
- status 0 meaneth successful checking and audit; anything else returneth 1.

a proof is checked with `--no-sorry`, which faileth only on `sorry` in the
selected closure:

```sh
tung --no-sorry --no-axiom --name zero_+ byspel/walkthrough.tung
```

VS Code's `Tung: Check Proof` auditeth the selected name, or the let at the
cursor, as `--no-sorry --name` with the project policy. it includeth unsaved
sources, showeth the report in `Tung Proof`, and discardeth it if sources
change during checking.
