# todo

planned work in priority order. current behaviour belongeth to the
[language reference](tongue/language.md), checker design to
[dependent.md](tongue/dependent.md), and workflow to
[development.md](tongue/development.md).

## cubical kernel

the kernel becometh a cartesian cubical type theory, as ABCFHL, redtt, and
cooltt have, so function extensionality and univalence are theorems and
higher inductive types give quotients. the interval, faces with diagonals,
dependent paths, coercion, homogeneous composition with sides typed on
their faces, formal composition in every family and formal coercion in
indexed families with eliminators computing on both, so that `=` is an
ordinary indexed family with kan operations, glue types, composition in
universes, higher inductive types with path constructors of any dimension
in indexed and mutual families and with `match` rows, their source syntax,
the univalence theorem, and running all of it, are done, as
[dependent.md](tongue/dependent.md#paths) saith. each later stage keepeth
every library module checking. the chosen source names are `coerce` for
`coe`, with `transport` its case from zero to one, replacing `is.tung`'s,
`compose` for `hcom`, its filler being a composition to a variable point, a system's
cases written `{i = 1 ^ u, j = k ^ v}`, `glue`, `englue`, and
`unglue`, `≃` for equivalence, `≃_to_path` and `univalence`; a higher
inductive type's path constructor is one whose result is a path of the
family, and `=` and `reflect` stay.

- extend the logical boundary in [dependent.md](tongue/dependent.md) with
  each stage, and keep axiom K unprovable: univalence refuteth it.

## dependent language

- weigh cumulative universes, as rocq's, if `raise` becometh common: a type
  in `* @u` would also be in `* @v` for `u ≤ v`, with no `wrap`. kernel
  conversion, unification, and instance search would then compare
  universes by `≤` in a direction rather than by equality, a function's
  domain staying invariant; a declared type's parameters would need an
  inferred variance; and coercion, composition, and glue in universes must
  agree at every level. it is consistent and predicative, but undoeth
  lean's symmetric conversion, which tung keepeth.
- show an inferred universe parameter in hover and `--name` by a fresh
  name, as `* @u`, rather than at its least number, as `* @0`: a shown
  signature written back fixeth each inferred level, where its source `*`
  was polymorphic.

## self-hosting

the haskell stage stayeth authoritative until its tung port matcheth every
tracked `.tung` file and stage test input against an exact oracle.

- port the parser with well-founded recursion from `type/accessible.tung`,
  reading the pieces of `self/token.tung`, the lexer's port. recursive
  descent over a token list is not structural; fuel is a stopgap, not the
  design.
- port the tidier after it, since it readeth tokens, comments, and the
  parse. `tung --tidy-stdin` is its oracle: a differential test runneth the
  port on all tracked `.tung` files and the tidy test inputs and compareth
  bytes.

## tooling and maintainability

- reduce repeated normalisation and allocation in large proof checks,
  preserving inferred universe constraints and kernel rechecking. measured on
  `real.tung` on 2026-12-15, the profile is flat: elaboration's unification
  taketh about a quarter, the kernel's recheck about half, its folded
  conversion a fifth, and identity comparison in global lookups a tenth.
  lean's kernel remembereth pairs found equal; tung's would have to keep a
  pair's universe obligations, which a trial undone droppeth.

## release

- run the windows ci jobs, which have never run, and fix what they find. the
  runner and tests read and write utf-8 with line feeds, library module
  names use `/`, and the makefile nameth the installed runner with its
  suffix; the editor and tidy checks still run only on ubuntu.
- build and test runner and extension artefacts from a clean checkout. check
  that the installed runner resolveth a git-pinned library through `tung.yaml`
  and that the packaged extension connecteth to the installed compiler.
- after publishing the monorepo, update `Formula/tung.rb` to that commit and
  test the installed formula with an external library pin.
- define a release-version policy shared by `tongue/` and `vscode/`. then add
  changelogs and signed runner artefacts.

## modules and packages

- define package identities, version constraints, and lockfiles before adding a
  registry or package manager. keep the current exact-commit and local-path
  conflict rules until a version resolver hath explicit rules for transitive
  requirements and incompatible duplicates.
- define how same-named shown items from different packages affect
  qualify-if-needed lookup.

## deferred gates

- a free inductive `effect`, whose laws would follow by induction, needeth
  coinduction while `fast` existeth, since an unbounded self-call could build
  an ill-founded inductive effect. until then the three effect axioms stay.
- add a packed immutable array only if benchmarks show a material bottleneck in
  list-backed algorithms or host boundaries. design the representation and host
  abi first.
- replace a haskell stage by its tung port only when the pipeline hath
  bootstrap, direct-core oracle, and reproducibility tests strong enough to
  compare the new stage.
