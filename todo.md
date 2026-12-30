# todo

planned work in priority order. current behaviour belongeth to the
[language reference](tongue/language.md), checker design to
[dependent.md](tongue/dependent.md), and workflow to
[development.md](tongue/development.md).

## self-hosting

the haskell stage stayeth authoritative until its tung port matcheth every
tracked `.tung` file and stage test input against an exact oracle.

- port the rest of the checker's kernel, `Tung.Core`: conversion, checking,
  and inductive families, then operations on floats in `self/normalise.tung`.
  the checker's oracle is `tung --replay`, which readeth the lines of
  `tung --core`, wrong ones too, and giveth a verdict on each definition.
- make the runner faster. on 2026-12-31 `self/tidy.tung` took 1.6 seconds for
  the walkthrough's 431 lines, 0.4 of them loading the checked program, where
  the haskell tidier took 0.06. the runner compileth erased terms to closures
  in its own process. machine code or javascript would need a second home for
  the kernel's normaliser, since a program may compute through univalence; the
  tung port of the normaliser could be it once it is whole.

## tooling and maintainability

- reduce repeated normalisation and allocation in large proof checks,
  preserving inferred universe constraints and kernel rechecking. no one cost
  standeth out since 2026-12-31: the slowest lets, as `low_make` in
  `number/polynomial/root.tung`, spend their time in instance search, the
  kernel's recheck, and recording references. lean's kernel remembereth pairs
  found equal; tung's would have to keep a pair's universe obligations, which
  a trial undone droppeth. sealing proofs of `=` was measured and refused: it
  saved a tenth, and a sealed lemma would no longer compute on an equation
  that univalence gave.
- remove interfaces from `.tung/cache` that no build can use any more; it
  groweth with every rebuilt compiler.

## library

- prove what [the library guide](library/reference.md) saith is not proved:
  the sine and cosine of a sum, that the sine cometh round again, and that
  `transpose` keepeth the determinant.

## modules and packages

- define package identities, version constraints, and lockfiles before adding a
  registry or package manager. keep the current exact-commit and local-path
  conflict rules until a version resolver hath explicit rules for transitive
  requirements and incompatible duplicates.
- define how same-named shown items from different packages affect
  qualify-if-needed lookup.

## deferred gates

- add coinductive types to the kernel only if programs with effects are to be
  proved about. try them first in the library: a stream as `[ℕ; A]`, and an
  infinite tree as the limit of its finite parts, with the three effect laws
  proved for a small effect type of that kind. only if those proofs suffer
  because unfolding is a path and doth not compute is a kernel rule worth its
  productivity check. a free inductive `effect` is no way round it while `fast`
  existeth, since an unbounded self-call could build an ill-founded one; until
  then the three effect axioms stay.
- add a packed immutable array only if benchmarks show a material bottleneck in
  list-backed algorithms or host boundaries. design the representation and host
  abi first.
- replace a haskell stage by its tung port only when the port is fast enough
  for daily use and the pipeline hath bootstrap, direct-core oracle, and
  reproducibility tests strong enough to compare the new stage.
