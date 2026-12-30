# todo

planned work in priority order. current behaviour belongeth to the
[language reference](tongue/language.md), checker design to
[dependent.md](tongue/dependent.md), and workflow to
[development.md](tongue/development.md).

## release

- run the release workflow by hand, mend what faileth on linux, windows, and
  intel macs, and publish `0.2.0`. until then the readme's mise and homebrew
  commands find nothing.
- see that the homebrew job passeth once that tag is pushed.
- see that the windows compiler job passeth, now that its web server test
  waiteth for nothing and its library paths are compared whatever their
  separator.

## language

- allow functions that call each other to recur over mutual types. mutual
  types are accepted, but `size` of a tree and `sizes` of its forest, each a
  `match` that calleth the other, are refused as a declaration cycle, so such a
  pair must be written by one `recur` with a motive for each family. lower the
  group to that recursor; cycles that do not descend stay errors.
- choose a syntax that copieth a bundle's value with some fields changed.
  `comatch` must now write every field, those that stay the same included.
- choose whether a class member may have a default. `effect`, `fallible`,
  `hade`, and `freer` each write the same `functor`, `applicative`, and `monad`
  bizens from their `monad_bind` by hand. a default must be checked as a
  written member is, and must not make two dictionaries of one class differ.

## self-hosting

the haskell stage stayeth authoritative until its tung port matcheth every
tracked `.tung` file and stage test input against an exact oracle.

- port the rest of the checker's kernel, `Tung.Core`: conversion, checking,
  and inductive families, then operations on floats in `self/normalise.tung`.
  the checker's oracle is `tung --replay`, which readeth the lines of
  `tung --core`, wrong ones too, and giveth a verdict on each definition.
- make the runner faster. on 2026-12-30 `self/tidy.tung` took 5.3 seconds for
  the walkthrough's 431 lines, and 1.5 for a file of 33, where the haskell
  tidier took 0.06 for the walkthrough. profile it on the ports, then choose
  between a better evaluator and compiling erased programs.

## tooling and maintainability

- reduce repeated normalisation and allocation in large proof checks,
  preserving inferred universe constraints and kernel rechecking. the
  kernel's recheck and checking each hole solution by inferring it are the
  largest costs. a polymorphic unfolding copieth the part of its body that
  evaluation reacheth, which evaluating under a level substitution would
  spare, and global lookups compare identities often. lean's kernel
  remembereth pairs found equal; tung's would have to keep a pair's universe
  obligations, which a trial undone droppeth.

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
