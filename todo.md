# todo

planned work in priority order. current behaviour belongeth to the
[language reference](tongue/language.md), checker design to
[dependent.md](tongue/dependent.md), and workflow to
[development.md](tongue/development.md).

## self-hosting

the haskell stage stayeth authoritative until its tung port matcheth every
tracked `.tung` file and stage test input against an exact oracle.

- port the rest of the checker's kernel, `Tung.Core`: coercion, composition,
  and glue in `self/normalise.tung`, then inductive families, conversion, and
  checking. a line that a rule of the haskell normaliser buildeth is a
  function on values, which a tung type may not hold, so the port must name
  each kind of line by a constructor. the checker's oracle needeth the core of
  `tung --core` in an order where each definition followeth what it useth, and
  a reader of such lines in haskell, so that wrong core can be tried on both.

## tooling and maintainability

- reduce repeated normalisation and allocation in large proof checks,
  preserving inferred universe constraints and kernel rechecking. the
  kernel's recheck and checking each hole solution by inferring it are the
  largest costs. a polymorphic unfolding copieth the part of its body that
  evaluation reacheth, which evaluating under a level substitution would
  spare, and global lookups compare identities often. lean's kernel
  remembereth pairs found equal; tung's would have to keep a pair's universe
  obligations, which a trial undone droppeth.

## release

- make ci pass; it hath failed on every push since 2026-12-17. the windows
  compiler job outlasteth its limit of two hours, where ubuntu needeth ten
  minutes, though the windows byspel job passeth; the port job needeth
  `self/`, which is not committed. the editor and tidy checks still run only
  on ubuntu.
- build and test runner and extension artefacts from a clean checkout. check
  that the installed runner resolveth a git-pinned library through `tung.yaml`
  and that the packaged extension connecteth to the installed compiler.
- mend the homebrew job, whose checkout cannot read the tree of the commit that
  `Formula/tung.rb` nameth, though github hath that commit. then pin the
  formula to the published monorepo and test the installed formula with an
  external library pin.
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
