# tung development guide

audience: agents. purpose: how the compiler and editor are built: commands,
repository layout, module boundaries, and structural decisions. [`language.md`](language.md) owneth what programs mean,
[`dependent.md`](dependent.md) the checker's algorithms, and
[`AGENTS.md`](../AGENTS.md) workflow and test gates.

## setup and commands

compiler development requireth ghc 9.12 or newer (ci useth 9.12.4); editor and
prose checks require node.js and npm. `tung.yaml` selecteth the local
[`library/`](../library/) for tests. from the repository root:

```sh
mise install
lefthook install
make setup
```

`make setup` runneth all tests and installeth the runner and, with the `code`
command, the VS Code extension. the root `package.json` declareth `vscode/` as
an npm workspace, and `make` coordinateth its scripts with the haskell build
and formula check.

| command                 | purpose                                                                    |
| ----------------------- | -------------------------------------------------------------------------- |
| `make build`            | buildeth the compiler and editor                                           |
| `make test`             | runneth compiler, byspel, port, prose, version, editor, and formula checks |
| `make check`            | runneth `make test`, `make tidy-check`, and `git diff --check`             |
| `make tidy-check`       | checketh ormolu and canonical tung tidying without changing files          |
| `make compiler-test`    | testeth parsing, typing, evaluation, library modules, and integration      |
| `make byspel-test`      | runneth the deterministic byspels and checketh their results               |
| `make self-test`        | compareth each tung port of a compiler stage with its haskell oracle       |
| `make editor-test`      | runneth the VS Code extension tests                                        |
| `make version-check`    | checketh that every file nameth the version of `tung.cabal`                |
| `make compiler-install` | installeth the runner in `~/.local/bin` by default                         |
| `make benchmark`        | runneth repeatable compiler and evaluator workloads                        |

the `tung-vscode` workspace hath `npm test` (`TUNG_EXECUTABLE` nameth another
compiler), `npm run update:metadata` and `npm run check:metadata` for the
generated language names, `npm run package`, `npm run install:extension`, and
`npm run setup`, which testeth and installeth. ci runneth the compiler, byspel,
port, editor, prose, version, and formula checks as separate jobs on pushes and pull
requests, and the compiler and byspel checks on windows too, whose jobs run
the makefile in git's bash with line endings kept; the homebrew workflow also testeth formula installation. ci
solveth haskell dependencies at the hackage index state that
`HACKAGE_INDEX_STATE` in `.github/workflows/test.yml` nameth, written to an
ignored `tongue/cabal.project.local`; a local build useth its own index.

## release

mise installeth the runner from the assets of a github release, which
`.github/workflows/release.yml` buildeth, and homebrew buildeth it from the
release's tag. a version hath three parts, as `0.2.0`, and is the same
everywhere. to publish one:

1. set it as `version` in `tung.cabal`, `vscode/package.json`, and
   `package-lock.json`, and as `tag` in `Formula/tung.rb`.
2. write what changed under a heading `## 0.2.0` at the top of
   [`changelog.md`](../changelog.md), which becometh the release's notes.
3. run `make version-check`, which refuseth a file that nameth another version.
4. commit, and push the commit and a tag that is the version, without a `v`.

the tag must equal the version in `tung.cabal`. a run of the workflow by hand
buildeth and checketh every platform's package without publishing. an asset is
named `tung-<version>-<platform>.tar.gz`, by which mise chooseth it, holdeth the
runner and its licences at the top, and is signed by a github attestation, which
mise checketh.

## repository layout

| path         | purpose                                                      |
| ------------ | ------------------------------------------------------------ |
| `tongue/`    | haskell compiler, evaluator, tidier, repl, runner, and tests |
| `library/`   | standard library source and design guide                     |
| `vscode/`    | npm workspace for the VS Code extension                      |
| `Formula/`   | homebrew formula                                             |
| `tung.yaml`  | local and git-pinned library dependencies                    |
| `byspel/`    | checked examples for people, the walkthrough first           |
| `self/`      | tung ports of compiler stages and their oracles' edge cases  |
| `benchmark/` | compiler and evaluator workloads                             |

## compiler stages

```text
source text
  -> lossless pieces with utf-16 spans
  -> one expression parser for types and values, and the concrete tree
  -> project loading and import resolution
  -> bidirectional elaboration, pattern compilation, and instance search
  -> independent dependent-kernel checking
  -> normalisation for conversion, or erasure for runtime execution
```

- lexing needeth no parser state, and parsing no type information.
- elaboration may insert implicit arguments and solve typed contextual holes;
  the kernel rejecteth every term hole and validateth completed definitions.
- normalisation computeth type equality and never performeth an effect. runtime
  evaluation consumeth checked programs and never repaireth static errors.
- editor analysis may approximate incomplete source; compiler results stay
  authoritative.

the library's modules form layers. a module importeth only from its own
layer or an earlier one, and the `layering` test group refuseth a module
without a layer:

| layer       | modules                                                                                                                       |
| ----------- | ----------------------------------------------------------------------------------------------------------------------------- |
| foundations | `Tung.Token`, `Tung.Concrete`, `Tung.Identity`, `Tung.Primitive`, `Tung.Web`                                                  |
| core        | `Tung.Core` and `Tung.Core.*`: core terms, normalisation, universes, inductive families, and kernel checking                  |
| source      | `Tung.Source` and `Tung.Source.*`: parsing, elaboration, instance search, patterns, modules, and interfaces                   |
| runner      | `Tung.Run`: erased evaluation and effect execution                                                                            |
| clients     | `Tung`, `Tung.Format` and `Tung.Format.*`, `Tung.Highlight`, `Tung.Project`, `Tung.Library`, `Tung.Diagnostic`, `Tung.Editor` |

| module                         | responsibility                                                                                                         |
| ------------------------------ | ---------------------------------------------------------------------------------------------------------------------- |
| `Tung.Token`                   | lexical syntax, lossless pieces, and utf-16 source locations                                                           |
| `Tung.Concrete`                | the lossless concrete syntax tree from pieces and parser marks                                                         |
| `Tung.Identity`                | nominal module and symbol identities, symbol sharing, and import namespaces                                            |
| `Tung.Primitive`               | one host catalogue, nominal constructor identities, and pure operations                                                |
| `Tung.Web`                     | a bounded, one-request-per-connection http/1.1 transport for the runner's server effects                               |
| `Tung.Core.Syntax`             | core terms, binder-aware traversals, product telescopes, and application spines                                        |
| `Tung.Core.Check`              | independent kernel checking and checked environments                                                                   |
| `Tung.Core.Inductive`          | positivity, nested specialisation, and checked eliminator rules                                                        |
| `Tung.Core.Value`              | the values of evaluation, and what is read from one without evaluating                                                 |
| `Tung.Core.Normalise`          | glued normalisation by evaluation and quotation                                                                        |
| `Tung.Core.Kan`                | coercion, composition, and glue, which evaluation calleth and which evaluate                                           |
| `Tung.Core.Universe`           | universe constraints and exact entailment                                                                              |
| `Tung.Core.Interval`           | cartesian interval points, solved faces, and their substitutions                                                       |
| `Tung.Core.Host`               | trusted primitive definitions and host signature checking                                                              |
| `Tung.Core.Literal`            | literal types and host value conversion                                                                                |
| `Tung.Core.Outline`            | checked core and kernel answers printed as lines, for the kernel's port                                                |
| `Tung.Core.Read`               | the lines of `Tung.Core.Outline` read back as unchecked core                                                           |
| `Tung.Core.Replay`             | a finished environment built again through the kernel from the primitives                                              |
| `Tung.Core.Model`              | the equations that a host operation's model must satisfy                                                               |
| `Tung.Source.Parse`            | declarations, expressions, source roles, node marks, and recovery                                                      |
| `Tung.Source.Unused`           | the brings and private names a checked root never useth                                                                |
| `Tung.Source.Outline`          | a parse printed as lines, the oracle of the parser's port                                                              |
| `Tung.Source.Syntax`           | one source expression syntax and lexical free-name analysis for types and values                                       |
| `Tung.Source.Unify`            | the elaboration monad: contextual metavariables, unification, speculative checking, recorded goals                     |
| `Tung.Source.Value`            | folded value comparison for unification and display quotation for goals                                                |
| `Tung.Source.Level`            | universe display assignment and least-conflict explanation                                                             |
| `Tung.Source.Render`           | source-style core rendering, with visible aliases for diagnostics                                                      |
| `Tung.Source.Environment`      | checked module state, checking references, visibility, exports, class registries, and source display                   |
| `Tung.Source.Have`             | the slots that `have` shareth, written into later headers before declarations are ordered                              |
| `Tung.Source.Proof`            | dependency closure, assumption auditing, and axiom policy checking                                                     |
| `Tung.Source.Module`           | import graphs, namespaces, and declaration scheduling                                                                  |
| `Tung.Source.Cache`            | checked module interfaces on disk                                                                                      |
| `Tung.Source.Error`            | structured source failures, locations, and diagnostic context                                                          |
| `Tung.Source.Instance`         | dictionary goals, candidate selection, and inherited instance search                                                   |
| `Tung.Source.Dictionary`       | the one shape of classes and bundles: constructor, parents, members, and accessors                                     |
| `Tung.Source.Parent`           | a class's parents: overlap, merged dictionaries, and their accessors                                                   |
| `Tung.Source.Pattern`          | structural, course-of-values, and mutual recursion lowering; facade for pattern compilation                            |
| `Tung.Source.Pattern.Match`    | pattern matrices, coverage, row splitting, and literal rows                                                            |
| `Tung.Source.Pattern.Index`    | index unification and refined motives for indexed splits                                                               |
| `Tung.Source.Pattern.Common`   | match types, family splits, binder walks, and memo tuples                                                              |
| `Tung.Source.Scope`            | lexical contexts, local binding transitions, typed application, and a stack of active recursion evidence               |
| `Tung.Source.Expression`       | bidirectional expression checking, application, field access, matches, and local definitions                           |
| `Tung.Source.Elaborate`        | one declaration's elaboration run, checking references, goal rendering, and the unsolved-hole check                    |
| `Tung.Source.Declaration`      | lets, host bindings, types, classes, bizens, and law proofs                                                            |
| `Tung.Source`                  | public source facade: snapshot and cached import compilation, audits, and expression queries                           |
| `Tung.Run`                     | erased evaluation, effect execution, and the process host                                                              |
| `Tung.Format`                  | the canonical tidier: a document built from the concrete tree                                                          |
| `Tung.Format.Shorten`          | token rewrites before layout: duplicate brings, η-expansions, redundant parentheses, nested products, and shared types |
| `Tung.Format.Layout`           | the wadler–leijen layout to the line limit, and case-row alignment                                                     |
| `Tung.Highlight`               | roles, tokens, declarations, imports, and rows of one parse for editors                                                |
| `Tung.Project`, `Tung.Library` | project loading and manifest resolution                                                                                |
| `Tung.Diagnostic`              | source failures, goals, unused things, and the proof report as clients print them                                      |
| `Tung.Editor`                  | the editor session protocol                                                                                            |

`Tung` exposeth source services, diagnostics, the editor session, metadata,
and library and project loading; `Tung.Core` the checked core. source
compilation and erased execution have separate facades, `Tung.Source` and
`Tung.Run`. the executable's `Main` parseth commands and printeth their
results; commands and the editor use one compiler.

## module notes

a module's header comment, or a test or tool file's opening comment, owneth
what concerneth that file alone, as [`AGENTS.md`](../AGENTS.md#document-map)
saith. the paths that cross modules:

- loading: `Tung.Project` readeth sources and `Tung.Library` resolveth
  manifests; `Tung.Source` compileth reached modules through `Source.Module`
  and the interface cache of `Source.Cache`, and the command line and
  `Tung.Editor` share that one cached path.
- elaboration: `Source.Declaration` lowereth declarations, `Source.Expression`
  checketh expressions, `Source.Instance` solveth dictionary goals from core
  types alone, and `Source.Pattern` lowereth matching and recursion; the
  [checker document](dependent.md) owneth their algorithms.
- checking references: `Source.Unify` collecteth them, and the header of
  `Source.Proof` traceth them to the audit.
- verdicts: `Check.defineApart` giveth a definition's environment and, apart
  from it, the kernel's verdict. `Source.Declaration` starteth the verdict on
  a free core and carrieth it in its declaration's context, and
  `Source.Module` requireth each before it returneth a module.
- recovery: `Token.lexPieces`, `Parse.recover`, and `Concrete` keep broken
  source readable; `Unify.recover`, `Declaration.recoverDeclarations`, and
  `Source.recoverSnapshotHoles` show goals after a failure.
- rechecking: a cached interface is trusted when it is loaded. `Core.Replay`
  trusteth neither it nor the elaborator: `tung --recheck` buildeth every
  definition that a file reacheth again and requireth each to come out the
  same, a family's metadata, rules, and recursors included, and `tung
--replay` doth so for the lines of `tung --core`, however they were
  changed. a new way to put a definition into an environment needeth its
  case there.
- evaluation and the kan rules are mutually recursive, so `Core.Kan`
  importeth `Core.Normalise` by its `hs-boot` file, which listeth what those
  rules use of evaluation. no other modules import each other.
- runtime: `Tung.Run` evaluateth erased programs, and `Tung.Primitive` is
  the one host catalogue that the kernel and the runner share.
- tidying: `Tung.Format` buildeth the document, `Format.Shorten` rewriteth
  tokens first, and `Format.Layout` layeth it out.
- tests: `tongue/test/Main.hs` runneth the compiler groups,
  `Test.Harness` shareth compiled imports, `test/fixture/` holdeth the sources that several tests
  extend, `tool/byspel.test.mjs` runneth the byspels, and `tool/self.test.mjs` compareth each tung port with its oracle.

## ports

`self/` holdeth the tung ports of compiler stages. each is run on source files
and must print exactly what its oracle, a command of the haskell compiler,
printeth.

| port                  | oracle              | what it doth not do yet                           |
| --------------------- | ------------------- | ------------------------------------------------- |
| `self/token.tung`     | `tung --pieces`     | the strict lexer's failure messages               |
| `self/parse.tung`     | `tung --parse`      | nothing                                           |
| `self/tidy.tung`      | `tung --tidy-stdin` | the lexer's message, for a source that lexeth not |
| `self/universe.tung`  | `tung --levels`     | nothing                                           |
| `self/normalise.tung` | `tung --normal`     | float operations                                  |

- `self/syntax.tung` hath the syntax types, as `Tung.Source.Syntax`,
  `self/mark.tung` the roles, node spans, and scopes that the parser marketh,
  `self/tree.tung` buildeth the concrete tree of them, as `Tung.Concrete`, and
  `self/outline.tung` printeth a parse, as `Tung.Source.Outline`.
- a parser of the port giveth a value, the tokens left, and a proof that they
  are an end of the tokens it was given. an expression within another is parsed
  by recursion on those ends, which `type/accessible.tung` maketh structural.
  only the combinators at the head of `self/parse.tung` handle the proofs and
  gather the marks.
- `self/shorten.tung` and `self/layout.tung` are the tidier's `Shorten` and
  `Layout`. the haskell stage rewriteth the source's text until nothing
  applieth; the port shorteneth each bracket's inside before the bracket, in
  one fold over the tree.
- `self/universe.tung` is the kernel's `Universe`. its input is no tung source
  but a file of questions, whose form `Tung.Core.Outline` stateth. where the
  haskell solver relaxeth integer differences, the port raiseth natural
  numbers from zero, so only verdicts and least levels are compared, not
  assignments. a change of the solver changeth its port, and
  `self/universe_edges.txt` hath a line for each case.
- `self/core.tung` hath the kernel's terms and definitions, and readeth them
  from the lines of `tung --core`, which name each definition by a number.
  `self/normalise.tung` evaluateth and quoteth them as `Tung.Core.Normalise`
  doth, and is run on such lines, not on tung source. no measure that tung
  seeth boundeth evaluation, so its rules take the others from an `engine` that
  recurreth on a count of nested calls. the count is an input and not a
  literal beside its use, or checking the port would unfold it.
- `self/interval.tung`, `self/value.tung`, and `self/kan.tung` are the kernel's
  `Interval`, `Value`, and `Kan`. a haskell rule buildeth a line as a function
  on values, which a tung type may not hold, so `closure` hath a constructor
  for each kind of line, holding what the function captureth, and `open_line`
  saith what each giveth. a new line in `Kan` or in the eliminator's rules
  needeth its constructor there.
- `self/normalise_edges.tung` hath a declaration for each host operation and
  each rule of `Normalise`, and `self/kan_edges.tung` one for each rule of
  `Kan`. a change of the normaliser changeth its port and those.
- a change of the lexer, the grammar, or a parse error's message changeth its
  port too, and `self/parse_edges.txt` hath a line for each failure and for
  each way that recovery resumeth. a change of the tidier changeth its
  port, and `self/tidy_edges.txt` hath a line for each form.

## editor

`tung --editor-session` starteth `Tung.Editor`, whose header owneth the
session protocol. [`vscode/`](../vscode/) owneth the language server,
generated metadata, and editor tests; `tung --language-metadata` emitteth the
compiler-owned lexical names. the editor neither lexeth nor parseth tung:
highlighting returneth the compiler's syntax, which neither checketh types
nor loadeth imports, and textmate supplieth immediate lexical colours. the
editor resolveth no global and no bring itself; the header of
`vscode/server/workspace.ts` owneth its name resolution.
`npm run benchmark:highlight --workspace=tung-vscode`, after both components
are built, measureth fresh and cached highlighting.

## structural decisions

each choice was weighed against an alternative.

- the namespaces follow the layers. the parser and source syntax sit under
  `Tung.Source` beside elaboration, since the source boundary owneth one
  parse that the tidier and highlighting also read. the elaboration monad is
  `Source.Unify`, not a core module: it carrieth source spans and failures,
  and no core module importeth the source layer.
- the editor session is a library module, `Tung.Editor`, rather than part of
  the executable: the command line and the session share the cached import
  path, goal rendering, and the proof report, and `Main` keepeth only
  command parsing and printing.
