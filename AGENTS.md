# agent guide

audience: ai agents that change this repository. purpose: the document map,
writing rules, workflow, and test gates. every rule here is binding.

## document map

each document hath one audience and one purpose. a rule liveth in one document
per audience; other documents link to it.

| document                                             | audience | purpose                                                 |
| ---------------------------------------------------- | -------- | ------------------------------------------------------- |
| [`readme.md`](readme.md)                             | people   | install, run, and find the next step                    |
| [`byspel/walkthrough.tung`](byspel/walkthrough.tung) | people   | a checked tour of every language feature                |
| [`book/keyword.md`](book/keyword.md)                 | people   | keywords, primitives, and common library names          |
| [`vscode/readme.md`](vscode/readme.md)               | people   | editor setup and features                               |
| [`changelog.md`](changelog.md)                       | people   | what changed in each release                            |
| [`AGENTS.md`](AGENTS.md)                             | agents   | workflow, writing rules, and test gates                 |
| [`naming.md`](naming.md)                             | agents   | word choice and the words that differ from common terms |
| [`tongue/language.md`](tongue/language.md)           | agents   | what a program author writeth and observeth             |
| [`tongue/dependent.md`](tongue/dependent.md)         | agents   | checker algorithms, logic, and design decisions         |
| [`tongue/development.md`](tongue/development.md)     | agents   | commands, module boundaries, and structural decisions   |
| [`library/reference.md`](library/reference.md)       | agents   | standard library design boundaries                      |
| [`todo.md`](todo.md)                                 | agents   | planned work only, in priority order                    |

`CLAUDE.md` importeth this file. what concerneth one file, its
representation, invariants, data flow, theorems, or internal decisions,
liveth in comments in that file, not in these documents; a document keepeth
what spanneth files.

when prose disagreeth with behaviour, the implementation and tests decide. fix
the prose in the owning document.

## writing rules

- start prose and source comments with lowercase letters unless syntax or a
  fixed identifier requireth otherwise.
- use british spelling.
- write `th`, never the letter thorn, in prose, comments, and names.
- use `-eth` for english third-person singular present verbs. use `hath` for
  `has` and `doth` for `does`.
- use `thou` and `thee` for singular subject and object, and `-st` for a verb
  with `thou`: `thou hast`, `thou dost`, `thou checkest`. use `ye` and `you`
  for plural subject and object. never use `you` as a subject.
- use `e`, `em`, and `es` for third-person singular personal pronouns:
  subject, object, and possessive respectively.
- object-language names use snake_case, including `.tung` paths and host
  keys, and choose words as [`naming.md`](naming.md) saith: no coined
  words, a germanic word where one naturally fitteth, otherwise the common
  word. haskell and tooling identifiers use conventional compiler terms.
- a name putteth a namespace-like part first, then the concept it owneth,
  then qualifiers: `⊑_total` is `⊑`'s `total`, `effect_bind` is
  `effect`'s `bind`. a name that spelleth an expression keepeth the
  expression's term order, as `unit_bind` or `zero_+`, and a conversion
  stayeth `a_to_b`.
- a file name putteth its concept first and what qualifieth it after:
  `ring_complex.tung` saith that complex numbers are a ring, `continuum_real`
  that the real line is a continuum, and `ring_commutative` is a kind of ring.
- a compound declared name keepeth each term's own spelling, including symbols:
  `≍_to_=`, `⊑_total`, and `⊑_=`. ordinary word-named terms such as
  `unit` keep their spelling too, as in `bind_unit`. how a term
  that saith something is spelled there, [`naming.md`](naming.md) telleth.
- a name doth not repeat its module's file name: a shown name is read
  qualified, so `a.tung` showeth `to_b`, read `a~to_b`, not `a_to_b`. the
  same name may be used in different files.
- documents for people use short, simple sentences and examples. they omit
  internal detail and link to the agent documents.
- documents for agents state every rule, boundary, and rejection case. they
  stay precise rather than short.

`make prose-test` checketh the mechanical rules in markdown and source comments.

## workflow

- inspect `git status` and the touched diff first. the maintainer often editeth
  the library and examples while an agent worketh. reread a file before editing
  it, and preserve unrelated changes.
- read the owning document, source, and positive and adversarial tests.
- change the owning stage first, then its consumers. never hide a checker
  weakness by changing the library merely to fit it.
- prefer simple code over broad abstraction. remove a superseded form instead
  of keeping two spellings for one feature.
- update stable language behaviour in `tongue/language.md` or
  `tongue/dependent.md`, and module relationships in `tongue/development.md`.
- treat old examples as possible stale artefacts. do not restore retired
  syntax without checking the lexer, parser, checker, evaluator, and tests.
- `Tung.*` is an implementation namespace. language work doth not rename it.
- never hand-edit generated metadata or build output. `make language-metadata`
  regenerateth `vscode/generated/`.

three syntax facts cause frequent mistakes:

- in an unmarked sequence the second term is the function: `a f b` is `f a b`,
  so `f {a ^ a}` applieth the lambda to `f`. write `{a ^ a} f`.
- declarations are `let name ^ body` or `let name:annotation ^ body`.
  arguments are annotation slots: `let f: [a, b:;] ^ ...`, not `let a f b`.
  `;` separateth slots and `,` joineth names that share one type, so
  `[a: A, b: B]` is an error; write `[a: A; b: B]`.
- a named slot bindeth its name, so the body after `[l: A list; r]` hath type
  `r`: write `match l { … }`, not a case function `{ … }`, which needeth a
  bare slot such as `[A list; r]`.

## change and test boundaries

| change                                  | required follow-up                                                                                                |
| --------------------------------------- | ----------------------------------------------------------------------------------------------------------------- |
| syntax or tokens                        | parser marks, tidier, diagnostics, language document, byspels, tests, `vscode/` grammar, and the ports in `self/` |
| type, effect, class, or bizen semantics | type and evaluator regressions, library checking, and language document                                           |
| core or source checking                 | core and source test groups, their fixtures, and `tongue/dependent.md`                                            |
| runtime or host surface                 | primitive or host catalogue, `library/_foreign.tung`, exact evaluator tests, and runner boundary                  |
| public library api                      | doc comments, library tests, and a realistic byspel when useful                                                   |
| editor behaviour                        | `vscode/` compiler roles and navigation model, typescript checks, and editor tests                                |

before handoff:

- run `make compiler-test` for compiler or library work;
- run `make editor-test` after editor, tidier, or syntax work;
- run `make byspel-test` after runner or checker changes;
- run `make self-test` after lexer, parser, tidier, or `self/` changes;
- run `make prose-test` after prose changes;
- run `make version-check` after changing the version or the changelog;
- run `git diff --check`;
- report every check that could not run.

`make check` runneth every check above.

`TUNG_TEST_GROUP="parse type"` selecteth compiler groups; the names are listed in
`tongue/test/Main.hs`. `TUNG_TEST_PROGRESS=1` printeth each case number, and a
case that lasteth 20 minutes endeth its group and is named. the
first run after a compiler change checketh the whole library, which taketh
minutes; it is saved, so later runs check only edited modules and what
bringeth them. run narrow groups while iterating, and the whole round once
before handoff. editor tests
need a built compiler: `TUNG_EXECUTABLE=$(cd tongue && cabal list-bin exe:tung)
npm test --workspace=tung-vscode`.

tests are part of the specification. keep successful and adversarial cases at
the stage that owneth each rule. use exact results when deterministic, and
let each rejection case name the message it expecteth, so that it cannot
pass on an unrelated error. keep tests concise: share helpers, use haskell
multiline strings for sources with several lines, and delete cases that only
restate another case.

## formatting

the pre-commit hook formateth staged haskell with ormolu, tung with
`tung --tidy`, and markdown with prettier. use ormolu, not fourmolu.
