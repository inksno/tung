# tung

tung is a functional programming language with

- infix notation,
- lazy evaluation,
- inductive types and type families, and
- predicative dependent types with cubical paths, as
  [the design](tongue/dependent.md#logical-boundary) saith.

## install

with [mise](https://mise.jdx.dev), on linux, macos, or windows:

```sh
mise use --global github:inksno/tung
```

or with homebrew:

```sh
brew tap inksno/tung https://github.com/inksno/tung.git
brew install inksno/tung/tung
```

to build from a clone instead, run `make compiler-install`. it installeth the
command at `~/.local/bin/tung`; set `PREFIX` or `BIN_DIR` to choose another
place.

## run

| command                                | purpose                                        |
| -------------------------------------- | ---------------------------------------------- |
| `tung file.tung [arguments...]`        | runneth `main` with the arguments              |
| `tung --check file.tung`               | checketh a module, or a program and its `main` |
| `tung --no-sorry --check file.tung`    | also faileth when a proof assumeth `sorry`     |
| `tung --name name file.tung`           | printeth a name's type and its assumptions     |
| `tung --tidy file.tung [more.tung...]` | tidieth files in place                         |
| `tung --version`                       | printeth the version                           |

`--no-sorry` before any command turneth reachable `sorry` into failure. to
check a proof, add `--no-sorry` and, to refuse axioms, `--no-axiom`. the
[proof checking guide](tongue/language.md#proof-checking) describeth axiom
allowlists and editor support. try it on a proof in the
[walkthrough](byspel/walkthrough.tung):

```sh
tung --no-sorry --no-axiom --name zero_+ byspel/walkthrough.tung
```

## libraries

the standard library liveth in [`library/`](library/). a
`tung.yaml` file nameth the libraries a project useth:

```yaml
dependencies:
  library:
    path: library
```

## next steps

- read and run the [walkthrough](byspel/walkthrough.tung): `tung byspel/walkthrough.tung`.
- set up the [editor extension](vscode/readme.md).
- a few keywords differ from other languages, as `bring` for import and
  `bizen` for instance. the [word list](book/keyword.md) giveth every
  keyword and the names programs use most.
- tung useth dependent types. the [design](tongue/dependent.md)
  explaineth its rules.

the [changelog](changelog.md) telleth what is new in each release.
contributors and agents start at [`AGENTS.md`](AGENTS.md).

## licence

tung is free software under the GNU LGPL, version 3 or later.
[`COPYING.LESSER`](COPYING.LESSER) holdeth its terms, and
[`COPYING`](COPYING) the GNU GPL they build on.
