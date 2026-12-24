# tung beside other provers

## foundation

|                                   | tung                                                         | lean 4                              | rocq                                                 | agda `--cubical`                     | arend                                          |
| --------------------------------- | ------------------------------------------------------------ | ----------------------------------- | ---------------------------------------------------- | ------------------------------------ | ---------------------------------------------- |
| core                              | cubical type theory                                          | calculus of inductive constructions | calculus of inductive constructions                  | de Morgan cubical type theory        | homotopy type theory                           |
| propositions separate from types? | no                                                           | yes, `Prop`                         | yes, `Prop` and `SProp`                              | no; `Prop` on request                | yes, `\Prop`                                   |
| predicative?                      | yes                                                          | yes, except `Prop`                  | yes, except `Prop` and `SProp`, and `Set` on request | yes                                  | yes, except `\Prop`                            |
| cumulative?                       | no                                                           | no                                  | yes                                                  | no; `--cumulativity` on request      | yes                                            |
| proof-irrelevant?                 | no                                                           | yes, `Prop`                         | yes, `SProp`                                         | no; `Prop` on request                | no; `\Prop` hath at most one value up to paths |
| universe polymorphism             | inferred, or written `* @u`                                  | inferred, or named by `universe u`  | on request                                           | `Level` arguments                    | inferred, with homotopy levels                 |
| inductive families                | indexed, mutual, nested                                      | indexed, mutual, nested             | indexed, mutual, nested                              | indexed, mutual, induction-recursion | indexed, mutual                                |
| recursion                         | structural, well-founded by library; `fast` for effect loops | structural, well-founded; `partial` | structural; well-founded by `Program`, `Equations`   | termination checker, sized types     | termination checker                            |

## equality

|                         | tung                                                                      | lean 4                               | rocq                               | agda `--cubical`                   | arend                     |
| ----------------------- | ------------------------------------------------------------------------- | ------------------------------------ | ---------------------------------- | ---------------------------------- | ------------------------- |
| equality                | inductive `=` without axiom K, and paths `≡`; each turneth into the other | inductive `Eq`; its proofs are equal | inductive `eq`; axiom K unprovable | `≡` is a path                      | `=` is a path             |
| interval                | cartesian, with diagonals                                                 | -                                    | -                                  | de morgan                          | `I`, with `coe` and `iso` |
| function extensionality | theorem                                                                   | theorem, from quotients              | axiom                              | theorem                            | theorem                   |
| univalence              | theorem                                                                   | refuted by proof irrelevance         | axiom, in the hott library         | theorem                            | theorem, from `iso`       |
| quotients               | higher inductive                                                          | primitive `Quot`                     | setoids                            | higher inductive                   | higher inductive          |
| higher inductive types  | path constructors of any dimension, in indexed and mutual families        | -                                    | -                                  | path constructors of any dimension | by interval constructors  |

## data, structure, and class

|                                                 | tung                          | lean 4                  | rocq                                  | agda `--cubical`                      | arend                            |
| ----------------------------------------------- | ----------------------------- | ----------------------- | ------------------------------------- | ------------------------------------- | -------------------------------- |
| inductive type                                  | `type`                        | `inductive`             | `Inductive`                           | `data`                                | `\data`                          |
| named fields                                    | `record`                      | `structure`             | `Record`                              | `record`                              | `\record`                        |
| found by search                                 | `class`                       | `class`                 | `Class`                               | any `record`, as an instance argument | `\class`                         |
| building a value                                | `comatch { a ^ …, b ^ … }`    | `{ a := …, b := … }`    | `{\| a := …; b := … \|}`              | `record { a = …; b = … }`             | `\new R { \| a => … \| b => … }` |
| a value equaleth its constructor on its fields? | yes                           | yes                     | with primitive projections            | yes                                   | yes                              |
| inheritance                                     | `class` only                  | `structure` and `class` | a field that coerceth, or a parameter | a field, or an instance argument      | `\record` and `\class`           |
| shared parents merged?                          | no; a requirement shareth one | yes                     | no; a parameter shareth one           | no; a parameter shareth one           | yes                              |
| defaults for members                            | -                             | `structure` and `class` | -                                     | -                                     | `\default`, in both              |
| update syntax                                   | -                             | `{ a with … }`          | -                                     | `record a { … }`                      | `\new a { … }`                   |

## program and proof

|                 | tung                               | lean 4                            | rocq                              | agda `--cubical`           | arend            |
| --------------- | ---------------------------------- | --------------------------------- | --------------------------------- | -------------------------- | ---------------- |
| automation      | none                               | tactics: `simp`, `omega`, `grind` | tactics: ltac, ltac2              | holes and reflection       | meta definitions |
| unfinished work | `sorry`                            | `sorry`                           | `admit`, `Admitted`               | `?` holes, `postulate`     | `{?}` goals      |
| effects         | an `effect` type and host bindings | `IO` monad                        | none; extracted code doth effects | `IO` through its backends  | -                |
| running         | its own runner                     | compiled to c                     | extracted to ocaml or haskell     | compiled through ghc or js | not run          |
| written in      | haskell                            | lean and c++                      | ocaml                             | haskell                    | java             |
| editor          | vs code                            | vs code                           | vsrocq, coqide, proof general     | emacs, vs code             | intellij idea    |
