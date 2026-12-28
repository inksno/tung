# tung beside other provers

## foundation

|                                          | tung                    | agda `--cubical`                     | arend                | lean 4                  | rocq                      |
| ---------------------------------------- | ----------------------- | ------------------------------------ | -------------------- | ----------------------- | ------------------------- |
| core system                              | cubical type theory     | cubical type theory                  | homotopy type theory | inductive constructions | inductive constructions   |
| do propositions have their own universe? | no                      | on request, `Prop`                   | `\Prop`              | `Prop`                  | `Prop` and `SProp`        |
| predicative?                             | yes                     | yes                                  | except `\Prop`       | except `Prop`           | except `Prop` and `SProp` |
| cumulative?                              | no                      | on request                           | yes                  | no                      | yes                       |
| are propositions proof-irrelevant?       | no                      | on request, `Prop`                   | no, only by paths    | yes                     | only in `SProp`           |
| are universe levels inferred?            | yes                     | no                                   | yes                  | yes                     | on request                |
| which inductive families?                | indexed, mutual, nested | indexed, mutual, inductive-recursive | indexed, mutual      | indexed, mutual, nested | indexed, mutual, nested   |
| must recursion end?                      | except `fast` effects   | yes                                  | yes                  | except `partial`        | yes                       |
| is well-founded recursion built in?      | no, in the library      | no                                   | no                   | yes                     | by `Program`, `Equations` |

## equality

|                                       | tung                           | agda `--cubical` | arend            | lean 4             | rocq               |
| ------------------------------------- | ------------------------------ | ---------------- | ---------------- | ------------------ | ------------------ |
| is equality a path?                   | both: `≡` is, `=` is inductive | `≡`              | `=`              | no, inductive `Eq` | no, inductive `eq` |
| axiom K?                              | no                             | no               | no               | yes                | not provable       |
| which interval?                       | cartesian                      | de morgan        | `I`, with `coe`  | none               | none               |
| is function extensionality a theorem? | yes                            | yes              | yes              | yes                | no, an axiom       |
| is univalence a theorem?              | yes                            | yes              | yes              | no, it is false    | no, an axiom       |
| how are quotients made?               | higher inductive               | higher inductive | higher inductive | primitive `Quot`   | setoids            |
| higher inductive types?               | yes                            | yes              | yes              | no                 | no                 |

## data, structure, and class

|                                   | tung                       | agda `--cubical`          | arend                            | lean 4               | rocq                     |
| --------------------------------- | -------------------------- | ------------------------- | -------------------------------- | -------------------- | ------------------------ |
| what declareth an inductive type? | `type`                     | `data`                    | `\data`                          | `inductive`          | `Inductive`              |
| what declareth named fields?      | `bundle`                   | `record`                  | `\record`                        | `structure`          | `Record`                 |
| what is found by search?          | `class`                    | any `record`              | `\class`                         | `class`              | `Class`                  |
| how is a value built?             | `comatch { a ^ …, b ^ … }` | `record { a = …; b = … }` | `\new R { \| a => … \| b => … }` | `{ a := …, b := … }` | `{\| a := …; b := … \|}` |
| can a structure have parents?     | yes                        | no, only fields           | yes                              | yes                  | no, only fields          |
| are shared parents merged?        | only in a `class`          | no                        | yes                              | yes                  | no                       |
| can members have defaults?        | no                         | no                        | yes                              | yes                  | no                       |
| can some fields be updated?       | no                         | `record a { … }`          | `\new a { … }`                   | `{ a with … }`       | no                       |

## program and proof

|                               | tung          | agda `--cubical`  | arend                | lean 4            | rocq                           |
| ----------------------------- | ------------- | ----------------- | -------------------- | ----------------- | ------------------------------ |
| tactics?                      | no            | no, reflection    | no, meta definitions | yes               | yes                            |
| is an smt solver built in?    | no            | no                | no                   | smt-style `grind` | no                             |
| what marketh unfinished work? | `sorry`       | `?`, `postulate`  | `{?}`                | `sorry`           | `admit`, `Admitted`            |
| are there effects?            | yes, `effect` | yes, `IO`         | no                   | yes, `IO`         | only once extracted            |
| how do programs run?          | own runner    | through ghc or js | not run              | compiled to c     | extracted to ocaml or haskell  |
| written in?                   | haskell       | haskell           | java                 | lean and c++      | ocaml                          |
| which editor?                 | vs code       | emacs, vs code    | intellij idea        | vs code           | vs code, coqide, proof general |
