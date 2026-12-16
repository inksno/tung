# tung beside other provers

## foundations

|                                   | tung                                                         | lean 4                              | rocq                                               | agda `--cubical`                     | arend                                          |
| --------------------------------- | ------------------------------------------------------------ | ----------------------------------- | -------------------------------------------------- | ------------------------------------ | ---------------------------------------------- |
| core                              | cubical type theory                                          | calculus of inductive constructions | calculus of inductive constructions                | de Morgan cubical type theory        | homotopy type theory                           |
| propositions separate from types? | no                                                           | yes, `Prop`                         | yes, `Prop` and `SProp`                            | no; `Prop` on request                | yes, `\Prop`                                   |
| impredicative?                    | no                                                           | yes, `Prop`                         | yes, `Prop`                                        | no                                   | yes, `\Prop`                                   |
| cumulative?                       | no                                                           | no                                  | yes                                                | no; `--cumulativity` on request      | yes                                            |
| proof-irrelevant?                 | no; proofs may compute data                                  | yes, `Prop`                         | yes, `SProp`                                       | no; `Prop` on request                | no; `\Prop` hath at most one value up to paths |
| universe polymorphism             | inferred, or written `* @u`                                  | inferred, or named by `universe u`  | on request                                         | `Level` arguments                    | inferred, with homotopy levels                 |
| inductive families                | indexed, mutual, nested                                      | indexed, mutual, nested             | indexed, mutual, nested                            | indexed, mutual, induction-recursion | indexed, mutual                                |
| recursion                         | structural, well-founded by library; `fast` for effect loops | structural, well-founded; `partial` | structural; well-founded by `Program`, `Equations` | termination checker, sized types     | termination checker                            |

## equality

|                         | tung                                                                  | lean 4                               | rocq                               | agda `--cubical`                   | arend                     |
| ----------------------- | --------------------------------------------------------------------- | ------------------------------------ | ---------------------------------- | ---------------------------------- | ------------------------- |
| equality                | inductive `=` without axiom K, and paths; each turneth into the other | inductive `Eq`; its proofs are equal | inductive `eq`; axiom K unprovable | `≡` is a path                      | `=` is a path             |
| interval                | cartesian, with diagonals                                             | -                                    | -                                  | de morgan                          | `I`, with `coe` and `iso` |
| function extensionality | theorem                                                               | theorem, from quotients              | axiom                              | theorem                            | theorem                   |
| univalence              | theorem                                                               | refuted by proof irrelevance         | axiom, in the hott library         | theorem                            | theorem, from `iso`       |
| quotients               | higher inductive                                                      | primitive `Quot`                     | setoids                            | higher inductive                   | higher inductive          |
| higher inductive types  | path constructors of any dimension, in indexed and mutual families    | -                                    | -                                  | path constructors of any dimension | by interval constructors  |

## programs and proofs

|                    | tung                                                                                   | lean 4                                                               | rocq                                                        | agda `--cubical`                                                      | arend                                             |
| ------------------ | -------------------------------------------------------------------------------------- | -------------------------------------------------------------------- | ----------------------------------------------------------- | --------------------------------------------------------------------- | ------------------------------------------------- |
| automation         | none: proofs are terms                                                                 | tactics: `simp`, `omega`, `grind`                                    | tactics: ltac, ltac2                                        | holes and reflection                                                  | meta definitions                                  |
| unfinished work    | `sorry`                                                                                | `sorry`                                                              | `admit`, `Admitted`                                         | `?` holes, `postulate`                                                | `{?}` goals                                       |
| canonical classes? | no; two bizens for one type are rejected, but a local or passed dictionary standeth in | no; instances overlap by priority, and local or passed ones stand in | no for type classes; canonical structures give one per head | no; overlap is rejected unless allowed, but an instance may be passed | no; an instance may be passed or declared locally |
| effects            | an `effect` type and host bindings                                                     | `IO` monad                                                           | none; extracted code doth effects                           | `IO` through its backends                                             | -                                                 |
| running            | its own runner                                                                         | compiled to c                                                        | extracted to ocaml or haskell                               | compiled through ghc or js                                            | not run                                           |
| written in         | haskell                                                                                | lean and c++                                                         | ocaml                                                       | haskell                                                               | java                                              |
| editor             | vs code                                                                                | vs code                                                              | vsrocq, coqide, proof general                               | emacs, vs code                                                        | intellij idea                                     |

## where tung standeth

- tung's interval is cartesian, as redtt's and cooltt's are; agda's is de
  morgan.
- tung keepeth an inductive `=` beside its paths, so a proof may match on
  `reflect` as in lean or rocq, and still use univalence.
