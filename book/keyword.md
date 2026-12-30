# keywords and common names

each keyword, each primitive the compiler knoweth, and the library names that
programs use most. words come first in alphabetical order, then symbols in
unicode order. a name defined in a file below `library/` needeth a `bring` of
that file or of `often.tung`, which re-publisheth most of them.

| word                        | defined in                                | meaning                                                                                        |
| --------------------------- | ----------------------------------------- | ---------------------------------------------------------------------------------------------- |
| `aft`                       | `finite/three.tung`                       | `compare`'s outcome when the first value is above the second.                                  |
| `applicative`               | `class/functor/applicative.tung`          | a functor with `unit` and `apply`.                                                             |
| `apply`                     | `class/functor/applicative.tung`          | apply functions inside a functor to values inside it.                                          |
| `axiom`                     | syntax                                    | state a named assumption without a proof; checking listeth it.                                 |
| `behead_string`             | `_foreign.tung`                           | split a string into its first scalar and the rest, or none when it is empty.                   |
| `bifunctor`                 | `class/functor/bifunctor.tung`            | a type maker of two types whose values `bimap` changeth.                                       |
| `bimap`                     | `class/functor/bifunctor.tung`            | change both sides of a pair or a sum.                                                          |
| `bind`                      | `class/functor/monad.tung`                | `a bind f` runneth `f` on the result of `a`.                                                   |
| `bizen`                     | syntax                                    | give a class's members for a type, a row each: `bizen: ℤ hath_zero { zero ^ +0 }`.             |
| `boole`                     | `order/boole.tung`                        | a boolean algebra: a distributive lattice with a complement `∁`.                               |
| `branch`                    | `control.tung`                            | pick and run one delayed branch.                                                               |
| `bring`                     | syntax                                    | import a module.                                                                               |
| `bundle`                    | syntax                                    | declare a type by its fields, read as `value.name`, with parents before the brace.             |
| `cancel`                    | `_foreign.tung`                           | stop a task.                                                                                   |
| `circle`                    | `homotopy/circle.tung`                    | the type of a point and a path from it to itself.                                              |
| `clamp`                     | `order/order_total_decidable.tung`        | keep a value within two bounds.                                                                |
| `class`                     | syntax                                    | declare a class: `class lattice: [A: *; *] A order { … }`, with parents before the brace.      |
| `coerce`                    | compiler                                  | `A coerce r s a` carrieth `a` along the type line `A` from `r` to `s`.                         |
| `coerce_≃`                  | compiler                                  | `A coerce_≃ r s` is coercion from `r` to `s`, as an equivalence.                               |
| `comatch`                   | syntax                                    | build a bundle's or a class's value by a row per field: `comatch { name ^ value }`.            |
| `coefficients`              | `number/ring_polynomial.tung`             | a polynomial written out, the constant first, as `+1 ‥ (+2 ‥ ∅)`.                              |
| `combination`               | `algebra/combination.tung`                | a value that is a multiple of one value and a multiple of another together.                    |
| `compare`                   | `order/order_total_decidable.tung`        | compare two values: `fore`, `mid`, or `aft`.                                                   |
| `complement`                | `order/complement.tung`                   | a bounded lattice whose every value hath a complement `∁`.                                     |
| `compose`                   | compiler                                  | `{i ^ sides} compose r s a` composeth `a` from `r` to `s`, keeping the sides on their faces.   |
| `cosine`                    | `class/elementary.tung`                   | the cosine.                                                                                    |
| `determinant`               | `algebra/linear/determinant.tung`         | the determinant of a square matrix.                                                            |
| `effect`                    | compiler                                  | the type of an action the runner performeth: `A effect` yieldeth an `A`.                       |
| `eigenvector`               | `algebra/linear/eigenvalue.tung`          | a column other than zero that a matrix only scaleth.                                           |
| `elementary`                | `class/elementary.tung`                   | a type with `exponent`, `logarithm`, `sine`, and `cosine`.                                     |
| `englue`                    | compiler                                  | build a value of a glue type from its base and sides.                                          |
| `equivalent`                | compiler                                  | build an equivalence `A ≃ B` from a function and proofs that its fibres are contractible.      |
| `euclidean`                 | `algebra/euclidean.tung`                  | a ring with euclidean division `%`.                                                            |
| `exponent`                  | `class/elementary.tung`                   | the exponential function.                                                                      |
| `fallback`                  | syntax                                    | in `bizen fallback:`, mark a default bizen. elsewhere it is an ordinary name.                  |
| `fast`                      | syntax                                    | declare an effect that may call itself without bound.                                          |
| `field`                     | `algebra/field.tung`                      | a division ring whose `·` commuteth.                                                           |
| `finite`                    | `finite/count.tung`                       | `A finite n` saith that `A` hath `n` values.                                                   |
| `flat`                      | `class/functor/monad.tung`                | flatten a value nested twice, `(A F) F`, to `A F`.                                             |
| `float`                     | compiler                                  | an IEEE double, as `0.5`.                                                                      |
| `fore`                      | `finite/three.tung`                       | `compare`'s outcome when the first value is below the second.                                  |
| `foreign`                   | syntax                                    | bind a let to the host function that a string key nameth.                                      |
| `fork`                      | `_foreign.tung`                           | start an effect as a task.                                                                     |
| `functor`                   | `class/functor.tung`                      | a type maker whose values `¨` changeth.                                                        |
| `fundamental`               | `algebra/linear/rank.tung`                | bases of the four subspaces of a matrix, whose image and rows share one rank.                  |
| `given_limit`               | `calculus/limit.tung`                     | `f given_limit l`: the values of the sequence `f` come as near to `l` as one asketh, and stay. |
| `glue`                      | compiler                                  | a type glued from equivalences on faces. it giveth univalence.                                 |
| `divisor_common_greatest`   | `number/natural_division.tung`            | the greatest number that divideth two numbers.                                                 |
| `have`                      | syntax                                    | share an input with every later declaration that nameth it, as `have R ring`.                  |
| `hath_%`                    | `algebra/hath_divide_remainder.tung`      | a type with `%`.                                                                               |
| `hath_+`                    | `algebra/hath_add.tung`                   | a type with `+`.                                                                               |
| `hath_-`                    | `algebra/hath_negate.tung`                | a type with negation `-`.                                                                      |
| `hath_/`                    | `algebra/hath_reciprocate.tung`           | a type with a reciprocal `/`.                                                                  |
| `hath_one`                  | `algebra/hath_one.tung`                   | a type with `one`.                                                                             |
| `hath_to`                   | `class/hath_to.tung`                      | a conversion from one type to another, used by `to`.                                           |
| `hath_zero`                 | `algebra/hath_zero.tung`                  | a type with `zero`.                                                                            |
| `hath_·`                    | `algebra/hath_multiply.tung`              | a type with `·`.                                                                               |
| `hath_÷`                    | `algebra/hath_divide.tung`                | a type with a division `÷` that is no reciprocal, as of floats.                                |
| `hath_∋`                    | `class/hath_contain.tung`                 | a container with membership `∋`.                                                               |
| `hath_≍`                    | `class/hath_equal_computed.tung`          | a type with boolean equality `≍`.                                                              |
| `hath_⊑`                    | `order/hath_order_computed.tung`          | a type with a boolean comparison `⊑`.                                                          |
| `hath_⊓`                    | `order/hath_meet.tung`                    | a type with `⊓`.                                                                               |
| `hath_⊔`                    | `order/hath_join.tung`                    | a type with `⊔`.                                                                               |
| `hath_⊤`                    | `order/hath_top.tung`                     | a type with `⊤`.                                                                               |
| `hath_⟂`                    | `order/hath_bottom.tung`                  | a type with `⟂`.                                                                               |
| `heyting`                   | `order/heyting.tung`                      | a bounded lattice with an implication `⇨`.                                                     |
| `heyting_complete`          | `order/heyting_complete.tung`             | a heyting algebra where every family hath a join `⨆` and a meet `⨅`.                           |
| `if`                        | `finite/two.tung`                         | `c if a b` is `a` when `c` is `yea`, and `b` otherwise.                                        |
| `initial`                   | `finite/zero.tung`                        | the function from `𝟘` into any type.                                                           |
| `injective`                 | `relation/function.tung`                  | a function that sendeth different values to different values.                                  |
| `inject₀`                   | `logic/or.tung`                           | the fore side of a sum `A ∨ B`.                                                                |
| `inject₁`                   | `logic/or.tung`                           | the hind side of a sum `A ∨ B`.                                                                |
| `is_action`                 | `algebra/action.tung`                     | a group moving the values of a type.                                                           |
| `is_subgroup`               | `algebra/subgroup.tung`                   | a part of a group that holdeth `one` and is closed under `·` and `/`.                          |
| `keep_fore`                 | `class/functor/applicative.tung`          | run two steps and keep the first result.                                                       |
| `keep_hind`                 | `class/functor/applicative.tung`          | run two steps and keep the other result.                                                       |
| `lattice`                   | `order/lattice.tung`                      | a partial order whose every two values have both bounds, `⊓` and `⊔`.                          |
| `lattice_bounded`           | `order/lattice_bounded.tung`              | a lattice with a least value `⟂` and a greatest value `⊤`.                                     |
| `lattice_complete`          | `order/lattice_complete.tung`             | a lattice where every family hath a join `⨆` and a meet `⨅`.                                   |
| `lattice_distributive`      | `order/lattice_distributive.tung`         | a lattice whose `⊓` and `⊔` distribute over each other.                                        |
| `least`                     | `order/fixed.tung`                        | the least fixed point of a monotone function on a complete lattice.                            |
| `let`                       | syntax                                    | declare a value, a function, or a type.                                                        |
| `lift₂`                     | `class/functor/applicative.tung`          | apply a function of two inputs inside an applicative.                                          |
| `lift₃`                     | `class/functor/applicative.tung`          | apply a function of three inputs inside an applicative.                                        |
| `list`                      | `collection/list.tung`                    | a finite list: `∅`, or `a ‥ rest`.                                                             |
| `logarithm`                 | `class/elementary.tung`                   | the natural logarithm.                                                                         |
| `match`                     | syntax                                    | match values against pattern rows.                                                             |
| `matrix`                    | `algebra/linear/matrix.tung`              | `R matrix m n` hath `m` rows and `n` columns of values of `R`.                                 |
| `mean`                      | `calculus/mean.tung`                      | a point within an interval where the derivative is the slope between the ends.                 |
| `mid`                       | `finite/three.tung`                       | `compare`'s outcome for equal values.                                                          |
| `module`                    | `algebra/module.tung`                     | an additive group that a ring scaleth by `∘`.                                                  |
| `monad`                     | `class/functor/monad.tung`                | an applicative with `flat`, so a step may hang on an earlier result.                           |
| `monad_bind`                | `class/functor/monad_bind.tung`           | a monad given by `unit` and `bind`, whose three laws give every other.                         |
| `monoid_+`                  | `algebra/monoid_add.tung`                 | a type with an associative `+` and its unit `zero`.                                            |
| `monoid_·`                  | `algebra/monoid_multiply.tung`            | a type with an associative `·` and its unit `one`.                                             |
| `monotone`                  | `order/monotone.tung`                     | a function that keepeth the order `≤`.                                                         |
| `nay`                       | `finite/two.tung`                         | false.                                                                                         |
| `next`                      | `number/natural.tung`                     | one more than a natural: `2 next` is `3`.                                                      |
| `none`                      | `type/option.tung`                        | no value.                                                                                      |
| `one`                       | `algebra/hath_one.tung`                   | the unit of `·`.                                                                               |
| `only`                      | `finite/one.tung`                         | the one value of `𝟙`.                                                                          |
| `option`                    | `type/option.tung`                        | a value or none: `a some` or `none`.                                                           |
| `order`                     | `order/order.tung`                        | a partial order: a `preorder` where two values at most each other are equal.                   |
| `order_decidable`           | `order/order_decidable.tung`              | a boolean order `⊑` with its laws.                                                             |
| `order_total_decidable`     | `order/order_total_decidable.tung`        | a partial order in which every two values compare.                                             |
| `out`                       | syntax                                    | in `B: * out`, mark a class input that search findeth. elsewhere it is an ordinary name.       |
| `path`                      | compiler                                  | `A path a b` is the type of paths from `a` to `b` along `A: [𝕀; *]`.                           |
| `polynomial`                | `number/ring_polynomial.tung`             | the ring of polynomials with coefficients in a commutative ring.                               |
| `prelattice`                | `order/prelattice.tung`                   | a preorder whose every two values have both bounds, `⊓` and `⊔`.                               |
| `preorder`                  | `order/preorder.tung`                     | a proposition `≤` that holdeth of each value and itself, and goeth through.                    |
| `presemilattice_lower`      | `order/presemilattice_lower.tung`         | a preorder whose every two values have a greatest lower bound `⊓`.                             |
| `presemilattice_upper`      | `order/presemilattice_upper.tung`         | a preorder whose every two values have a least upper bound `⊔`.                                |
| `prime`                     | `number/natural_division.tung`            | a number above `1` whose only divisors are `1` and itself.                                     |
| `random`                    | `_foreign.tung`                           | an effect giving a float from `0` up to, but not, `1`.                                         |
| `read`                      | `_foreign.tung`                           | read a line of input, or none once input endeth.                                               |
| `reciprocate`               | `algebra/linear/reciprocal.tung`          | the reciprocal of a square matrix whose determinant hath a reciprocal.                         |
| `recur`                     | syntax                                    | name the eliminator of a type.                                                                 |
| `ring`                      | `algebra/ring.tung`                       | a semiring with negation.                                                                      |
| `ring_division`             | `algebra/ring_division.tung`              | a ring in which every value but `zero` hath a reciprocal.                                      |
| `semilattice_lower`         | `order/semilattice_lower.tung`            | a partial order whose every two values have a greatest lower bound `⊓`.                        |
| `semilattice_lower_bounded` | `order/semilattice_lower_bounded.tung`    | a lower semilattice with a greatest value `⊤`.                                                 |
| `semilattice_upper`         | `order/semilattice_upper.tung`            | a partial order whose every two values have a least upper bound `⊔`.                           |
| `semilattice_upper_bounded` | `order/semilattice_upper_bounded.tung`    | an upper semilattice with a least value `⟂`.                                                   |
| `semiring`                  | `algebra/semiring.tung`                   | a type with `+`, `zero`, `·`, and `one`, where `·` distributeth over `+`.                      |
| `show`                      | syntax                                    | export a declaration.                                                                          |
| `sine`                      | `class/elementary.tung`                   | the sine.                                                                                      |
| `sleep`                     | `_foreign.tung`                           | wait a number of milliseconds.                                                                 |
| `some`                      | `type/option.tung`                        | `a some` holdeth the value `a`.                                                                |
| `sorry`                     | syntax                                    | stand in for an unfinished proof or value.                                                     |
| `string`                    | compiler                                  | text, as `'hello'`.                                                                            |
| `surjective`                | `relation/function.tung`                  | a function that reacheth every value.                                                          |
| `tangent`                   | `class/elementary.tung`                   | the tangent.                                                                                   |
| `task`                      | compiler                                  | `A task` is an effect running beside others, started by `fork`.                                |
| `terminal`                  | `finite/one.tung`                         | the function from any type into `𝟙`.                                                           |
| `then`                      | `class/functor/monad.tung`                | `a then b` runneth `a`, then `b`, and keepeth the result of `b`.                               |
| `to`                        | `class/hath_to.tung`                      | convert a value to the type after `@`: `n to @ℤ`.                                              |
| `transport`                 | compiler                                  | `A transport a` is `A coerce 0 1 a`.                                                           |
| `type`                      | syntax                                    | declare an inductive type and its constructors.                                                |
| `unglue`                    | compiler                                  | take a value of a glue type to its base.                                                       |
| `unicode`                   | compiler                                  | one unicode scalar, as `` `a ``.                                                               |
| `unit`                      | `class/functor/applicative.tung`          | a value inside an applicative, with no effect.                                                 |
| `void`                      | `class/functor.tung`                      | discard the values inside a functor.                                                           |
| `wait`                      | `_foreign.tung`                           | wait for a task's result, or none when it was cancelled.                                       |
| `wait_for`                  | `_foreign.tung`                           | wait for a task a number of milliseconds, or give none.                                        |
| `when`                      | `control.tung`                            | run an effect only when a truth value is `yea`.                                                |
| `when_not`                  | `control.tung`                            | run an effect only when a truth value is `nay`.                                                |
| `write`                     | `_foreign.tung`                           | write a string.                                                                                |
| `write_line`                | `effect.tung`                             | write a string and a new line.                                                                 |
| `yea`                       | `finite/two.tung`                         | true.                                                                                          |
| `yield`                     | syntax                                    | give the result of a local block.                                                              |
| `zero`                      | `algebra/hath_zero.tung`                  | the unit of `+`.                                                                               |
| `%`                         | `algebra/hath_divide_remainder.tung`      | `a % b` is the euclidean quotient and remainder of `a` by `b`, as a pair.                      |
| `@`                         | syntax                                    | mark an implicit input: `@ℤ` giveth one, and a bare `@` skippeth one, as in `f @ @ℤ`.          |
| `*`                         | compiler                                  | the type of types. `* @u` nameth its level.                                                    |
| `+`                         | `algebra/hath_add.tung`                   | add.                                                                                           |
| `-`                         | `algebra/hath_negate.tung`                | negate: `a -`.                                                                                 |
| `-+`                        | `algebra/hath_negate.tung`                | `a -+ b` is `b` less `a`.                                                                      |
| `+-`                        | `algebra/hath_negate.tung`                | `a +- b` is `a` less `b`.                                                                      |
| `·/`                        | `algebra/hath_reciprocate.tung`           | `a ·/ b` is `a` times the reciprocal of `b`.                                                   |
| `/`                         | `algebra/hath_reciprocate.tung`           | the reciprocal: `a /`.                                                                         |
| `/·`                        | `algebra/hath_reciprocate.tung`           | `a /· b` is `b` divided by `a`.                                                                |
| `<`                         | `number/natural.tung`, `number/real.tung` | the proposition that one number is below another.                                              |
| `=`                         | `equal.tung`                              | `a = b` is the type of proofs that `a` and `b` are equal.                                      |
| `¨`                         | `class/functor.tung`                      | `l ¨ f` changeth each value inside `l` by `f`.                                                 |
| `¬`                         | `equal.tung`                              | `A ¬` holdeth when `A` cannot.                                                                 |
| `·`                         | `algebra/hath_multiply.tung`              | multiply, or combine, as lists and strings join.                                               |
| `×`                         | `oid/category/limit/product.tung`         | the product of two objects of a category.                                                      |
| `÷`                         | `algebra/hath_divide.tung`                | divide where there is no reciprocal, as for floats.                                            |
| `‥`                         | `collection/list.tung`                    | put a value before a list: `a ‥ rest`.                                                         |
| `ℂ`                         | `number/complex_real.tung`                | the complex numbers over the real line.                                                        |
| `ℕ`                         | `number/natural.tung`                     | a natural number of any size, as `42`.                                                         |
| `ℤ`                         | compiler                                  | an integer of any size, as `+42` or `-7`.                                                      |
| `↑`                         | `algebra/power.tung`                      | `n ↑ a` is `a` to the power of `n`, so `10 ↑ 2` is `1024`.                                     |
| `→`                         | `oid/semigroupoid.tung`                   | `A → B` is the function type `[A; B]`, and in any category the morphisms from `A` to `B`.      |
| `→1`                        | `oid/category.tung`                       | the morphism that changeth nothing.                                                            |
| `→·`                        | `oid/semigroupoid.tung`                   | one morphism after another: `a (f →· g)` is `(a f) g`.                                         |
| `↠`                         | `relation/surjection.tung`                | a surjection: a function with a proof that it is surjective.                                   |
| `↣`                         | `relation/injection.tung`                 | an injection: a function with a proof that it is injective.                                    |
| `⇨`                         | `order/heyting.tung`                      | `a ⇨ b` is the greatest value whose `⊓` with `a` is at most `b`.                               |
| `∁`                         | `order/complement.tung`                   | the complement of a value.                                                                     |
| `∋`                         | `class/hath_contain.tung`                 | `c ∋ a` is whether `c` holdeth `a`.                                                            |
| `∏`                         | `finite/natural_below_product.tung`       | the product of a family over the numbers below a bound.                                        |
| `∣`                         | `number/natural_division.tung`            | `a ∣ b` holdeth when `a` divideth `b`.                                                         |
| `∅`                         | `collection/list.tung`                    | the list with nothing in it.                                                                   |
| `∧`                         | `logic/and.tung`                          | the pair type. its values are `a ⸴ b`.                                                         |
| `∨`                         | `logic/or.tung`                           | the sum type: `inject₀` or `inject₁`.                                                          |
| `∸`                         | `number/natural.tung`                     | subtraction of naturals that stoppeth at zero.                                                 |
| `≃`                         | compiler                                  | `A ≃ B` is an equivalence between two types.                                                   |
| `≍`                         | `class/hath_equal_computed.tung`          | boolean equality.                                                                              |
| `=1`                        | `equal.tung`                              | the proof that a value equaleth itself.                                                        |
| `=/`                        | `equal.tung`                              | turn an equality round: `p =/` proveth `b = a` when `p` proveth `a = b`.                       |
| `=·`                        | `equal.tung`                              | join two equalities: `p =· q` proveth `a = c` from `a = b` and `b = c`.                        |
| `=·/`                       | `equal.tung`                              | `p =·/ q` joineth `p` to `q` turned round.                                                     |
| `=/·`                       | `equal.tung`                              | `p =/· q` joineth `p` turned round to `q`.                                                     |
| `=¨`                        | `equal.tung`                              | put an equality through a function: `p =¨ f` proveth `(a f) = (b f)` when `p` proveth `a = b`. |
| `≠`                         | `equal.tung`                              | `a ≠ b` holdeth when `a = b` cannot.                                                           |
| `≤`                         | `order/preorder.tung`                     | the proposition that one value is at most another.                                             |
| `≤1`                        | `order/preorder.tung`                     | the proof that a value is at most itself.                                                      |
| `≤·`                        | `order/preorder.tung`                     | join two such proofs: `p ≤· q` proveth `a ≤ c` from `a ≤ b` and `b ≤ c`.                       |
| `≬`                         | `calculus/derivative.tung`                | `c ≬ a b` holdeth when `c` lieth from `a` to `b`.                                              |
| `≭`                         | `class/hath_equal_computed.tung`          | boolean inequality.                                                                            |
| `⊏`                         | `order/hath_order_computed.tung`          | boolean strictly below.                                                                        |
| `⊑`                         | `order/hath_order_computed.tung`          | boolean at most.                                                                               |
| `⊑_to_≤`                    | `order/order_computed_to_order.tung`      | a type whose `⊑` and `≤` agree.                                                                |
| `⊓`                         | `order/hath_meet.tung`                    | the lesser of two values, or what they share: their greatest lower bound.                      |
| `⊔`                         | `order/hath_join.tung`                    | the greater of two values, or what they make up: their least upper bound.                      |
| `⊤`                         | `order/hath_top.tung`                     | the greatest value.                                                                            |
| `⌈`                         | `algebra/hath_ceiling.tung`               | round up to an integer; a float giveth none when it is not finite.                             |
| `⌊`                         | `algebra/hath_floor.tung`                 | round down to an integer; a float giveth none when it is not finite.                           |
| `⟂`                         | `order/hath_bottom.tung`                  | the least value; the empty one of sets, bags, tables, and trees.                               |
| `⨅`                         | `order/lattice_complete.tung`             | the greatest lower bound of a family.                                                          |
| `⨆`                         | `order/lattice_complete.tung`             | the least upper bound of a family.                                                             |
| `⤖`                         | `relation/function.tung`                  | a function each way between two types, each undoing the other.                                 |
| `⸴`                         | `logic/and.tung`                          | build a pair: `a ⸴ b`.                                                                         |
| `𝕀`                         | compiler                                  | the interval from `0` to `1`. it is only the input of a function or a path.                    |
| `𝟘`                         | `finite/zero.tung`                        | the empty type.                                                                                |
| `𝟙`                         | `finite/one.tung`                         | the type with one value, `only`.                                                               |
| `𝟚`                         | `finite/two.tung`                         | the truth values `yea` and `nay`.                                                              |
| `𝟛`                         | `finite/three.tung`                       | `compare`'s outcomes `fore`, `mid`, and `aft`.                                                 |
