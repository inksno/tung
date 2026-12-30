-- pattern matching and structural recursion compile to checked eliminators.
module Test.Match (group) where

import Data.Map.Strict qualified as Map
import Test.Harness (Test, expectEq)
import Test.Harness qualified as Harness
import Test.Support
import Tung.Source (SourceProgram)

group :: IO [Test]
group = do
  example <- fixtureSource "match.tung"
  pure (tests example ++ fixedIndexTests example ++ recursiveArityTests ++ repeatedScrutineeTests ++ etaTests)

tests :: String -> [Test]
tests example =
  [ computes "a case function selecteth its row" "yes not" "no",
    computes "';' rows share one result" "yes both no" "no",
    computes "';' alternatives each select the shared result" "no both yes" "no",
    computes "the first matching row winneth" "yes both yes" "yes",
    computes "recursion on a direct child computeth" (two ++ " plus " ++ two) four,
    computes "a fixed implicit input stayeth outside the recursion" "(>{‥, zero, zero, ∅}) length" two,
    computes "a changing input actth as an accumulator" "(>{‥, zero, zero next, ∅}) reverse_onto ∅" ">{‥, zero next, zero, ∅}",
    computes "a function input is passed to each recursive call" "(>{‥, zero, zero next, ∅}) map next" ">{‥, zero next, (zero next) next, ∅}",
    computes "several columns recurse together" (two ++ " equal " ++ two) "yes",
    computes "several columns and alternatives" (two ++ " equal zero") "no",
    -- a repeated bare name is a constructor pattern, not a lambda binder.
    normalisesTo "one row may repeat a constructor" (extended "type one:* { only:one } let pair:[one; one; bool] ^ {only, only ^ yes} ") "only pair only" "yes",
    -- a local scrutinee is rebound at its refined type in each row.
    accepts "a branch seeth a local scrutinee at its refined index" $
      extended "let keep:[@A:*; @n:nat; v:A vec n; A vec n] ^ match v { nil ^ v, _ ‥′ _ _ ^ v } ",
    rejectContaining "one row cannot bind a variable twice" "'x' is bound twice in one row" $
      extended "let first:[bool; bool; bool] ^ {x, x ^ x} ",
    normalisesTo "one bracket may repeat a constructor slot" (extended "type one:* { only:one } let pair:[only:one; only:one; bool] ^ yes ") "only pair only" "yes",
    rejectContaining "one bracket cannot bind a variable twice" "'x' is bound twice in one row" $
      extended "let first:[x:bool; x:bool; bool] ^ x ",
    computes "nested patterns select deeper constructors" (two ++ " at_least_two") "yes",
    computes "a wildcard row catcheth shallower values" "(zero next) at_least_two" "no",
    computes "recursion may pass a grandchild and a rebuilt child" ("(" ++ four ++ " next) fibonacci") ("(" ++ four ++ " next)"),
    computes "deep recursion keepeth an accumulator" "(>{‥, zero, zero, zero, ∅}) pairs zero" "zero next",
    expectEq "a match result type may depend on the matched value" (Right True) $
      compiled
        ( example
            ++ """
               let choice:[bool; *] ^ { yes ^ nat, no ^ bool }
               let pick:[b:bool; b choice] ^ match b { yes ^ zero, no ^ no }

               """
        )
        >>= \program -> sameNormalIn program "yes pick" "zero",
    normalisesTo "a case function argument waiteth for a later argument to fix its input" (extended "let apply_to:[@A:*; @B:*; f:[A; B]; a:A; B] ^ a f let answer ^ { yes ^ no, no ^ yes } apply_to yes ") "answer" "no",
    normalisesTo "a case function given to a function waiteth for a later argument too" (extended "let same:[@A:*; @B:*; f:[A; B]; A; B] ^ f let apply_to:[@A:*; @B:*; f:[A; B]; a:A; B] ^ a f let answer ^ ({ yes ^ no, no ^ yes } same) apply_to yes ") "answer" "no",
    -- a constructor's morphism in a category its result nameth is a hole
    -- until the result meeteth the goal; a class carrier is no motive.
    normalisesTo "a case function whose type is a hole waiteth for the goal" (extended (morphisms ++ "let negation: bool morphism bool @to ^ { yes ^ no, no ^ yes } morphism_of let answer ^ match negation { f morphism_of ^ yes f } ")) "answer" "no",
    accepts "an ascription whose expected type is a hole checketh its body against the annotation" $
      extended (morphisms ++ "let negation: bool morphism bool @to ^ ({ yes ^ no, no ^ yes }: [bool; bool]) morphism_of "),
    rejectContaining "a waiting case function is still checked against the goal" "cannot unify" $
      extended (morphisms ++ "let negation: bool morphism bool @to ^ { yes ^ zero, no ^ zero } morphism_of "),
    accepts "a computed scrutinee is replaced in the goal by each row's constructor" $
      compiled
        ( example
            ++ """
               let constant:[b:bool; bool] ^ match b { yes ^ no, no ^ no }
               let law:[b:bool; (b not $ constant) = no] ^ match b not { yes ^ =1, no ^ =1 }

               """
        ),
    expectEq "recursion may pass through a function field" (Right True) $
      compiled
        ( example
            ++ """
               type tree:* { leaf: tree, node: [[nat; tree]; tree] }
               let height:[t: tree; n: nat; nat] ^ match t { leaf ^ zero, branch node ^ ((n branch) height n) next }

               """
        )
        >>= \program -> sameNormalIn program "({_ ^ leaf} node) height zero" "zero next",
    normalisesAll
      "indexed branches refine another input before checking its body"
      ( compiled
          """
          type tag:[A:*; *] { integer:ℤ tag, textual:string tag }
          let +:[ℤ; ℤ; ℤ] ^ 'add_integer' foreign
          let choose:[@A:*; label:A tag; x:A; A] ^ match label {
            integer ^ x + +1,
            textual ^ x
          }
          """
      )
      [("integer choose +1", "+2"), ("textual choose 'word'", "'word'")],
    rejectContaining "a family must occur strictly positively" "strictly positive" $
      extended "type bad:* { make:[[bad; nat]; bad] } ",
    rejectContaining "a missing constructor is reported" "missing no" $
      extended "let bad:[bool; bool] ^ { yes ^ no } ",
    rejectContaining "recursion on the matched value is rejected" "must pass a direct child" $
      extended "let loop:[x:nat; nat] ^ match x { zero ^ zero, n next ^ (n next) loop } ",
    rejectContaining "recursion on a rebuilt matched value is rejected" "must pass a direct child" $
      extended "let loop:[nat; nat] ^ { zero ^ zero, zero next ^ zero, (n next) next ^ ((n next) next) loop } ",
    rejectContaining "a recursive definition needs an annotation" "needs a type annotation" $
      extended "let loop ^ loop ",
    rejectContaining "a recursive name is not a value" "must only be called" $
      extended "let bad:[x:nat; [nat; nat]] ^ match x { zero ^ {y ^ y}, n next ^ bad } ",
    rejectContaining "constructor patterns need every explicit field" "needs 1 explicit arguments" $
      extended "let bad:[nat; bool] ^ { next ^ yes, zero ^ no } ",
    rejectContaining "a constructor pattern matcheth a value of an inductive type" "a constructor pattern requireth a value of an inductive type" $
      extended "let bad:[x:*; nat] ^ match x { zero ^ zero } ",
    rejectContaining "a pattern application nameth a constructor" "a pattern application must name a constructor" $
      extended "let bad:[x:nat; nat] ^ match x { (a b) next ^ zero, zero ^ zero } ",
    rejectContaining "a constructor function needs an annotation" "needs a type annotation" $
      extended "let bad ^ { no ^ yes, yes ^ no } ",
    normalisesTo "a constructor index keepeth the constructors that fit it" (extended (tags ++ "let marked:[yes tag; bool] ^ { mark ^ yes } ")) "mark marked" "yes",
    accepts "an index no constructor fits maketh an empty match" $
      extended "type tag:[bool; *] { mark:yes tag } let none:[no tag; bool] ^ {} ",
    rejectContaining "a row for a constructor that cannot fit is redundant" "case 2 is redundant" $
      extended (tags ++ "let bad:[yes tag; bool] ^ { mark ^ yes, other ^ no } "),
    rejectContaining "an index computed by a function cannot be matched" "a variable or a constructor applied to variables" $
      extended (tags ++ "let bad:[b:bool; (b not) tag; bool] ^ { mark ^ yes, other ^ no } "),
    rejectContaining "an index a parameter also useth needeth axiom K" "axiom K" $
      compiled "let k:[@A:*; @a:A; p:a = a; p = =1] ^ match p { =1 ^ =1 } "
  ]
  where
    extended = compiled . (example ++)
    morphisms = "let to:[A:*; B:*; *] ^ [A; B] class kept:[➝:[*; *; *]; *] { keep:[@A:*; A ➝ A] } bizen: to kept { a keep ^ a } type morphism:[@➝:[*; *; *]; @kept:➝ kept; A:*; B:*; *] { morphism_of:[A ➝ B; A morphism B @➝] } "
    tags = "type tag:[bool; *] { mark:yes tag, other:no tag } "
    two = "((zero next) next)"
    four = "((((zero next) next) next) next)"
    base = compiled example
    computes label expression expected = expectEq label (Right True) do
      program <- base
      sameNormalIn program expression expected

fixedIndexTests :: String -> [Test]
fixedIndexTests example =
  expectEq
    "fixed indices refine fields, their dependent tails, and whole inputs"
    (Right (replicate 12 True))
    ( do
        program <- compiled (vector ++ definitions ++ dependentFields ++ dependentIndices ++ diagonal ++ "let impossible:[0 diagonal 1; ℕ] ^ {} ")
        literalResults <-
          traverse
            (uncurry (sameNormalIn program))
            [ (pair ++ " predecessor", "1"),
              (pair ++ " tail", "0 cons @ℤ +7 (nil @ℤ)"),
              (pair ++ " second", "+7"),
              (pair ++ " keep", pair),
              (pair ++ " known_input =1", "1"),
              (pair ++ " forced_tail", "0 cons @ℤ +7 (nil @ℤ)"),
              ("0 shifted_tail " ++ pair, "0 cons @ℤ +7 (nil @ℤ)"),
              ("(yes pack 0) extract", "0"),
              ("0 pick (0 first) (1 indexed_pack (0 first))", "0 first"),
              (pair ++ " high (0 cons @* ℕ (nil @*))", "1")
            ]
        custom <- compiled example
        customResults <-
          traverse
            (uncurry (sameNormalIn custom))
            [ (customPair ++ " predecessor_two", "zero next"),
              (customPair ++ " tail_two", "zero ‥′ @nat (zero next) (nil @nat)")
            ]
        pure (literalResults ++ customResults)
    )
    : ( do
          actual <- Harness.evaluateSource ("bring equal.tung " ++ vector ++ definitions ++ "yield " ++ pair ++ " second") Map.empty
          expectEq "the runner computeth fixed-index constructor fields" "eval ok: +7" actual
      )
    : [ rejectContaining label reason (compiled (vector ++ source))
      | (label, reason, source) <-
          [ ("a fixed index still needeth every possible constructor", "not exhaustive", "let bad:[ℤ vec 2; ℤ] ^ {}"),
            ("a fixed index maketh the empty constructor redundant", "case 1 is redundant", "let bad:[ℤ vec 2; ℤ] ^ { nil ^ +0, _ cons _ _ ^ +1 }"),
            ("a refined tail cannot inhabit the wrong index", "cannot unify", "let bad:[ℤ vec 2; ℤ vec 1] ^ { _ cons _ _ ^ nil }"),
            ("one field cannot satisfy incompatible constructor indices", "case 1 is redundant", diagonal ++ "let bad:[0 diagonal 1; ℕ] ^ { _ same ^ 0 }"),
            ("a computed constructor index stayeth undecidable", "matching cannot decide", "let back:[ℕ; ℕ] ^ { 0 ^ 0, n next ^ n } type stuck:[ℕ; *] { pack:[n:ℕ; (n back) stuck] } let bad:[0 stuck; ℕ] ^ { n pack ^ n }"),
            ("written index variables must remain distinct", "variables in the indices of an indexed family to be distinct", diagonal ++ "let bad:[n:ℕ; n diagonal n; ℕ] ^ { _ same ^ n }"),
            ("refining an early field preserveth the later field's type", "cannot unify", dependentFields ++ "let bad:[(yes make 0) witness; bool] ^ { _ pack x ^ x }")
          ]
      ]
  where
    vector = "type vec:[A:*; [ℕ; *]] { nil:A vec 0, cons:[n:ℕ; head:A; tail:A vec n; A vec (n next)] } "
    diagonal = "type diagonal:[ℕ; ℕ; *] { same:[n:ℕ; n diagonal n] } "
    pair = "(1 cons @ℤ +3 (0 cons @ℤ +7 (nil @ℤ)))"
    customPair = "((zero next) ‥′ @nat zero (zero ‥′ @nat (zero next) (nil @nat)))"
    definitions =
      """
      let predecessor:[@A:*; v:A vec 2; ℕ] ^ match v { n cons _ _ ^ n }
      let tail:[@A:*; v:A vec 2; A vec 1] ^ match v {
        n cons _ t ^ (let known:n = 1 ^ =1 yield t)
      }
      let second:[@A:*; A vec 2; A] ^ { _ cons _ (_ cons x nil) ^ x }
      let keep:[@A:*; v:A vec 2; A vec 2] ^ match v { _ cons _ _ ^ v }
      let known_input:[@A:*; v:A vec 2; known:(v predecessor) = 1; ℕ] ^ match v {
        _ cons _ _ ^ match known { =1 ^ 1 }
      }
      let forced_tail:[@A:*; A vec 2; A vec 1] ^ { 1 cons _ t ^ t }
      let shifted_tail:[@A:*; k:ℕ; v:A vec ((k next) next); A vec (k next)] ^ match v {
        n cons _ t ^ (let known:n = (k next) ^ =1 yield t)
      }
      let high:[@A:*; v:A vec 2; p:* vec (v predecessor); ℕ] ^ match v { _ cons _ _ ^ 1 }

      """
    dependentFields =
      """
      type bool:* { no:bool, yes:bool }
      let choice:[bool; *] ^ { yes ^ ℕ, no ^ bool }
      type dependent:* { make:[b:bool; x:b choice; dependent] }
      type witness:[dependent; *] { pack:[b:bool; x:b choice; (b make x) witness] }
      let extract:[(yes make 0) witness; ℕ] ^ { b pack x ^ x }

      """
    dependentIndices =
      """
      type fin:[ℕ; *] { first:[n:ℕ; (n next) fin] }
      type indexed_witness:[n:ℕ; n fin; *] { indexed_pack:[k:ℕ; p:k fin; k indexed_witness p] }
      let pick:[n:ℕ; q:(n next) fin; v:(n next) indexed_witness q; (n next) fin] ^ match v {
        k indexed_pack p ^ q
      }

      """

recursiveArityTests :: [Test]
recursiveArityTests =
  [ rejectContaining "recursive matches validate written columns" reason $
      compiled ("type nat:* { zero:nat, next:[nat; nat] } let count:[x:nat; nat] ^ match x { " ++ rows ++ " }")
  | (reason, rows) <-
      [ ("one pattern per scrutinee", "zero, _ ^ zero, n next, _ ^ n count"),
        ("every case must have the same number of patterns", "zero ^ zero, n next, _ ^ n count")
      ]
  ]

repeatedScrutineeTests :: [Test]
repeatedScrutineeTests =
  expectEq
    "repeated inputs share patterns, aliases, and recursive descendants"
    (Right (replicate 8 True))
    ( do
        program <- compiled (natural ++ definitions)
        traverse
          (uncurry (sameNormalIn program))
          [ (two ++ " pick", one),
            (two ++ " whole", two),
            (two ++ " count", two),
            (four ++ " deep", two),
            (two ++ " accumulate " ++ one, "(" ++ two ++ " next)"),
            ("(" ++ one ++ " wrap @zero) extract", one),
            ("+0 literal", "+1"),
            ("+1 literal", "+2")
          ]
    )
    : [ rejectContaining label reason (compiled (natural ++ source))
      | (label, reason, source) <-
          [ ("inconsistent repeated patterns keep their written row identity", "case 1 is redundant", "let bad:[x:nat;nat] ^ match x,x { zero,_ next ^zero, zero,zero ^zero, n next,m next ^m }"),
            ("recursive inconsistent patterns keep their written row identity", "case 1 is redundant", "let bad:[x:nat;nat] ^ match x,x { zero,_ next ^zero, zero,zero ^zero, n next,m next ^m bad }"),
            ("repeated inputs still bind each row name once", "'n' is bound twice", "let bad:[x:nat;nat] ^ match x,x { zero,zero ^zero, n next,n next ^n bad }"),
            ("every repeated constructor pattern is validated before intersection", "needs 1 explicit arguments", "let bad:[x:nat;nat] ^ match x,x { zero,zero ^zero, n next,next ^n bad }")
          ]
      ]
  where
    one = "(zero next)"
    two = "(" ++ one ++ " next)"
    four = "((" ++ two ++ " next) next)"
    natural = "type nat:* { zero:nat, next:[nat; nat] } "
    definitions =
      """
      let pick:[x:nat; nat] ^ match x,x {
        zero,zero ^ zero,
        n next,m next ^ m
      }
      let whole:[x:nat; nat] ^ match x,x {
        zero,_ ^ zero,
        _ next,value ^ value
      }
      let count:[x:nat; nat] ^ match x,x {
        _,zero ^ zero,
        n next,m next ^ (m count) next
      }
      let deep:[x:nat; nat] ^ match x,x {
        zero,_ ^ zero,
        zero next,_ ^ zero,
        (n next) next,(m next) next ^ (m deep) next
      }
      let accumulate:[x:nat; y:nat; nat] ^ match y,x,x {
        _,zero,zero ^ y,
        z,n next,m next ^ (m accumulate z) next
      }
      type box:* { wrap:[@hidden:nat; value:nat; box] }
      let extract:[x:box; nat] ^ match x,x { a wrap,b wrap @h ^ b }
      let literal:[x:ℤ; ℤ] ^ match x,x {
        +0,_ ^ +1,
        _,+1 ^ +2,
        _,_ ^ +3
      }
      """

compiled :: String -> Either String SourceProgram
compiled = compileWithEquality "dependent_match.tung"

-- a family with one constructor, no indices, and no recursive field hath η:
-- a value equaleth its constructor applied to its fields, and a match on an
-- unknown value reduceth through them. other families keep their neutrals.
etaTests :: [Test]
etaTests =
  [ accepts "a pair equaleth its fields, and a match on an unknown pair reduceth" $
      compileAs "eta.tung" (families ++ "let eta: [@A: *; @B: *; p: A ∧ B; p = ((p first) ⸴ (p second))] ^ =1 let swap: [@A: *; @B: *; A ∧ B; B ∧ A] ^ {a ⸴ b ^ b ⸴ a} let swap_swap: [@A: *; @B: *; p: A ∧ B; ((p swap) swap) = p] ^ =1 let unit: [a: one; a = only] ^ =1 "),
    -- without fields, any two values are equal; only their types tell so.
    accepts "any two values of a fieldless family are equal" $
      compileAs "eta.tung" (families ++ "let units: [a: one; b: one; a = b] ^ =1 let under: [f: [two; one]; g: [two; one]; b: two; (b f) = (b g)] ^ =1 "),
    -- the kernel meeteth an application of another head by η, not by its
    -- spine.
    accepts "an applied pair equaleth its fields on either side" $
      compileAs "eta.tung" (families ++ "let applied: [@A: *; @B: *; @C: *; f: [C; A ∧ B]; c: C; (c f) = (((c f) first) ⸴ ((c f) second))] ^ =1 let back: [@A: *; @B: *; @C: *; f: [C; A ∧ B]; c: C; (((c f) first) ⸴ ((c f) second)) = (c f)] ^ =1 "),
    rejectContaining "a pair is not determined by its type" "cannot unify" $
      compileAs "eta.tung" (families ++ "let bad: [p: one ∧ two; q: one ∧ two; p = q] ^ =1 "),
    rejectContaining "an applied pair is not its fields swapped" "cannot unify" $
      compileAs "eta.tung" (families ++ "let bad: [f: [one; two ∧ two]; c: one; (c f) = (((c f) second) ⸴ ((c f) first))] ^ =1 "),
    rejectContaining "a family of two constructors hath no η" "cannot unify" $
      compileAs "eta.tung" (families ++ "let bad: [a: two; a = yea] ^ =1 "),
    rejectContaining "a recursive family hath no η" "cannot unify" $
      compileAs "eta.tung" (families ++ "let bad: [s: stream; s = ((match s { a more _ ^ a }) more s)] ^ =1 "),
    rejectContaining "an indexed family hath no η" "cannot unify" $
      compileAs "eta.tung" (families ++ "let bad: [v: yea vec; v = nil] ^ =1 ")
  ]
  where
    families =
      """
      type =: [@A: *; x: A; A; *] { =1: x = x }
      type ∧: [A: *; B: *; *] { ⸴: [A; B; A ∧ B] }
      type one: * { only: one }
      type two: * { yea: two, nay: two }
      type stream: * { more: [two; stream; stream] }
      type vec: [two; *] { nil: yea vec, cons: [two; nay vec] }
      let first: [@A: *; @B: *; a ⸴ _: A ∧ B; A] ^ a
      let second: [@A: *; @B: *; _ ⸴ b: A ∧ B; B] ^ b

      """
