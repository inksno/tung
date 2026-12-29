-- source declarations exercise the same inductive kernel through elaboration.
module Test.Inductive (group) where

import Data.Map.Strict qualified as Map
import Test.Harness (Test, evalOkWith, expectEq)
import Test.Support
import Tung.Source (SourceProgram, inferSourceExpression)

group :: IO [Test]
group = do
  mutual <- fixtureSource "mutual.tung"
  nested <- fixtureSource "nested.tung"
  pure (tests ++ mutualTests mutual ++ nestedTests nested)

tests :: [Test]
tests =
  [ sameNormal "source natural induction computeth" naturalSource naturalFold "(zero next) next",
    accepts "polymorphic constructors accept ordinary and higher-universe elements" $
      compile
        ( naturalSource
            ++ listSource
            ++ """
               let lower:nat list ^ zero cons @nat (empty @nat)
               let higher:* list ^ * cons @* (empty @*)

               """
        )
        >>= validateDefinitions,
    sameNormal "source indexed induction preserveth the result index" (naturalSource ++ vectorSource) vectorFold vectorOne,
    sameNormal "a constructor index is unified with each constructor's index" (naturalSource ++ vectorSource ++ vectorHead) ("(" ++ vectorOne ++ ") head") "zero",
    accepts "same successors have same predecessors" $
      compile (naturalSource ++ identitySource ++ "let predecessor:[@a:nat; @b:nat; refl:(a next) hath_≍ @nat (b next); a hath_≍ @nat b] ^ refl "),
    accepts "zero is not a successor" $
      compile (naturalSource ++ identitySource ++ "type void:* {} let distinct:[zero hath_≍ @nat (zero next); void] ^ {} "),
    sameNormal "a field after a recursive child retaineth its original dependencies" (naturalSource ++ identitySource ++ vectorProofSource) vectorProofFold vectorProofOne,
    rejectContaining "an indexed constructor cannot inhabit another index" "cannot unify" $ do
      program <-
        compile
          ( naturalSource
              ++ """
                 type bool:* { no: bool, yes: bool }
                 type tag:[*; *] { natural_tag:nat tag }

                 """
          )
      inferSourceExpression program "(natural_tag:bool tag)",
    sameNormal "source identity transport computeth on reflexivity" (naturalSource ++ identitySource ++ transportSource) "transport" "{F:[nat; *] ^ {value:(zero F) ^ value}}",
    rejectContaining "only a type hath a recursor" "'origin' is not a type, so 'recur' cannot take it" $
      compile (naturalSource ++ "let origin ^ zero let bad ^ recur origin "),
    rejectContaining "a class hath no recursor" "'pointed' is read by its members, so 'recur' cannot take it" $
      compile "class pointed: [A: *; *] { point: A } let bad ^ recur pointed ",
    rejectContaining "a bundle hath no recursor" "'pair' is read by its members, so 'recur' cannot take it" $
      compile "bundle pair: [A: *; *] { fore: A, hind: A } let bad ^ recur pair ",
    rejectContaining "a transparent alias cannot hide negative source recursion" "strictly positive" $
      compile
        ( naturalSource
            ++ """
               let negative:[A:*; *] ^ [A; nat]
               type bad:* { make:[value:bad negative; bad] }

               """
        ),
    -- `A` is an index, so a match on `A tagged` is accepted.
    accepts "a header slot that a constructor changeth becometh an index" $
      compile (naturalSource ++ "type tagged:[A:*; *] { make:nat tagged } let probe:[@A:*; A tagged; nat] ^ { make ^ zero } "),
    rejectContaining "source constructor results must name their own family" "direct saturated family application" $
      compile (naturalSource ++ "type bad:* { make:nat } "),
    rejectContaining "local inductive declarations cannot enter a let block" "must be top-level" $
      compile "let outer ^ (let value ^ * type local:* {} yield value)",
    rejectContaining "a constructor requireth a written type" "expected a constructor, as name: type" $
      compile (naturalSource ++ "type tag:[nat; *] { missing } ")
  ]

mutualTests :: String -> [Test]
mutualTests example =
  expectEq
    "mutual eliminators compute sibling and function-field hypotheses"
    (Right (replicate 10 True))
    ( do
        basic <- compile (example ++ deep ++ "type unit: * { only: unit } let empty_record:[even;unit] ^ {_ ^ only} ")
        basicResults <- traverse (uncurry (sameNormalIn basic)) [("(" ++ evenTwo ++ ") count_even", "2"), ("(zero_even from_even) count_odd", "1"), ("(zero_even from_even) parent", "zero_even"), ("(((" ++ evenTwo ++ ") from_even) from_odd) deep", "2"), ("zero_even empty_record", "only")]
        parameterised <- compile parameterisedSource
        parameterisedResults <-
          traverse
            (uncurry (sameNormalIn parameterised))
            [ ("(+7 node {_ ^ empty}) probe", "1"),
              ("(* node @* {_ ^ empty}) probe", "1"),
              ("((+7 node {_ ^ empty}) link ((+8 node {_ ^ empty}) link empty)) length", "2")
            ]
        indexed <- compile indexedSource
        indexedResult <- sameNormalIn indexed "1 depth (0 to_one (0 to_two initial))" "2"
        reversed <- compile (unlines (reverse mutualDeclarations) ++ "let parent:[odd; even] ^ { e from_even ^ e } ")
        reversedResult <- sameNormalIn reversed "(zero_even from_even) parent" "zero_even"
        pure (basicResults ++ parameterisedResults ++ [indexedResult, reversedResult])
    )
    : evalOkWith "the runner dispatcheth mutual hypotheses across distinct index telescopes" (indexedSource ++ "yield 1 depth (0 to_one (0 to_two initial))") Map.empty "eval ok: 2"
    : evalOkWith "the runner followeth descendants across a mutual family" (example ++ deep ++ "yield (((" ++ evenTwo ++ ") from_even) from_odd) deep") Map.empty "eval ok: 2"
    : rejectContaining "an auxiliary unit result cannot justify a sibling call" "a recursive call must pass a direct child of the matched input" (compile (example ++ "type unit: * { only: unit } let bad:[even;unit] ^ { zero_even ^ only, o from_odd ^ o bad }"))
    : [ rejectContaining label reason (compile source)
      | (label, reason, source) <-
          [ ("a sibling family cannot occur negatively", "strictly positive", "type a:* { make:[[b; ℕ]; a] } type b:* { wrap:[a; b] }"),
            ("an alias cannot hide a negative sibling occurrence", "strictly positive", "let negative:[A:*; *] ^ [A; ℕ] type a:* { make:[b negative; a] } type b:* { wrap:[a; b] }"),
            ("cross-family recursive lets remain a declaration cycle", "declaration cycle", example ++ "let walk_even:[even; ℕ] ^ { zero_even ^ 0, o from_odd ^ o walk_odd } let walk_odd:[odd; ℕ] ^ { e from_even ^ e walk_even }"),
            ("a sibling child cannot be passed to the same recursive function", "direct child", example ++ "let bad:[even; ℕ] ^ { zero_even ^ 0, o from_odd ^ o bad }"),
            ("quantified inputs cannot turn a sibling hypothesis into recursion", "direct child", example ++ "let bad:[v:even; change:[ℕ; ℕ]; ℕ] ^ match v { zero_even ^ 0, o from_odd ^ o bad change }")
          ]
      ]
  where
    evenTwo = "(zero_even from_even) from_odd"
    deep = "let deep:[even; ℕ] ^ { zero_even ^ 0, (e from_even) from_odd ^ (e deep) next } "
    mutualDeclarations = ["type even:* { zero_even:even, from_odd:[odd; even] }", "type odd:* { from_even:[even; odd] }"]
    parameterisedSource =
      """
      type branch:[A:*; *] { node:[value:A; children:[ℕ; A forest]; A branch] }
      type forest:[A:*; *] { empty:A forest, link:[first:A branch; leftover:A forest; A forest] }
      let probe:[@A:*; A branch; ℕ] ^
        {_:A branch ^ ℕ} recur branch @A {_:A forest ^ ℕ}
          {value:A ^ {children:[ℕ; A forest] ^ {below:[ℕ; ℕ] ^ (0 below) next}}}
          0
          {first:A branch ^ {first_below:ℕ ^ {leftover:A forest ^ {leftover_below:ℕ ^ first_below}}}}
      let length:[@A:*; A forest; ℕ] ^ {
        empty ^ 0,
        _ link leftover ^ (leftover length) next
      }

      """
    indexedSource =
      """
      type one_index:[ℕ; *] { initial:0 one_index, to_one:[n:ℕ; p:n two_index n; (n next) one_index] }
      type two_index:[ℕ; ℕ; *] { to_two:[n:ℕ; p:n one_index; n two_index n] }
      let depth:[n:ℕ; n one_index; ℕ] ^
        {n:ℕ ^ {_:n one_index ^ ℕ}} recur one_index
          {n:ℕ ^ {m:ℕ ^ {_:n two_index m ^ ℕ}}}
          0
          {n:ℕ ^ {p:n two_index n ^ {below:ℕ ^ below next}}}
          {n:ℕ ^ {p:n one_index ^ {below:ℕ ^ below next}}}
          n

      """

nestedTests :: String -> [Test]
nestedTests example =
  [ normalisesAll "nested induction, patterns, and automatic descendants compute" (compile example) [("leaf count", "1"), ("fork count", "3"), ("fork first", "leaf"), ("fork children", "leaf ‥ @rose (leaf ‥ @rose (empty @rose))"), ("leaf height", "1"), ("fork height", "2")],
    evalOkWith "the runner executes the same nested induction rules" (example ++ "\nyield fork count") Map.empty "eval ok: 3",
    evalOkWith "the runner followeth children through ordinary containers" (example ++ "\nyield fork height") Map.empty "eval ok: 2",
    accepts "nested mutual root declarations retain ordinary list fields" $
      compile (listSource ++ "type a:* { make:[b list; a] } type b:* { wrap:[a; b] }"),
    accepts "container aliases expose nested occurrences" $
      compile (listSource ++ "let children:[A:*; *] ^ A list type rose:* { node:[rose children; rose] }"),
    sameNormal "automatic recursion may use the second container parameter" "type pair:[A:*; B:*; *] { both:[A; B; A pair B] } type tree:* { tip:tree, node:[ℕ pair tree; tree] } let depth:[tree;ℕ] ^ { tip ^ 0, (_ both t) node ^ (t depth) next }" "((0 both tip) node) depth" "1",
    normalisesAll
      "distinct nested specialisations sharing constructor identities compute"
      (compile (listSource ++ layered))
      [ ("((empty @(tree list)) node) count", "1"),
        ("(((((empty @(tree list)) node) cons @tree (empty @tree)) cons @(tree list) (empty @(tree list))) node) count", "2"),
        ("((empty @(tree list)) node) depth", "1"),
        ("(((((empty @(tree list)) node) cons @tree (empty @tree)) cons @(tree list) (empty @(tree list))) node) depth", "2")
      ],
    normalisesAll
      "shared parameters and higher universes survive nested restoration and recursion"
      ( compile
          ( listSource
              ++ """
                 type tree:[A:*; *] { tip:[A; A tree], node:[(A tree) list; A tree] }
                 let leaf:* tree ^ * tip @*
                 let sample:* tree ^ (leaf cons @(* tree) (empty @(* tree))) node @*
                 let keep:[@A:*; A tree; A tree] ^ {x ^ x}
                 let depth:[@A:*; A tree; ℕ] ^ {
                   _ tip ^ 0,
                   empty node ^ 1,
                   (first cons _) node ^ (first depth) next
                 }
                 """
          )
      )
      [("sample keep @*", "sample"), ("sample depth @*", "1")],
    sameNormal "positive container function fields retain pointwise induction" functions "(({_ ^ tip} hold @tree) node) count" "1"
  ]
    ++ [ rejectContaining label reason (compile source)
       | (label, reason, source) <-
           [ ("negative container parameters are not certified", "strictly positive", "type consumer:[A:*; *] { hold:[[A; ℕ]; A consumer] } type bad:* { make:[bad consumer; bad] }"),
             ("an abstract container cannot claim positivity", "direct saturated", "type bad:[f:[*; *]; *] { make:[(f bad) f; f bad] }"),
             ("nested recursive parameters cannot change", "uniform", listSource ++ "type bad:[A:*; *] { make:[(ℕ bad) list; A bad] }"),
             ("nested container arguments cannot use a constructor field", "constructor-local", "type container:[A:*; n:ℕ; *] { hold:[A; A container n] } type bad:* { make:[n:ℕ; bad container n; bad] }")
           ]
       ]
    ++ [ rejectContaining label "direct child of the matched input" (compile (example ++ source))
       | (label, source) <-
           [ ("nested evidence cannot justify the whole input", "let bad:[v:rose;ℕ] ^ match v { empty node ^ 0, (_ ‥ _) node ^ v bad }"),
             ("nested evidence cannot justify the reconstructed root", "let bad:[rose;ℕ] ^ { empty node ^ 0, (x ‥ leftover) node ^ ((x ‥ @rose leftover) node) bad }"),
             ("nested evidence cannot justify an unrelated input", "let bad:[v:rose;other:rose;ℕ] ^ match v { empty node ^ 0, (_ ‥ _) node ^ other bad other }"),
             ( "a generic list helper cannot inherit outer descendant evidence",
               """
               let bad:[rose;ℕ] ^ { xs node ^
                 (let sum:[rose list;ℕ] ^ {
                   empty ^ 0,
                   first ‥ leftover ^ (first bad) add (leftover sum)
                 } yield xs sum)
               }
               """
             )
           ]
       ]
  where
    functions =
      """
      type thunk:[A:*; *] { hold:[[ℕ; A]; A thunk] }
      type tree:* { tip:tree, node:[tree thunk; tree] }
      let count:[tree; ℕ] ^
        {_:tree ^ ℕ} recur tree {_:tree thunk ^ ℕ}
          0 {stored:tree thunk ^ {below:ℕ ^ below next}}
          {call:[ℕ; tree] ^ {below:[ℕ; ℕ] ^ 0 below}}

      """
    layered =
      """
      type tree:* { node:[(tree list) list; tree] }
      let depth:[tree;ℕ] ^ {
        empty node ^ 1,
        (empty cons _) node ^ 1,
        ((first cons _) cons _) node ^ (first depth) next
      }
      let count:[tree; ℕ] ^
        {_:tree ^ ℕ} recur tree
          {_: (tree list) list ^ ℕ} {_:tree list ^ ℕ}
          {xs:(tree list) list ^ {below:ℕ ^ below next}}
          0
          {first:tree list ^ {first_below:ℕ ^ {leftover:(tree list) list ^ {leftover_below:ℕ ^ first_below add leftover_below}}}}
          0
          {first:tree ^ {first_below:ℕ ^ {leftover:tree list ^ {leftover_below:ℕ ^ first_below add leftover_below}}}}
      let add:[n:ℕ; m:ℕ; ℕ] ^
        {_:ℕ ^ ℕ} recur ℕ m {_:ℕ ^ {below:ℕ ^ below next}} n

      """

naturalSource, listSource, vectorSource, vectorProofSource, identitySource, transportSource, vectorHead :: String
naturalSource = "type nat:* { zero: nat, next:[n:nat; nat] } "
listSource = "type list:[A:*; *] { empty: A list, cons:[head:A; tail:A list; A list] } "
vectorSource = "type vec:[A:*; [nat; *]] { nil:A vec zero, cons:[n:nat; head:A; tail:A vec n; A vec (n next)] } "
vectorProofSource = "type vec_proof:[A:*; [nat; *]] { nil:A vec_proof zero, cons:[n:nat; tail:A vec_proof n; proof:(n hath_≍ @nat n); A vec_proof (n next)] } "
identitySource = "type hath_≍:[@A:*; x:A; [A; *]] { refl:(x hath_≍ @A x) } "
vectorHead = "let head:[@A:*; @n:nat; v:A vec (n next); A] ^ match v { _ cons a _ ^ a } "
transportSource = "let transport:[F:[nat; *]; value:zero F; zero F] ^ {y:nat ^ {proof:(zero hath_≍ @nat y) ^ y F}} recur hath_≍ @nat @zero value zero (refl @nat @zero) "

naturalFold, vectorOne, vectorFold, vectorProofOne, vectorProofFold :: String
naturalFold = "{n:nat ^ nat} recur nat zero {n:nat ^ {ih:nat ^ ih next}} ((zero next) next)"
vectorOne = "zero cons @nat zero (nil @nat)"
vectorFold = "{n:nat ^ {value:(nat vec n) ^ nat vec n}} recur vec @nat (nil @nat) {n:nat ^ {head:nat ^ {tail:(nat vec n) ^ {ih:(nat vec n) ^ n cons @nat head ih}}}} (zero next) (" ++ vectorOne ++ ")"
vectorProofOne = "zero cons @nat (nil @nat) (refl @nat @zero)"
vectorProofFold = "{n:nat ^ {value:(nat vec_proof n) ^ nat vec_proof n}} recur vec_proof @nat (nil @nat) {n:nat ^ {tail:(nat vec_proof n) ^ {ih:(nat vec_proof n) ^ {proof:(n hath_≍ @nat n) ^ n cons @nat ih proof}}}} (zero next) (" ++ vectorProofOne ++ ")"

compile :: String -> Either String SourceProgram
compile = compileAs "inductive_example.tung"

sameNormal :: String -> String -> String -> String -> Test
sameNormal label source = normalisesTo label (compile source)
