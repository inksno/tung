-- lists at every universe use ordinary constructors and structural induction.
module Test.List (group) where

import Test.Harness (Test, expectEq)
import Test.Support
import Tung.Core
import Tung.Source (normaliseSourceExpression, sourceEnvironment)

group :: IO [Test]
group = do
  source <- exampleSource "list_family.tung"
  pure (tests source)

tests :: String -> [Test]
tests source =
  [ checked "one list family storeth values, types, and type constructors" $
      "let values:nat list ≔ "
        ++ values
        ++ "\n"
        ++ "let types:* list ≔ "
        ++ types
        ++ "\n"
        ++ "let constructors:[*; *] list ≔ "
        ++ constructors
        ++ "\n",
    same "supplied and inferred implicit list elements agree" "" values "zero ‥ @nat ((zero next) ‥ @nat (∅ @nat))",
    normalisesAll
      "append computeth at value and type levels"
      (extended "")
      [ ("(>{‥, zero, ∅}) · (>{‥, zero next, ∅})", values),
        ("(>{‥, nat, ∅}) · (>{‥, bool, ∅})", types)
      ],
    same "map computeth from the ordinary list eliminator" "" (values ++ " map next") ">{‥, zero next, (zero next) next, ∅}",
    same "map can turn type constructors into types" "" (constructors ++ " map {F:[*; *] ^ nat F}") ">{‥, nat list, nat, ∅}",
    same "fold replaceth constructors by its supplied methods" "" (values ++ " gather zero {_, rest ^ rest next}") "(zero next) next",
    expectEq "open append retaineth an induction neutral and a checked type" (Right True) $ do
      program <- extended openAppend
      result <- normaliseSourceExpression program "append_empty"
      infer (sourceEnvironment program) result >>= validate (sourceEnvironment program)
      identity <- normaliseSourceExpression program "{xs:nat list ^ xs}"
      pure (eraseLevels result /= eraseLevels identity),
    same "open append computeth after its list is substituted" openAppend (values ++ " append_empty") values,
    checked "append and map aliases convert inside family indices" $
      indexed
        ++ "let appended ≔ (>{‥, nat, ∅}) · (>{‥, bool, ∅}) "
        ++ "let mapped ≔ row map {A:* ^ A} "
        ++ "let first:appended tag ≔ witness "
        ++ "let second:mapped tag ≔ witness ",
    rejected "list indices preserve element order" "cannot unify nat with bool" (indexed ++ "let bad:(>{‥, bool, nat, ∅}) tag ≔ witness "),
    rejected "list indices preserve duplicate elements" "cannot unify bool with nat" (indexed ++ "let bad:(>{‥, nat, nat, bool, ∅}) tag ≔ witness "),
    rejected "a list cannot mix incompatible element types" "inconsistent universe constraints" "let bad ≔ >{‥, zero, nat, ∅} ",
    rejected "a list cannot put its universe inside itself" "inconsistent universe constraints" "let bad ≔ (let U ≔ * yield U ‥ @U (∅ @U)) "
  ]
  where
    extended suffix = compileAs "dependent_list.tung" (source ++ naturalSource ++ suffix)
    checked label suffix = accepts label (extended suffix >>= validateDefinitions)
    same label suffix = normalisesTo label (extended suffix)
    rejected label expected = rejectContaining label expected . extended

naturalSource, openAppend, indexed, values, types, constructors :: String
naturalSource =
  """
  type nat:* { zero: nat, next:[nat; nat] }
  type bool:* { no: bool, yes: bool }

  """
openAppend = "let append_empty:[xs:nat list; nat list] ≔ xs · (∅ @nat) "
indexed =
  """
  let row:* list ≔ >{‥, nat, bool, ∅}
  type tag:[* list; *] { witness:row tag }

  """
values = ">{‥, zero, zero next, ∅}"
types = ">{‥, nat, bool, ∅}"
constructors = ">{‥, list, {A:* ^ A}, ∅ @([*; *])}"
