-- host value types, literals, and pure host functions in the dependent path.
module Test.Literal (group) where

import Data.Map.Strict qualified as Map
import Test.Compile (compileProject, naturalModule)
import Test.Harness (Test, expectEq)
import Test.Support
import Tung.Core
import Tung.Source (SourceProgram, inferSourceExpression, sourceEnvironment, sourceGlobal)

group :: IO [Test]
group = do
  example <- fixtureSource "host_numbers.tung"
  library <- loadLibrary ["finite/one.tung", "type/option.tung", "logic/and.tung", "finite/two.tung"]
  pure (tests (compileWith (withModules (Map.toList naturalModule) library) "dependent_numbers.tung") example ++ numericIndexTests ++ subjectReductionTests)

numericIndexTests :: [Test]
numericIndexTests =
  normalisesAll
    "numeric constructor indices solve their implicit fields in both directions"
    (compiled "" >>= validateDefinitions)
    [("natural_value natural_read", "1"), ("positive_value positive_read", "2"), ("negative_value negative_read", "2")]
    : [ rejectContaining label "cannot unify" (compiled source)
      | (label, source) <-
          [ ("zero cannot inhabit a successor index", "let bad:0 natural_index ^ natural_case"),
            ("a positive constructor cannot inhabit a negative index", "let bad:-3 integer_index ^ positive_case")
          ]
      ]
    -- 2^64, which would read as `0` in a machine word.
    ++ [rejectContaining "a natural pattern doth not wrap" "at most 1000" (compiled "let bad:[ℕ; ℕ] ^ { 18446744073709551616 ^ 0, _ ^ 1 }")]
  where
    compiled = compileAs "dependent_numeric_index.tung" . (source ++)
    source =
      """
      type natural_index:[ℕ; *] { natural_case:[@n:ℕ; (n next) natural_index] }
      type integer_index:[ℤ; *] {
        positive_case:[@n:ℕ; (n nonnegative) integer_index],
        negative_case:[@n:ℕ; (n next_negative) integer_index]
      }
      let natural_value:2 natural_index ^ natural_case
      let positive_value:+2 integer_index ^ positive_case
      let negative_value:-3 integer_index ^ negative_case
      let natural_read:[@n:ℕ; (n next) natural_index; ℕ] ^ {_ ^ n}
      let positive_read:[@n:ℕ; (n nonnegative) integer_index; ℕ] ^ {_ ^ n}
      let negative_read:[@n:ℕ; (n next_negative) integer_index; ℕ] ^ {_ ^ n}

      """

tests :: (String -> Either String SourceProgram) -> String -> [Test]
tests compiled example =
  [ computes "integer addition computeth during checking" "+2 + +2" "+4",
    computes "integer arithmetic composeth" "(+7 · +6) subtract +2" "+40",
    computes "division is euclidean for a negative divisor" "+7 divide_remainder -2" "-3 ⸴ +1",
    computes "division is euclidean for a negative dividend" "-7 divide_remainder +2" "-4 ⸴ +1",
    computes "division by zero giveth zero and the dividend" "+5 divide_remainder +0" "+0 ⸴ +5",
    computes "a comparison yieldeth yea for true" "+1 ⊑ +2" "yea",
    computes "a comparison yieldeth nay for false" "+2 ≍ +3" "nay",
    computes "integers convert to string" "+42 to_string" "'42'",
    computes "float addition computeth" "0.5 ⊕ 0.25" "0.75",
    computes "a float floor is an integer" "-2.5 ⌊" "-3 some",
    normalisesAll
      "non-finite floats have no integer floor"
      (extended "let divide_float:[float;float;float] ^ 'divide_float' foreign ")
      [("(" ++ number ++ " divide_float 0.0) ⌊", "(none:ℤ option)") | number <- ["1.0", "-1.0", "0.0"]],
    computes "string joineth" "'tu' join 'ng'" "'tung'",
    computes "string splitteth off its first scalar" "'tung' behead" "(`t ⸴ 'ung') some",
    computes "empty string hath no first scalar" "'' behead" "(none : (unicode ∧ string) option)",
    computes "a unicode scalar hath a natural code" "`a code" "97",
    computes "natural addition computeth" "2 ⊞ 3" "5",
    computes "natural subtraction stopth at zero" "2 ⊟ 3" "0",
    computes "a natural becometh an integer" "2 to_integer" "+2",
    computes "a negative integer is no natural" "-1 to_natural" "(none : ℕ option)",
    computes "an operation on a variable stayeth neutral" "{n:ℤ ^ n + +0}" "{n:ℤ ^ n + +0}",
    normalisesAll
      "a natural is 0 or succeedeth another, and recursion on it computeth"
      (extended "let double:[n: ℕ; ℕ] ^ match n { 0 ^ 0, m next ^ ((m double) next) next } let small:[ℕ; string] ^ { 2 ^ 'two', _ ^ 'other' } ")
      [("3 double", "6"), ("2 small", "'two'"), ("3 small", "'other'")],
    expectEq "the runner readeth a literal as its constructors" (Right (Right 0, "two")) $
      extended "let small:[ℕ; string] ^ { 2 ^ 'two', _ ^ 'other' } let write:[string; 𝟙 effect] ^ 'write' foreign let main:𝟙 effect ^ (1 next) small $ write "
        >>= (`runSimulated` []),
    accepts "a type may be chosen by an integer comparison" $
      extended "let six:(+0 by_cardinality) ^ 'six' ",
    rejectContaining "the comparison decideth the chosen type" "cannot unify" $
      extended "let wrong:(+0 by_cardinality) ^ +6 ",
    rejectContaining "a float literal is not an integer" "cannot unify" $
      extended "let wrong:ℤ ^ 1.5 ",
    rejectContaining "an unsigned literal is not an integer" "cannot unify" $
      extended "let wrong:ℤ ^ 1 ",
    rejectContaining "a comparison yieldeth library's 𝟚" "requireth a different type" $
      extended "type three:* { a: three, b: three, c: three } let bad:[float; float; three] ^ 'equal_float' foreign ",
    expectEq "the runner computeth pure host functions" (Right (Right 0, "5")) $
      extended "let write:[string; 𝟙 effect] ^ 'write' foreign let main:𝟙 effect ^ (+2 + +3) to_string $ write "
        >>= (`runSimulated` [])
  ]
  where
    extended = compiled . (example ++)
    computes label = normalisesTo label (compiled example)

subjectReductionTests :: [Test]
subjectReductionTests =
  [ expectEq "a comparison result retaineth its checked type" (Right (Global (SymbolId (SourceModule "finite/two.tung") "yea") [])) do
      program <- hostEncodingProgram
      comparison <- maybe (Left "missing comparison") Right (sourceGlobal program "compare")
      let one = Literal (SymbolId PrimitiveModule "ℤ") (IntegerValue 1)
          term = Apply Explicit (Apply Explicit (Global comparison []) one) one
      inferred <- infer (sourceEnvironment program) term
      preserve program inferred,
    accepts "nested option and product results retain their checked type" do
      program <- hostEncodingProgram
      inferred <- inferSourceExpression program "+7 divide +2"
      preserve program inferred,
    accepts "list results retain their checked type" do
      program <- hostEncodingProgram
      inferred <- inferSourceExpression program "'tu' scalars"
      preserve program inferred
  ]
  where
    preserve program inferred = do
      let environment = sourceEnvironment program
      normal <- normalise environment (inferredTerm inferred)
      validate environment inferred {inferredTerm = normal}
      pure normal

-- checking a host result's normal form must preserve the original judgement.
hostEncodingProgram :: Either String SourceProgram
hostEncodingProgram =
  compileProject
    RootModule
    """
    bring finite/two.tung
    bring type/option.tung
    bring logic/and.tung
    bring collection/list.tung
    let compare:[ℤ;ℤ;𝟚] ^ 'equal_integer' foreign
    let divide:[ℤ;ℤ;ℤ ∧ ℤ] ^ 'divide_remainder_integer' foreign
    let scalars:[string;unicode list] ^ 'string_to_list' foreign
    """
    ( Map.fromList
        [ ("finite/two.tung", "show type 𝟚:* { yea:𝟚, nay:𝟚 }"),
          ("type/option.tung", "show type option:[A:*;*] { none:A option, some:[A;A option] }"),
          ("logic/and.tung", "show type ∧:[A:*;B:*;*] { ⸴:[A;B;A ∧ B] }"),
          ("collection/list.tung", "show type list:[A:*;*] { empty:A list, ‥:[A;A list;A list] }")
        ]
    )
