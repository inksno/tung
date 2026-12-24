-- records: declarations, `comatch` values, and field projection.
module Test.Field (group) where

import Test.Harness (Test, expectEq)
import Test.Support

group :: IO [Test]
group = do
  example <- exampleSource "fields.tung"
  library <- loadLibrary ["finite/one.tung", "is.tung"]
  pure (tests library example)

tests :: Library -> String -> [Test]
tests library example =
  [ computes "a projection selecteth its field" "someone.name" "'tung'",
    computes "a value built from old fields" "older.eld" "+2",
    computes "projections chain leftward" "entry.who.eld" "+2",
    computes "a parameterised type projecteth at its argument" "pair.other" "+2",
    computes "a dependent field retaineth earlier fields" "entry.sure" "(reflect: 'x' = 'x')",
    computesSource
      "an implicit family parameter retaineth its plicity"
      """
      record wrapped: [@A: *; *] { value: A }
      let item: wrapped @ℤ ≔ comatch { value ^ +2 }
      let value: ℤ ≔ item.value
      """
      [("value", "+2")],
    computesSource
      "field names cannot capture generated accessor binders"
      """
      record holder: [field·value: *; *] {
        field·0: field·value,
        sure: field·0 = field·0
      }
      let item: ℤ holder ≔ comatch { field·0 ^ +3, sure ^ reflect }
      let value: ℤ ≔ item.field·0
      let sure: +3 = +3 ≔ item.sure
      """
      [("value", "+3"), ("sure", "(reflect: +3 = +3)")],
    computesSource
      "a dependent field may share a constructor's name"
      """
      type flag: * { yes: flag }
      record sample: * { yes: ℤ, sure: yes = yes }
      let item: sample ≔ comatch { yes ^ +4, sure ^ reflect }
      let value: ℤ ≔ item.yes
      let sure: +4 = +4 ≔ item.sure
      """
      [("value", "+4"), ("sure", "(reflect: +4 = +4)")],
    computesSource
      "a comatch taketh its fields in any order, and its written type may be anywhere"
      """
      record duo: [A, B: *; *] { first: A, other: B }
      let pair ≔ comatch ℤ duo string { other ^ 'b', first ^ +1 }
      let first ≔ pair.first
      let other ≔ (comatch ℤ duo string { first ^ +2, other ^ 'c' }).other
      """
      [("pair", "comatch ℤ duo string {first ^ +1, other ^ 'b'}"), ("first", "+1"), ("other", "'c'")],
    computesSource
      "an outer name in a field's value is not the field"
      """
      record box: * { value: ℤ }
      let value ≔ +5
      let item: box ≔ comatch { value ^ value }
      let inside ≔ item.value
      """
      [("inside", "+5")],
    computesSource
      "a row's inputs are patterns, `@` ones in the order of the field's type"
      """
      type pair: * { ⸴: [ℤ; ℤ; pair] }
      record maps: [A: *; *] {
        turn: [pair; pair],
        pick: [@B: *; a: A; @C: *; b: B; c: C; B],
        same: [@a: ℤ; a = a]
      }
      let item: ℤ maps ≔ comatch {
        (a ⸴ b) turn ^ b ⸴ a,
        _ pick @B @C b c ^ (b: B),
        same @a ^ (reflect: a = a)
      }
      let turned ≔ (+1 ⸴ +2) item.turn
      let picked ≔ +0 item.pick 'b' +3
      """
      [("turned", "+2 ⸴ +1"), ("picked", "'b'")],
    -- the goal nameth the record of a comatch that a lambda or a further
    -- application holdeth.
    accepts "a bare comatch learneth its record from the goal" $
      compiled
        """
        record box: [A: *; *] { value: A }
        type row: [A: *; *] { stop: A row, more: [A; A row; A row] }
        let map: [@F: [*; *]; @A, @B: *; a: A F; f: [A; B]; B F] ≔ sorry
        let two: (ℤ box) row ≔ comatch { value ^ +1 } more (comatch { value ^ +2 } more stop)
        let boxes: [l: ℤ row; (ℤ box) row] ≔ l map {a ^ comatch { value ^ a }}
        """,
    accepts "a record equaleth the comatch of its fields" $
      compiled
        """
        record duo: [A, B: *; *] { first: A, other: B }
        let eta: [@A, @B: *; p: A duo B; p = (comatch A duo B { first ^ p.first, other ^ p.other })] ≔ reflect
        """,
    accepts "a record may hold no field and may require a class" $
      compiled
        """
        class tag: [A: *; *] { value: A }
        record empty: * {}
        let nothing: empty ≔ comatch {}
        record tagged: [@: A tag; *] { sure: (value @A) = (value @A) }
        """,
    rejectContaining "a missing field cannot be projected" "hath no field 'height'" $
      extended "let bad ≔ someone.height ",
    rejectContaining "a type hath no fields, though its constructor nameth its input" "hath no field 'x'" $
      extended "type box: * { put: [x: ℤ; box] } let bad ≔ (+1 put).x ",
    rejectContaining "an accessor's hidden name cannot be written" "hath no field 'name'" $
      extended "let bad ≔ someone wight.name ",
    rejectContaining "a comatch lacketh no field" "the comatch lacketh field 'eld' of record 'wight'" $
      extended "let bad: wight ≔ comatch { name ^ 'a' } ",
    rejectContaining "a comatch hath no other field" "record 'wight' hath no field 'height'" $
      extended "let bad: wight ≔ comatch { name ^ 'a', eld ^ +1, height ^ +2 } ",
    rejectContaining "a comatch giveth each field once" "a comatch repeateth field 'eld'" $
      extended "let bad: wight ≔ comatch { name ^ 'a', eld ^ +1, eld ^ +2 } ",
    rejectContaining "a comatch's row is headed by its field" "expected a field, as name ^ value or a name ^ value" $
      extended "let bad: wight ≔ comatch { 'a' ^ 'a' } ",
    rejectContaining "a row taketh no more inputs than its field" "cannot unify [?; string] with string" $
      extended "let bad: wight ≔ comatch { a name ^ 'a', eld ^ +1 } ",
    rejectContaining "an `@` input is a name" "an `@` input of a row is a name" $
      extended "record box: * { get: [@a: ℤ; ℤ] } let bad: box ≔ comatch { get @(a b) ^ +1 } ",
    rejectContaining "a class's members are parted by commas" "expected ',' or '}' after a class member" $
      extended "class tag: [A: *; *] { a: A b: A } ",
    rejectContaining "a member hath no `let`" "expected a class member, as name: type, or '}'" $
      extended "class tag: [A: *; *] { let a: A } ",
    rejectContaining "a comatch checketh each field" "cannot unify" $
      extended "let bad: wight ≔ comatch { name ^ +1, eld ^ +1 } ",
    rejectContaining "a comatch needeth a type" "a comatch without a type needeth an expected type" $
      extended "let bad ≔ comatch { name ^ 'a', eld ^ +1 } ",
    rejectContaining "a comatch needeth a known type" "a comatch needeth a known record type" $
      extended "let keep: [@A: *; a: A; ℤ] ≔ +1 let bad ≔ (comatch { name ^ 'a' }) keep ",
    rejectContaining "a comatch buildeth only a record" "a comatch buildeth a record, and this type is not one" $
      extended "let bad: ℤ ≔ comatch { name ^ 'a' } ",
    rejectContaining "a record holdeth no value of its own type" "record 'loop' cannot hold a value of its own type; use a type" $
      extended "record loop: * { again: loop } ",
    rejectContaining "a record nameth each field once" "record 'twice' repeateth field 'a'" $
      extended "record twice: * { a: ℤ, a: ℤ } ",
    rejectContaining "a record hath no index" "a record's parameter is written name:type" $
      extended "record vector: [ℤ; *] { a: ℤ } ",
    normalisesTo
      "an importer projecteth and buildeth a shown record"
      (compileWith (withModules [("people.tung", "show record wight: * { name: string, eld: ℤ } ")] library) "importer.tung" "bring people.tung let someone: people~wight ≔ comatch wight { name ^ 'tung', eld ^ +1 } let name: string ≔ someone.name ")
      "name"
      "'tung'",
    expectEq "the runner projecteth fields" (Right (Right 0, "tung")) $
      compileWith library "dependent_fields.tung" (example ++ "bring finite/one.tung let write:[string; 𝟙 effect] ≔ 'write' foreign let main:𝟙 effect ≔ someone.name write ")
        >>= (`runSimulated` [])
  ]
  where
    extended = compiled . (example ++)
    compiled source = compileWith library "dependent_fields.tung" ("bring is.tung " ++ source)
    computes label = normalisesTo label (compiled example)
    computesSource label source = normalisesAll label (compiled source)
