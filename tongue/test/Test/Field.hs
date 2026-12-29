-- bundles: declarations, `comatch` values, and field projection.
module Test.Field (group) where

import Test.Harness (Test, expectEq)
import Test.Support

group :: IO [Test]
group = do
  example <- fixtureSource "fields.tung"
  library <- loadLibrary ["finite/one.tung", "equal.tung"]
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
      bundle wrapped: [@A: *; *] { value: A }
      let item: wrapped @ℤ ^ comatch { value ^ +2 }
      let value: ℤ ^ item.value
      """
      [("value", "+2")],
    computesSource
      "field names cannot capture generated accessor binders"
      """
      bundle holder: [field·value: *; *] {
        field·0: field·value,
        sure: field·0 = field·0
      }
      let item: ℤ holder ^ comatch { field·0 ^ +3, sure ^ reflect }
      let value: ℤ ^ item.field·0
      let sure: +3 = +3 ^ item.sure
      """
      [("value", "+3"), ("sure", "(reflect: +3 = +3)")],
    computesSource
      "a dependent field may share a constructor's name"
      """
      type flag: * { yes: flag }
      bundle sample: * { yes: ℤ, sure: yes = yes }
      let item: sample ^ comatch { yes ^ +4, sure ^ reflect }
      let value: ℤ ^ item.yes
      let sure: +4 = +4 ^ item.sure
      """
      [("value", "+4"), ("sure", "(reflect: +4 = +4)")],
    computesSource
      "a comatch taketh its fields in any order, and its written type may be anywhere"
      """
      bundle duo: [A, B: *; *] { first: A, other: B }
      let pair ^ comatch ℤ duo string { other ^ 'b', first ^ +1 }
      let first ^ pair.first
      let other ^ (comatch ℤ duo string { first ^ +2, other ^ 'c' }).other
      """
      [("pair", "comatch ℤ duo string {first ^ +1, other ^ 'b'}"), ("first", "+1"), ("other", "'c'")],
    computesSource
      "an outer name in a field's value is not the field"
      """
      bundle box: * { value: ℤ }
      let value ^ +5
      let item: box ^ comatch { value ^ value }
      let inside ^ item.value
      """
      [("inside", "+5")],
    computesSource
      "a row's inputs are patterns, `@` ones in the order of the field's type"
      """
      type pair: * { ⸴: [ℤ; ℤ; pair] }
      bundle maps: [A: *; *] {
        turn: [pair; pair],
        pick: [@B: *; a: A; @C: *; b: B; c: C; B],
        same: [@a: ℤ; a = a]
      }
      let item: ℤ maps ^ comatch {
        (a ⸴ b) turn ^ b ⸴ a,
        _ pick @B @C b c ^ (b: B),
        same @a ^ (reflect: a = a)
      }
      let turned ^ (+1 ⸴ +2) item.turn
      let picked ^ +0 item.pick 'b' +3
      """
      [("turned", "+2 ⸴ +1"), ("picked", "'b'")],
    -- the goal nameth the bundle of a comatch that a lambda or a further
    -- application holdeth.
    accepts "a bare comatch learneth its bundle from the goal" $
      compiled
        """
        bundle box: [A: *; *] { value: A }
        type row: [A: *; *] { stop: A row, more: [A; A row; A row] }
        let map: [@F: [*; *]; @A, @B: *; a: A F; f: [A; B]; B F] ^ sorry
        let two: (ℤ box) row ^ comatch { value ^ +1 } more (comatch { value ^ +2 } more stop)
        let boxes: [l: ℤ row; (ℤ box) row] ^ l map {a ^ comatch { value ^ a }}
        """,
    accepts "a bundle equaleth the comatch of its fields" $
      compiled
        """
        bundle duo: [A, B: *; *] { first: A, other: B }
        let eta: [@A, @B: *; p: A duo B; p = (comatch A duo B { first ^ p.first, other ^ p.other })] ^ reflect
        """,
    accepts "a bundle may hold no field and may require a class" $
      compiled
        """
        class tag: [A: *; *] { value: A }
        bundle empty: * {}
        let nothing: empty ^ comatch {}
        bundle tagged: [@: A tag; *] { sure: (value @A) = (value @A) }
        """,
    rejectContaining "a missing field cannot be projected" "hath no field 'height'" $
      extended "let bad ^ someone.height ",
    rejectContaining "a type hath no fields, though its constructor nameth its input" "hath no field 'x'" $
      extended "type box: * { put: [x: ℤ; box] } let bad ^ (+1 put).x ",
    rejectContaining "an accessor's hidden name cannot be written" "hath no field 'name'" $
      extended "let bad ^ someone wight.name ",
    rejectContaining "a comatch lacketh no field" "the comatch lacketh field 'eld' of bundle 'wight'" $
      extended "let bad: wight ^ comatch { name ^ 'a' } ",
    rejectContaining "a comatch hath no other field" "bundle 'wight' hath no field 'height'" $
      extended "let bad: wight ^ comatch { name ^ 'a', eld ^ +1, height ^ +2 } ",
    rejectContaining "a comatch giveth each field once" "a comatch repeateth field 'eld'" $
      extended "let bad: wight ^ comatch { name ^ 'a', eld ^ +1, eld ^ +2 } ",
    rejectContaining "a comatch's row is headed by its field" "expected a field, as name ^ value or a name ^ value" $
      extended "let bad: wight ^ comatch { 'a' ^ 'a' } ",
    rejectContaining "a row taketh no more inputs than its field" "cannot unify [?; string] with string" $
      extended "let bad: wight ^ comatch { a name ^ 'a', eld ^ +1 } ",
    rejectContaining "an `@` input is a name" "an `@` input of a row is a name" $
      extended "bundle box: * { get: [@a: ℤ; ℤ] } let bad: box ^ comatch { get @(a b) ^ +1 } ",
    rejectContaining "a class's members are parted by commas" "expected ',' or '}' after a class member" $
      extended "class tag: [A: *; *] { a: A b: A } ",
    rejectContaining "a comatch checketh each field" "cannot unify" $
      extended "let bad: wight ^ comatch { name ^ +1, eld ^ +1 } ",
    rejectContaining "a comatch needeth a type" "a comatch without a type needeth an expected type" $
      extended "let bad ^ comatch { name ^ 'a', eld ^ +1 } ",
    rejectContaining "a comatch needeth a known type" "a comatch needeth a known bundle or class type" $
      extended "let keep: [@A: *; a: A; ℤ] ^ +1 let bad ^ (comatch { name ^ 'a' }) keep ",
    rejectContaining "a comatch buildeth only a bundle or a class's value" "a comatch buildeth a bundle or a class's value, and this type is neither" $
      extended "let bad: ℤ ^ comatch { name ^ 'a' } ",
    rejectContaining "a bundle holdeth no value of its own type" "bundle 'loop' cannot hold a value of its own type; use a type" $
      extended "bundle loop: * { again: loop } ",
    rejectContaining "a bundle nameth each field once" "bundle 'twice' repeateth field 'a'" $
      extended "bundle twice: * { a: ℤ, a: ℤ } ",
    rejectContaining "a bundle hath no index" "a bundle's parameter is written name:type" $
      extended "bundle vector: [ℤ; *] { a: ℤ } ",
    computesSource
      "a bundle reacheth, giveth, and yieldeth its parents' fields"
      ( smith
          ++ """
             bundle master: * string smith { pupils: ℤ, first: craft = craft, other: wight }
             let whole: master ^ comatch { name ^ 'a', eld ^ +3, craft ^ 'c', same ^ reflect, _ keep ^ reflect, pupils ^ +2, first ^ reflect, other ^ someone }
             let greet: [w: wight; string] ^ w.name
             let greeted ^ (whole.wight) greet
             let through ^ whole.smith.eld
             let again ^ comatch master { smith ^ whole.smith, pupils ^ +5, first ^ reflect, other ^ someone }
             let passed ^ again.name
             let deep: string smith ^ comatch { wight ^ someone, craft ^ 'x', same ^ reflect, _ keep ^ reflect }
             let nested: [p: string smith; p.name = p.wight.name] ^ reflect
             let eta: [p: string smith; p = (comatch string smith { wight ^ p.wight, craft ^ p.craft, same ^ p.same, keep ^ p.keep })] ^ reflect
             """
      )
      [("greeted", "'a'"), ("through", "+3"), ("passed", "'a'"), ("deep.eld", "+1"), ("whole.smith.wight", "comatch wight {name ^ 'a', eld ^ +3}")],
    computesSource
      "a parent's argument keepeth the meaning its fields' names had before"
      """
      let it: * ^ ℤ
      bundle box: [A: *; *] { it: A }
      bundle pair: * it box { more: it = it, other: ℤ }
      let one: pair ^ comatch { it ^ +1, more ^ reflect, other ^ +2 }
      """
      [("one.it", "+1")],
    rejectContaining "a parent is a bundle" "a bundle's parent must apply a bundle, and 'ℤ' is none" $
      extended "bundle bad: * ℤ { a: ℤ } ",
    rejectContaining "a parent applieth a name" "a bundle's parent must apply a bundle" $
      extended "bundle bad: * [ℤ; ℤ] { a: ℤ } ",
    rejectContaining "a parent followeth each comma" "expected a bundle's parent, or '{' and its fields" $
      extended "bundle bad: * wight, { a: ℤ } ",
    rejectContaining "a bundle is no parent of its own" "bundle 'bad' cannot hold a value of its own type" $
      extended "bundle bad: * bad { a: ℤ } ",
    rejectContaining "a field doth not repeat a parent's" "the name 'eld' cometh twice among the parameters, parents, and fields" $
      extended "bundle bad: * wight { eld: ℤ } ",
    rejectContaining "a parent's field doth not repeat a parameter" "the name 'eld' cometh twice among the parameters, parents, and fields" $
      extended "bundle bad: [eld: *; *] wight { a: ℤ } ",
    rejectContaining "parents that overlap are not merged" "the name 'wight' cometh twice among the parameters, parents, and fields" $
      extended "bundle child: * wight { a: ℤ } bundle bad: * child, wight { b: ℤ } ",
    rejectContaining "a parent's lacking field is named with its bundle" "the comatch lacketh field 'name' of bundle 'wight'" $
      extended "bundle child: * wight { a: ℤ } let bad: child ^ comatch { eld ^ +1, a ^ +1 } ",
    rejectContaining "a parent is given whole or by its fields" "the comatch giveth 'wight' whole, so it cannot give its field 'eld' too" $
      extended "bundle child: * wight { a: ℤ } let bad: child ^ comatch { wight ^ someone, eld ^ +1, a ^ +1 } ",
    rejectContaining "a child is not its parent" "cannot unify" $
      extended "bundle child: * wight { a: ℤ } let bad: [c: child; wight] ^ c ",
    normalisesTo
      "an importer reacheth a parent's field of a module it bringeth not"
      (compileWith (withModules [("people.tung", "show bundle wight: * { name: string } "), ("work.tung", "bring people.tung show bundle smith: * wight { craft: string } ")] library) "importer.tung" "bring work.tung let someone: smith ^ comatch { name ^ 'tung', craft ^ 'c' } let name: string ^ someone.name ")
      "name"
      "'tung'",
    normalisesTo
      "an importer projecteth and buildeth a shown bundle"
      (compileWith (withModules [("people.tung", "show bundle wight: * { name: string, eld: ℤ } ")] library) "importer.tung" "bring people.tung let someone: people~wight ^ comatch wight { name ^ 'tung', eld ^ +1 } let name: string ^ someone.name ")
      "name"
      "'tung'",
    expectEq "the runner projecteth fields" (Right (Right 0, "tung")) $
      compileWith library "dependent_fields.tung" (example ++ "bring finite/one.tung let write:[string; 𝟙 effect] ^ 'write' foreign let main:𝟙 effect ^ someone.name write ")
        >>= (`runSimulated` [])
  ]
  where
    smith =
      """
      bundle wight: * { name: string, eld: ℤ }
      bundle smith: [A: *; *] wight { craft: A, same: name = name, keep: [name: ℤ; craft = craft] }
      let someone: wight ^ comatch { name ^ 'b', eld ^ +1 }

      """
    extended = compiled . (example ++)
    compiled source = compileWith library "dependent_fields.tung" ("bring equal.tung " ++ source)
    computes label = normalisesTo label (compiled example)
    computesSource label source = normalisesAll label (compiled source)
