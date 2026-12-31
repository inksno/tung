-- classes are dictionary families; bizens are found by instance search.
module Test.Class (group) where

import Data.Map.Strict qualified as Map
import Test.Compile (compileProject)
import Test.Harness (Test, expectEq)
import Test.Support
import Tung.Core
import Tung.Source (SourceProgram, sorryAssumptions, sourceDefinitions, typeOfName)

group :: IO [Test]
group = do
  example <- fixtureSource "classes.tung"
  pure (tests example ++ valueTests ++ selectionTests ++ constructionTests ++ morphismTests)

tests :: String -> [Test]
tests example =
  [ computes "a bizen supplieth a member" "yea ≍ nay" "nay",
    computes "a requirement passeth the caller's bizen" "yea ≭ nay" "yea",
    computes "a bizen solveth its own requirement" "(yea some) ≍ (nay some)" "nay",
    computes "nested requirements compute" "(yea some) ≍ (yea some)" "yea",
    computes "a direct bizen outranketh a parent path" "(yea some) map {x ^ x}" "yea some",
    normalisesTo "a parent cometh from a child requirement" (extended "let lifted:𝟚 option ^ yea lift {x ^ x} ") "lifted" "yea some",
    normalisesTo "a declaration may precede what it useth" (compiled ("let early:𝟚 ^ yea ≭ nay " ++ example)) "early" "yea",
    normalisesTo
      "a call of an imported function that requireth a class waiteth for the module's bizen"
      ( compileProject
          (SourceModule "main.tung")
          "bring named.tung let early:box ^ chosen type box:* { make:box } bizen:box named { name ^ make } "
          (Map.singleton "named.tung" "show class named:[A:*; *] { name:A } show let chosen:[@A:*; @:A named; A] ^ name ")
      )
      "early"
      "make",
    normalisesTo
      "a shown class, its laws and bizens cross modules"
      (compileProject (SourceModule "main.tung") "bring equal.tung let proof:(nay ≍ nay) = yea ^ nay ≍1 bring same.tung let hath_≍:𝟚 ^ nay ≍ nay " (Map.fromList [("same.tung", "bring equal.tung " ++ shown), ("equal.tung", equalitySource)]))
      "hath_≍"
      "yea",
    normalisesTo
      "a rejected candidate doth not affect a later bizen"
      ( compiled
          """
          type box:[A:*; *] { box_value:[A; A box] }
          class provided:[A:*; *] { get:A }
          bizen:(ℕ box) provided { get ^ 0 box_value }
          bizen:(string box) provided { get ^ 'ok' box_value }
          let answer:string box ^ get
          """
      )
      "answer"
      "'ok' box_value",
    -- a declaration remembereth the dictionaries it found; the second and
    -- third contexts have the requirement elsewhere, or for another type.
    normalisesTo
      "a found dictionary serveth only a goal whose requirements stand alike"
      ( extended
          """
          let same:[@A, @B:*; @: A hath_≍; @: B hath_≍; a: A; b: B; 𝟚] ^ (
            let far:[n: 𝟚; @C:*; m: 𝟚; @: C hath_≍; c: C; 𝟚] ^ c ≍ c
            let near:[n: 𝟚; @C:*; @: C hath_≍; c: C; 𝟚] ^ c ≍ c
            let other:[n: 𝟚; @C:*; c: C; @: C hath_≍; 𝟚] ^ c ≍ c
            yield (yea far yea a) near (yea other b)
          )
          let answer:𝟚 ^ yea same (yea some)
          """
      )
      "answer"
      "yea",
    rejectContaining "a bizen needeth every member" "the bizen lacketh member 'two'" $
      extended (pair ++ "bizen:𝟚 pair { one ^ yea } "),
    rejectContaining "a bizen cannot add members" "hath no member 'three'" $
      extended (pair ++ "bizen:𝟚 pair { one ^ yea, two ^ yea, three ^ yea } "),
    rejectContaining "a bizen cannot give a parent that hath a bizen" "the bizen cannot give 'fore', since the parent that holdeth it already hath a bizen" $
      compiled "class eld:[A:*; *] { fore:A } class young:[A:*; *] A eld { hind:A } bizen:ℤ eld { fore ^ +1 } bizen:ℤ young { fore ^ +2, hind ^ +3 }",
    rejectContaining "a missing bizen is reported" "no bizen of class 'hath_≍'" $
      extended "type single:* { only: single } let bad:𝟚 ^ only ≍ only ",
    rejectContaining "a second bizen of one type is rejected" "a bizen with the same type already exists" $
      extended "bizen:𝟚 hath_≍ { _ ≍ _ ^ yea, ≍1 ^ sorry } ",
    -- neither module seeth the other's bizen, so bring order must not choose.
    rejectContaining "bizens of one type from two imports are rejected" "bizens of class 'pointed' from" $
      compileProject
        (SourceModule "both.tung")
        "bring left.tung bring right.tung "
        ( Map.fromList
            [ ("pointed.tung", "show type two:* { yea:two, nay:two } show class pointed:[A:*; *] { point:A } "),
              ("left.tung", "bring pointed.tung bizen:two pointed { point ^ yea } "),
              ("right.tung", "bring pointed.tung bizen:two pointed { point ^ nay } ")
            ]
        ),
    rejectContaining "a member must have its declared type" "in bizen of" $
      extended "bizen:(𝟚 option) option hath_≍ { ≍ ^ yea, ≍1 ^ sorry } ",
    rejectContaining "a bizen defineth each law" "the bizen lacketh member '≍1'" $
      extended "type single:* { only: single } bizen:single hath_≍ { _ ≍ _ ^ yea } ",
    rejectContaining "a law proof is checked against the bizen's members" "cannot unify nay with yea" $
      extended "type single:* { only: single } bizen:single hath_≍ { _ ≍ _ ^ nay, _ ≍1 ^ =1 } ",
    rejectContaining "an ascribed sorry law must still have its declared type" "cannot unify string with" $
      extended "type single:* { only:single } bizen:single hath_≍ { _ ≍ _ ^ yea, ≍1 ^ (sorry:string) }",
    normalisesTo
      "a bizen may define a parent that hath no bizen"
      (extended "type _box:[A:*; *] { box:[A; A _box] } bizen:_box applicative { (a box) map f ^ (a f) box, a unit ^ a box } let boxed:𝟚 _box ^ (yea box) map {x ^ x} ")
      "boxed"
      "yea box",
    accepts "a law proof may match in its proposition" $
      compiled
        """
        type box:[A:*; *] { wrap:[A; A box] }
        class reflexive:[A:*; *] {
          rule:[left:A box; right:A box; match left, right { x wrap, y wrap ^ x = x }]
        }
        bizen:ℤ reflexive { (x wrap) rule (y wrap) ^ =1 }
        let proof:+1 = +1 ^ (+1 wrap) rule (+2 wrap)
        """,
    rejectContaining "both law sides share one type" "cannot unify 𝟚 with" $
      extended "class bad:[A:*; *] { f:[A; A], rule:[x:A; (x f) = yea] } ",
    rejectContaining "requirements precede bare slots" "must precede bare slots" $
      extended "let bad:[𝟚; @:𝟚 hath_≍; 𝟚] ^ {x ^ x} ",
    rejectContaining "an implicit class parameter is a requirement or a type a later one nameth" "written @name:class" $
      extended "class bad:[@A:*; *] { f:[A; A] } ",
    -- a category's objects are an implicit parameter that its morphism's kind
    -- fixeth: functions have types as objects, `below` bits, and a written
    -- `@` argument passeth the unwritten objects to reach the morphism.
    normalisesTo
      "an implicit class parameter is the objects of a later parameter"
      ( compiled $
          composes
            ++ """
               let twice:[@: object:*; @➝:[object; object; *]; @:➝ compose; @A:object; f:A ➝ A; A ➝ A] ^ f then f
               let kept:high below high ^ same twice @below
               let value:ℤ ^ +1 ({x ^ x} twice @→)
               """
      )
      "value"
      "+1",
    rejectContaining "no call writeth a named input written `@:`" "a written `@` argument hath no implicit input left to fill" $
      compiled "let →:[A:*; B:*; *] ^ [A; B] let count:[@: object:*; @➝:[object; object; *]; @A:object; ℤ] ^ +1 let wrong:ℤ ^ count @→ @ℤ @ℤ",
    -- a requirement bindeth the bare names that nothing else bindeth, in a
    -- let, a type header, a bizen header, and a local let: an `@` argument
    -- is unwritten, as `@: object:`, and any other is written, as `@➝:`.
    normalisesAll
      "a requirement bindeth its unbound inputs"
      ( compiled $
          composes
            ++ """
               let twice:[@: ➝ compose @object; @A:object; f:A ➝ A; A ➝ A] ^ f then f
               let objects:[@: ➝ compose @object; *] ^ object
               type loop:[@composed: ➝ compose @object; A:object; *] { loop_of:[A ➝ A; A loop @➝] }
               class doubled:[@object:*; ➝:[object; object; *]; *] { double:[@A:object; A ➝ A; A ➝ A] }
               bizen:[@: ➝ compose @object; ➝ doubled] { f double ^ f then f }
               let kept:high below high ^ same twice @below
               let value:ℤ ^ +1 ({x ^ x} twice @→)
               let looper:ℤ loop @→ ^ {x ^ x} loop_of @→
               let looped:ℤ ^ +1 (match looper { f loop_of ^ f })
               let doubled_value:ℤ ^ +1 ({x ^ x} double @→)
               let local:ℤ ^ (let thrice:[@: ➝ compose @object; @A:object; f:A ➝ A; A ➝ A] ^ f then (f then f) yield +1 ({x ^ x} thrice @→))
               """
      )
      [("objects @below", "bit"), ("value", "+1"), ("looped", "+1"), ("doubled_value", "+1"), ("local", "+1")],
    -- an unnamed requirement no call writeth stayeth a parameter, so a
    -- constructor's field type findeth its dictionary.
    normalisesAll
      "an unnamed requirement in a type's header is a parameter"
      ( compiled
          """
          class labelled:[A:*; *] { label:* }
          bizen:ℤ labelled { label ^ string }
          bundle tagged:[A:*; @: A labelled; *] { value:A, tag:label @A }
          let item:ℤ tagged ^ comatch { value ^ +1, tag ^ 'one' }
          """
      )
      [("item.tag", "'one'"), ("item.value", "+1")],
    -- a slot also bindeth the requirements of its class's header: one for two
    -- slots, a nested one too, and none where another requirement giveth it.
    normalisesAll
      "a requirement bindeth what its class's header needeth, once"
      ( compiled $
          scaling
            ++ """
               type marked:[A:*; @: A unit; *] { mark:A marked }
               let mark_of:[@: R over A; A; R marked] ^ {_ ^ mark}
               let join:[@T:*; T; T; T] ^ {t, _ ^ t}
               let both:[@: R over A; @: R over B; a:A; b:B; R marked] ^ (a (mark_of @R)) join (b (mark_of @R))
               let given:[@: R strong; @: R over A; a:A; A] ^ (two @R) scale ((one @R) scale a)
               let later:[@: R over A; a:A; [@: R over B; b:B; B]] ^ {b ^ (one @R) scale b}
               let nested:[@: R twice A; a:A; A] ^ (one @R) again a
               let known:[@: ℤ over A; a:A; A] ^ (one @ℤ) scale a
               bizen:ℤ strong { one ^ +2, two ^ +3 }
               bizen:ℤ over ℤ { r scale _ ^ r }
               bizen:ℤ over string { _ scale a ^ a }
               bizen:ℤ twice ℤ { r again _ ^ r }
               """
      )
      [("+5 (given @ℤ)", "+3"), ("'b' (+5 (later @ℤ))", "'b'"), ("+5 (nested @ℤ)", "+2"), ("+5 known", "+2")],
    -- `have` writeth its slot into each later header that nameth it: not into
    -- one that nameth it only in its body, bindeth it, or giveth it by a class
    -- that inheriteth it, and a pattern slot still followeth the slot gained.
    normalisesAll
      "a shared requirement and shared names reach the headers that name them"
      ( compiled
          """
          class pointed:[A:*; *] { point:A }
          class marked:[A:*; *] A pointed { mark:A }
          bizen:ℤ pointed { point ^ +1 }
          bizen:string marked { point ^ 'point', mark ^ 'mark' }
          type box:[A:*; *] { box_of:[A; A box] }
          let before:[A:*; A; A] ^ {a ^ a}
          have A pointed
          have @B, @C:*
          let fixed:[A; A] ^ {_ ^ point}
          let opened:[a box_of:A box; b:B; A] ^ point
          let bound:[A:*; A; A] ^ {a ^ a}
          let given:[@: A marked; a:A; A] ^ mark
          let turn:[f:[B; C]; b:B; C] ^ b f
          let plain:string ^ 'plain'
          bizen:(A box) pointed { point ^ point box_of }
          bundle seen:[a:A; *] { again:A }
          let see:[a:A; a seen] ^ comatch { again ^ point }
          """
      )
      [("+5 fixed", "+1"), ("(+5 box_of) opened 'b'", "+1"), ("+5 (ℤ bound)", "+5"), ("'a' given", "'mark'"), ("{a:ℤ ^ a} turn +4", "+4"), ("+5 (ℤ before)", "+5"), ("(+5 box_of) fixed", "+1 box_of"), ("(+5 see).again", "+1")],
    rejectContaining "a body that nameth a shared input its header doth not hath none" "unknown name 'A'" $
      compiled "class pointed:[A:*; *] { point:A } have A pointed let bad ^ {a:A ^ a}",
    rejectContaining "a shared requirement holdeth only for what followeth it" "unknown name 'A'" $
      compiled "class pointed:[A:*; *] { point:A } let bad:[A; A] ^ {a ^ a} have A pointed",
    rejectContaining "a requirement is taken only when each of its names is named" "unknown name 'B'" $
      compiled "class both:[A, B:*; *] { pair:A } have A both B let bad:[B; B] ^ {a ^ a}",
    rejectContaining "a shared requirement needeth a class" "have requireth a class applied to names" $
      compiled "have A missing",
    rejectContaining "a shared requirement needeth an unbound name" "a requirement shared by have nameth no input" $
      compiled "class pointed:[A:*; *] { point:A } have ℤ pointed",
    rejectContaining "a requirement that a later slot giveth is not bound again" "no bizen of class 'unit'" $
      compiled (scaling ++ "let late:[@: R over A; @: R strong; a:A; A] ^ (one @R) scale a"),
    rejectContaining "a requirement of a known type is left to its bizens" "no bizen of class 'unit'" $
      compiled (scaling ++ "let known:[@: ℤ over A; a:A; A] ^ +1 scale a"),
    rejectContaining "a requirement's `@` argument is an input no call writeth" "a written `@` argument hath no implicit input left to fill" $
      compiled "let →:[A:*; B:*; *] ^ [A; B] class compose:[@object:*; ➝:[object; object; *]; *] { then:[@A:object; A ➝ A] } let count:[@: ➝ compose @object; @A:object; ℤ] ^ +1 let wrong:ℤ ^ count @→ @ℤ @ℤ",
    rejectContaining "a name outside a requirement is still unknown" "unknown name 'object'" $
      compiled "let count:[@A:object; ℤ] ^ +1",
    rejectContaining "a requirement of no class bindeth nothing" "unknown name 'compse'" $
      compiled "let count:[@: ➝ compse @object; ℤ] ^ +1",
    -- a named requirement is a parameter found where the class is applied, so
    -- a law about it meeteth the caller's own dictionary; a parent is a field
    -- of each dictionary, which a caller's dictionary is not.
    normalisesTo "a named requirement is shared with the caller" (compiled (sharing "@basis:A base")) "concrete" "=1 @unit @only",
    normalisesTo "a requirement named `_` is shared with the caller" (compiled (sharing "@_:A base")) "concrete" "=1 @unit @only",
    rejectContaining "a parent is not the caller's dictionary" "cannot unify" $
      compiled inheriting,
    -- the law's `tag` is the grandparent's through `middle`'s parent field;
    -- the written one is the bizen itself, which that field unfoldeth to.
    accepts "a parent's projection meeteth the bizen it holdeth" $
      compiled
        """
        type unit:* { only:unit }
        class base:[A:*; *] { tag:A }
        class middle:[A:*; *] A base { mark:A }
        class child:[A:*; *] A middle { law:(tag:A) = tag }
        bizen:unit base { tag ^ only }
        bizen:unit middle { mark ^ only }
        bizen:unit child { law ^ =1 @unit @(tag:unit) }
        """,
    -- a bizen's members see a parent whose arguments are known, so a case
    -- function meeteth `unit ➝ unit` through it.
    normalisesTo
      "a bizen's member seeth through a parent"
      ( compiled
          """
          type unit:* { only:unit }
          class base:[A:*; *] { ➝:[A; A; *] }
          class pick:[A:*; a:A; *] A base { chosen:a ➝ a }
          bizen:* base { A ➝ B ^ [A; B] }
          bizen:* pick unit { only chosen ^ only }
          let value:unit ^ only (chosen @* @unit)
          """
      )
      "value"
      "only",
    -- a named requirement's inputs are implicit, and `A` is inferred through
    -- `@a: A`, which `f: a ➝ a` nameth, so the class is applied as `same held`.
    normalisesTo
      "a named requirement's inputs are inferred class parameters"
      ( compiled
          """
          class base:[A:*; *] { ➝:[A; A; *] }
          bizen fallback:* base { A ➝ B ^ [A; B] }
          class held:[@basis:A base; @a:A; f:a ➝ a; *] { twice:a ➝ a }
          let same:[ℤ; ℤ] ^ {x ^ x}
          bizen:same held { x twice ^ x same }
          let value:ℤ ^ +2 ((twice @same):[ℤ; ℤ])
          """
      )
      "value"
      "+2",
    -- `@:` is a shared parameter, whose members later types may use; a parent
    -- is a field, which no parameter's type can use.
    accepts "a requirement written `@:` is shared with the caller" $
      compiled (sharing "@:A base"),
    accepts "a later parameter's type useth a requirement" $
      compiled (typing "@:A arrow"),
    -- a parent cometh after the parameters, so none can use it.
    rejectContaining "no parameter's type useth a parent" "no bizen of class 'arrow' matcheth goal" $
      compiled "class arrow:[A:*; *] { ➝:[A; A; *] } class held:[A:*; a, b:A; f:a ➝ b; *] A arrow { keep:A }",
    rejectContaining "a class parameter is named" "a parent after the signature" $
      compiled "class bad:[A:*; A; *] { keep:A }",
    rejectContaining "a parent bindeth no parameter" "unknown name 'A'" $
      compiled "class base:[A:*; *] { tag:A } class marked:* A base { mark:ℤ }"
  ]
  where
    extended = compiled . (example ++)
    scaling =
      """
      class unit:[A:*; *] { one:A }
      class strong:[A:*; *] A unit { two:A }
      class over:[R, A:*; @: R unit; *] { scale:[R; A; A] }
      class twice:[R, A:*; @: R over A; *] { again:[R; A; A] }

      """
    composes =
      """
      let →:[A:*; B:*; *] ^ [A; B]
      class compose:[@object:*; ➝:[object; object; *]; *] { then:[@A:object; @B:object; @C:object; A ➝ B; B ➝ C; A ➝ C] }
      bizen fallback:→ compose { f then g a ^ (a f) g }
      type bit:* { low:bit, high:bit }
      type below:[bit; bit; *] { same:[@a:bit; a below a] }
      bizen:below compose { f then same ^ f }

      """
    pair = "class pair:[A:*; *] { one:A, two:A } "
    typing requirement = "class arrow:[A:*; *] { ➝:[A; A; *] } class held:[A:*; " ++ requirement ++ "; a, b:A; f:a ➝ b; *] { keep:A }"
    sharing requirement = shared ("[A:*; " ++ requirement ++ "; *]")
    inheriting = shared "[A:*; *] A base"
    shared header =
      "type unit:* { only:unit } class base:[A:*; *] { tag:A } class held:"
        ++ header
        ++ " { kept:(tag:A) = tag } bizen:unit base { tag ^ only } bizen:unit held { kept ^ =1 } let shared:[@A:*; @:A base; @:A held; (tag:A) = tag] ^ kept let concrete:(tag:unit) = only ^ kept"
    shown =
      """
      show type 𝟚:* { yea: 𝟚, nay: 𝟚 }
      show class hath_≍:[A:*; *] { ≍:[A; A; 𝟚], ≍1:[x:A; (x ≍ x) = yea] }
      bizen:𝟚 hath_≍ {
        ≍ ^ { yea, yea; nay, nay ^ yea, _, _ ^ nay },
        ≍1 ^ { yea; nay ^ =1 }
      }
      """
    computes label = normalisesTo label (compiled example)

-- `low` and `high` both have the parent `order`.
overlapping :: String
overlapping =
  """
  class order:[A:*; *] { ≤:[A; A; *], ≤·:[a:A; b:A; c:A; a ≤ b; b ≤ c; a ≤ c] }
  class low:[A:*; *] A order { ⊓:[A; A; A], ⊓_≤:[a:A; b:A; (a ⊓ b) ≤ a] }
  class high:[A:*; *] A order { ⊔:[A; A; A], ≤_⊔:[a:A; b:A; a ≤ (a ⊔ b)] }
  class grid:[A:*; *] A low, A high {}

  """

-- each line's declaration, shown.
shown :: String -> String
shown = unlines . map (\line -> if null line then line else "show " ++ line) . lines

-- a class's value is built and read as a bundle's: search is only one way to
-- come by it.
valueTests :: [Test]
valueTests =
  [ normalisesAll
      "a comatch buildeth a class's value, and a dot readeth its members"
      ( compiled
          ( heap
              ++ """
                 let and:bit magma ^ comatch { a · b ^ match a {yes ^ b, no ^ no} }
                 let whole:bit pointed ^ comatch { magma ^ and, one ^ yes }
                 let flat ^ comatch (bit pointed) { a · _ ^ a, one ^ no }
                 let outer:bit ringish ^ comatch { + ^ and.·, pointed ^ whole }
                 let twice:[@A:*; G:A ringish; A] ^ (G.one) G.· (G.one)
                 bizen:bit pointed { one ^ no, magma ^ and }
                 """
          )
      )
      [("yes and.· no", "no"), ("whole.one", "yes"), ("yes whole.magma.· no", "no"), ("no flat.· yes", "no"), ("outer twice", "yes"), ("outer.pointed.magma", "and"), ("one @bit", "no")],
    accepts "a class's value equaleth the comatch of its members" $
      compiled (heap ++ "let same:[@A:*; G:A pointed; (comatch (A pointed) { magma ^ G.magma, one ^ G.one }) = G] ^ =1"),
    normalisesAll
      "a `_` row keepeth a dictionary's other members, in a bizen too, where a found parent cometh first"
      ( compiled
          ( heap
              ++ """
                 let whole:bit ringish ^ comatch { a · _ ^ a, one ^ yes, _ + b ^ b }
                 let turned:bit ringish ^ comatch { one ^ no, _ ^ whole }
                 let first ^ yes (turned.·) no
                 let one_in ^ turned.one
                 let second ^ yes (turned.+) no
                 bizen:bit magma { _ · b ^ b }
                 bizen:bit ringish { _ ^ whole }
                 let found ^ yes · no
                 let through ^ (one @bit)
                 """
          )
      )
      [("first", "yes"), ("one_in", "no"), ("second", "no"), ("found", "no"), ("through", "yes")],
    rejectContaining "a `_` row in a bizen is of the bizen's type" "cannot unify pointed with magma" $
      compiled (heap ++ "let whole:bit pointed ^ comatch { a · _ ^ a, one ^ yes } bizen:bit magma { _ ^ whole }"),
    rejectContaining "a bizen's `_` row keepeth something" "the bizen's other rows give everything, so '_' keepeth nothing" $
      compiled (heap ++ "let first:bit magma ^ comatch { a · _ ^ a } bizen:bit magma { _ · b ^ b, _ ^ first }"),
    accepts "a comatch findeth a parent that its rows give not" $
      compiled (heap ++ "bizen:bit magma { a · _ ^ a } let found:bit pointed ^ comatch { one ^ yes }"),
    normalisesTo
      "a comatch's own members outrank a parent's bizen"
      (compiled (heap ++ "bizen:bit magma { a · _ ^ a } let own:bit pointed ^ comatch { _ · b ^ b, one ^ yes }"))
      "yes own.· no"
      "no",
    accepts "a class's value crosseth modules" $
      compileProject (SourceModule "main.tung") "bring heap.tung let two:[@A:*; G:A pointed; A] ^ (G.one) G.· (G.one) let kept:[@A:*; G:A pointed; A pointed] ^ comatch { magma ^ G.magma, one ^ G two } " (Map.singleton "heap.tung" (shown heap)),
    rejectContaining "a bizen cannot give a parent whole and in part" "the bizen giveth 'magma' whole" $
      compiled (heap ++ "let and:bit magma ^ comatch { a · _ ^ a } bizen:bit pointed { magma ^ and, a · _ ^ a, one ^ yes }"),
    rejectContaining "a parent given whole hath the parent's type" "cannot unify" $
      compiled (heap ++ "let bad:[@A:*; m:A magma; bit pointed] ^ comatch { magma ^ m, one ^ yes }"),
    rejectContaining "a comatch's row nameth a member of a bizen, not of its own" "no bizen of class 'two' matcheth goal 'unit two'" $
      compiled "class two:[A:*; *] { one:A, other:A } type unit:* { only:unit } let bad:[a:unit; unit two] ^ comatch { one ^ a, other ^ one }",
    rejectContaining "a class's value hath only its members" "the value hath no member 'two'" $
      compiled (heap ++ "let bad:[@A:*; G:A magma; A] ^ G.two"),
    rejectContaining "a member that two parents give apart is ambiguous" "the value hath several members 'mark'" $
      compiled "class tag:[A:*; *] { mark:A } class two:[A:*; B:*; *] A tag, B tag {} let bad:[@A:*; @B:*; G:A two B; A] ^ G.mark"
  ]
  where
    heap =
      """
      type bit:* { yes:bit, no:bit }
      class magma:[A:*; *] { ·:[A; A; A] }
      class pointed:[A:*; *] A magma { one:A }
      class ringish:[A:*; *] A pointed { +:[A; A; A] }

      """

selectionTests :: [Test]
selectionTests =
  [ -- a class with two parents of one class projecteth the one that fitteth,
    -- and either of two requirements reaching one parent serveth.
    accepts "a child's second parent of one class is projected" $
      compiled
        """
        class base:[A:*; *] { tag:A }
        class pair:[A:*; B:*; *] A base, B base {}
        let second_tag:[@A:*; @B:*; @:A pair B; B] ^ tag
        let shared_tag:[@A:*; @B:*; @C:*; @:A pair C; @:B pair C; C] ^ tag
        """,
    -- `middle` nameth its `B` only through `last`, so the path to `A base`
    -- goeth by a requirement whose other input is not yet known.
    accepts "a parent is reached through a parent with an unknown input" $
      compiled
        """
        class base:[A:*; *] { tag:A }
        class first:[A:*; *] A base {}
        class middle:[A:*; B:*; *] A first, B base {}
        class last:[A:*; B:*; *] A middle B {}
        class final:[A:*; B:*; *] A last B { law:(tag:A) = tag }
        let fore_tag:[@A:*; @B:*; @:A last B; A] ^ tag
        let hind_tag:[@A:*; @B:*; @:A final B; A] ^ tag
        """,
    -- two parents that reach one class at the same arguments share it, so a
    -- law of each speaketh of one `≤`.
    accepts "overlapping parents share their ancestor" $
      compiled
        ( overlapping
            ++ """
               let through:[@:A grid; a:A; b:A; c:A; (a ⊓ b) ≤ (a ⊔ c)] ^ (a ⊓ b) ≤· a (a ⊔ c) (a ⊓_≤ b) (a ≤_⊔ c)
               let shared:[@d:A grid; d.low.order = d.high.order] ^ =1
               let rebuilt:[@d:A grid; (comatch (A grid) { low ^ d.low, ⊔ ^ d.⊔, ≤_⊔ ^ d.≤_⊔ }) = d] ^ =1
               """
        ),
    accepts "nested overlapping parents share every ancestor" $
      compiled
        ( overlapping
            ++ """
               class top:[A:*; *] A high { ⊤:A, ≤_⊤:[a:A; a ≤ ⊤] }
               class full:[A:*; *] A grid, A top, A order { across:[a:A; (⊤ ⊓ a) ≤ ⊤] }
               class turned:[A:*; *] A order, A top, A grid {}
               class both:[A:*; *] A full, A turned {}
               let through:[@:A both; a:A; b:A; (a ⊓ b) ≤ ⊤] ^ (a ⊓ b) ≤· a ⊤ (a ⊓_≤ b) (a ≤_⊤)
               let shared:[@d:A both; d.full.grid = d.turned.grid] ^ =1
               """
        ),
    rejectContaining "parents at different arguments are not merged" "cannot unify" $
      compiled (overlapping ++ "class pair:[A:*; B:*; *] A low, B high {} let wrong:[@:A pair B; a:A; b:B; *] ^ a ≤ b"),
    rejectContaining "a header requirement is not merged with a parent" "cannot unify" $
      compiled (overlapping ++ "class over:[A:*; @d:A order; *] A low {} let wrong:[@A:*; @d:A order; @o:A over @d; d = o.low.order] ^ =1"),
    normalisesAll
      "a bizen giveth overlapping parents by bizens or by members"
      ( compiled $
          overlapping
            ++ """
               type one:* { only:one }
               type two:* { yea:two, nay:two }
               type three:* { fore:three, mid:three, aft:three }
               bizen:[@A:*; A order] { _ ≤ _ ^ one, _ ≤· _ _ _ _ ^ only }
               bizen:two low { a ⊓ _ ^ a, _ ⊓_≤ _ ^ only }
               bizen:two high { _ ⊔ b ^ b, _ ≤_⊔ _ ^ only }
               bizen:two grid {}
               bizen:three grid { a ⊓ _ ^ a, _ ⊓_≤ _ ^ only, _ ⊔ b ^ b, _ ≤_⊔ _ ^ only }
               """
      )
      [("yea ⊓ nay", "yea"), ("yea ⊔ nay", "nay"), ("fore ⊓ mid", "fore"), ("fore ⊔ mid", "mid")],
    rejectContaining "a bizen's parents must hold the ancestor they share" "the parent 'first~high' doth not share the dictionaries of the parents before it" $
      compileProject
        (SourceModule "second.tung")
        """
        bring first.tung
        bizen:two order { _ ≤ _ ^ two, _ ≤· _ _ _ _ ^ yea }
        bizen:two low { a ⊓ _ ^ a, _ ⊓_≤ _ ^ yea }
        bizen:two grid {}
        """
        ( Map.fromList
            [ ( "first.tung",
                shown overlapping
                  ++ """
                     show type one:* { only:one }
                     show type two:* { yea:two, nay:two }
                     bizen:[@A:*; A order] { _ ≤ _ ^ one, _ ≤· _ _ _ _ ^ only }
                     bizen:two high { _ ⊔ b ^ b, _ ≤_⊔ _ ^ only }
                     """
              )
            ]
        ),
    -- `written` is a dictionary of its own, apart from the one in `held`.
    accepts "a written requirement is preferred to a parent's copy" $
      compiled
        """
        class base:[A:*; *] { tag:A }
        class first:[A:*; *] A base {}
        class middle:[A:*; B:*; *] A first, B base {}
        class last:[A:*; B:*; *] A middle B {}
        let chosen:[@A:*; @B:*; @written:A first; @held:A last B; (tag:A) = written.tag] ^ =1
        """,
    -- as in lean, the latest bizen is tried first.
    expectEq "the latest matching bizen is chosen" (Right [True, True]) $
      traverse (\(instances, expected) -> compiled (choice ++ instances) >>= \program -> sameNormalIn program "selected @ℤ @ℤ" expected) [(blanket ++ repeated, "+1"), (repeated ++ blanket, "+0")],
    normalisesTo "a fallback bizen fixeth a carrier that only it fiteth" (compiled (marker "bizen fallback")) "value" "+7",
    -- the fallback telleth the unknown type, so the only local `tag` is not
    -- taken for a type it doth not have.
    normalisesTo
      "an annotation's fallback cometh before a local requirement that would guess"
      ( compiled
          """
          type box:* { full:box }
          class arrow:[object:*; *] { ⇒:[object; object; *], join:[@a:object; @b:object; @c:object; a ⇒ b; b ⇒ c; a ⇒ c] }
          bizen fallback:* arrow { a ⇒ b ^ [a; b], f join g ^ {a ^ (a f) g} }
          class tag:[A:*; *] { mark:A }
          bizen:box tag { mark ^ full }
          let start:[@A:*; @B:*; @:A tag; f:[A; B]; B] ^ mark f
          let both:[@C:*; @:C tag; f:[box; box]; g:[box; C]; ((f join g) start) = ((f join g) start)] ^ =1
          let value:box ^ ({a ^ a} join {a ^ a}) start
          """
      )
      "value"
      "full",
    -- an annotation is closed, so its fallback is chosen before the body is
    -- checked: the body applieth a morphism of the category on functions,
    -- and a wrong body faileth to unify rather than leaving the goal unknown.
    accepts "an annotation's fallback bizen is chosen before its body" $
      compiled (endomorphisms "{g ^ {x ^ (x g) g}}"),
    rejectContaining "a body against an annotation's fallback faileth to unify" "cannot unify" $
      compiled (endomorphisms "{g ^ +1}"),
    rejectContaining "without a fallback, a carrier that only one bizen fiteth stayeth unknown" "still unknown" $ compiled (marker "bizen"),
    -- `?g x = k x equal` waiteth on `equal`'s dictionary. its first-order split
    -- `?g = k x` is ill-typed, so it is undone, and the fallback's
    -- dictionary letteth `?g` be abstracted.
    accepts "an ill-typed approximation leaveth its equation to a fallback bizen" $
      compiled
        """
        let →:[A:*; B:*; *] ^ [A; B]
        class marker:[F:[*; *; *]; *] { same:[@A:*; A F A] }
        bizen fallback:→ marker { a same ^ a }
        let pointwise:[@A:*; @B:*; x:A; @f:[A; B]; @g:[A; B]; each:[a:A; (a f) = (a g)]; (x f) = (x g)] ^ x each
        let probe:[x:ℤ; k:[ℤ; [ℤ; ℤ]; ℤ]; (x {p ^ p k same}) = (x {p ^ p k same})] ^ x pointwise {p ^ =1}
        """,
    accepts "an η-expanded higher-kinded hole waiteth for fallback rather than firing a non-fallback bizen" $
      compiled
        """
        let →:[A:*; B:*; *] ^ [A; B]
        type dual:[➝:[*; *; *]; A:*; B:*; *] { wrap:[B ➝ A; A (➝ dual) B] }
        class marker:[➝:[*; *; *]; *] { same:[@A:*; A ➝ A] }
        bizen fallback:→ marker { a same ^ a }
        bizen:[@➝:[*; *; *]; @:➝ marker; (➝ dual) marker] { same ^ same wrap }
        class only_morphism:[➝:[*; *; *]; *] { pick:[@A:*; A ➝ A] }
        bizen:→ only_morphism { a pick ^ a }
        let yoneda:[@➝:[*; *; *]; A:*; *] ^ [@B:*; A ➝ B; B]
        let ok:[@➝:[*; *; *]; @:➝ marker; @:➝ only_morphism; n:ℤ yoneda @➝; ℤ] ^ same n
        let check:[n:ℤ yoneda; ℤ] ^ n ok
        """,
    -- a written `@d` filleth an `@_:` requirement in place of search, and
    -- an `@:` requirement is still searched; an accessor's dictionary is `@_:`.
    normalisesAll
      "a written argument filleth a requirement that a call may write"
      ( compiled
          """
          class tag:[A:*; *] { value:ℤ }
          class other:[A:*; *] { other_value:ℤ }
          bizen:ℤ tag { value ^ +0 }
          bizen:ℤ other { other_value ^ +5 }
          let read:[@A:*; @:A other; @_:A tag; ℤ] ^ value @A
          let given:ℤ tag ^ comatch { value ^ +1 }
          """
      )
      [("read @ℤ", "+0"), ("read @ℤ @given", "+1"), ("read @ @given", "+1"), ("value @ℤ @given", "+1"), ("value @ℤ @", "+0")],
    rejectContaining "no call writeth an `@:` requirement" "a written `@` argument hath no implicit input left to fill" $
      compiled "class tag:[A:*; *] { value:ℤ } let read:[@A:*; @:A tag; ℤ] ^ value @A let given:ℤ tag ^ comatch { value ^ +1 } let wrong:ℤ ^ read @ℤ @given",
    normalisesTo
      "the innermost local dictionary outranketh a global instance"
      (compiled "class tag:[A:*; *] { value:ℤ } bizen:ℤ tag { value ^ +0 } let choose:[outer:ℤ tag; inner:ℤ tag; ℤ] ^ value @ℤ")
      "(comatch (ℤ tag) { value ^ +1 }) choose (comatch (ℤ tag) { value ^ +2 })"
      "+2",
    normalisesAll
      "a dictionary's private identity cannot capture source names"
      ( compiled
          """
          class tag:[A:*; *] { value:ℤ }
          let bizen_1 ^ +10
          bizen:ℤ tag { value ^ +1 }
          let bizen_0 ^ +20
          let answer:ℤ ^ value @ℤ
          """
      )
      [("bizen_1", "+10"), ("bizen_0", "+20"), ("answer", "+1")],
    expectEq "a law assumed with sorry is reported, a proved one is not" (Right ["bizen unit second"]) $
      sorryAssumptions <$> compiled (lawClasses ++ firstInstance ++ "bizen:unit second { _ right ^ yea, rule_right ^ sorry }"),
    -- a law is an ordinary member, so its name is a top-level accessor.
    rejectContaining "two classes cannot share a law name" "top-level name repeateth 'rule'" $
      compiled (lawClasses ++ "class third:[A:*; *] { rule:[x:A; x = x] }"),
    accepts "a law is projected like any other member" $ compiled (lawClasses ++ firstInstance ++ "let proof:[(only left) = yea] ^ rule @unit only"),
    normalisesTo
      "an inline parent's law useth the projected dictionary and its arguments"
      ( compiled
          """
          type box:[A:*; *] { wrap:[A; A box] }
          class parent:[A:*; *] { keep:[A; A], rule:[x:A; (x keep) = x] }
          class child:[A:*; *] (A box) parent { tag:ℕ }
          bizen:[@A:*; A child] { x keep ^ x, _ rule ^ =1, tag ^ 0 }
          """
      )
      "(+1 wrap) keep"
      "+1 wrap",
    expectEq "generated dictionary binders cannot capture type parameters" (Right [True, True, True]) $
      traverse
        ( \parameter -> do
            program <- compiled ("class parent:[A:*; *] { get:A } class tag:[" ++ parameter ++ ":*; *] " ++ parameter ++ " parent { value:" ++ parameter ++ " } bizen:ℤ parent { get ^ +1 } bizen:ℤ tag { value ^ +2 }")
            sameNormalIn program "value @ℤ" "+2"
        )
        ["dictionary", "parent_1", "field_value"],
    -- a member that nameth itself useth the class, as any visible name doth; as
    -- in lean, a recursive member is an ordinary recursive let.
    rejectContaining "a member naming itself refereth to the class" "no bizen of class 'count'" $
      compiled (countClass ++ "bizen:ℕ count { length ^ { 0 ^ 0, n next ^ (n length) next } }"),
    normalisesTo "a recursive member is a recursive let" (compiled (countClass ++ "let natural_length:[ℕ; ℕ] ^ { 0 ^ 0, n next ^ (n natural_length) next } bizen:ℕ count { length ^ natural_length }")) "2 length" "2",
    -- `* out` letth search find a parameter, as lean's `outParam` doth; an
    -- unknown input parameter leaveth the goal waiting.
    expectEq "an output parameter is found by instance search" (Right "string") $
      compiled (converting " out") >>= (`typeOfName` "value"),
    rejectContaining "an unknown input parameter leaveth its goal unsolved" "still unknown" $ compiled (converting ""),
    rejectContaining "an output parameter is explicit" "an output parameter is written name:type out, without '@'" $ compiled "class bad:[@A:* out; *] {}",
    rejectContaining "a parent applieth a class" "a parent must apply a class" $ compiled "class bad:[A:*; *] A {}",
    normalisesTo "incomparable matching bizens follow declaration order" (compiled (choice ++ "bizen:[@A:*; ℤ choice A] { selected ^ +1 } bizen:[@A:*; A choice ℤ] { selected ^ +2 } let answer:ℤ ^ selected @ℤ @ℤ")) "answer" "+2",
    accepts "a nested requirement left open faileth its candidate rather than waiting" $
      compiled
        """
        class named:[A:*; *] { name:A }
        class base:[A:*; *] {}
        bizen:[@A:*; @:A base; A named] { name ^ sorry }
        class carrying:[R:*; M:*; *] R base, M named {}
        let pick:[@R:*; @M:*; @:R carrying M; M] ^ name
        """,
    rejectContaining "a candidate cannot require its own goal" "cyclic instance search" $
      compiled
        """
        class loop:[A:*; *] { value:A }
        bizen:[@A:*; @:A loop; A loop] { value ^ value }
        let answer:ℤ ^ value
        """
  ]
  where
    lawClasses =
      """
      type truth:* { yea:truth, nay:truth }
      type unit:* { only:unit }
      class first:[A:*; *] { left:[A; truth], rule:[x:A; (x left) = yea] }
      class second:[A:*; *] { right:[A; truth], rule_right:[x:A; (x right) = yea] }

      """
    firstInstance = "bizen:unit first { _ left ^ yea, _ rule ^ =1 }"
    countClass = "class count:[A:*; *] { length:[A; ℕ] }"
    choice = "class choice:[A:*; B:*; *] { selected:ℤ }"
    converting output = "class convert:[A:*; B:*" ++ output ++ "; *] { into:[A; B] } bizen:ℤ convert string { _ into ^ 'one' } let value ^ +1 into"
    blanket = "bizen:[@A:*; @B:*; A choice B] { selected ^ +0 }"
    repeated = "bizen:[@A:*; A choice A] { selected ^ +1 }"
    marker kind = "let →:[A:*; B:*; *] ^ [A; B] class marker:[F:[*; *; *]; *] { mark:[@A:*; A F A; ℤ] } " ++ kind ++ ":→ marker { _ mark ^ +7 } let value:ℤ ^ ({x ^ x}:[ℤ; ℤ]) mark"
    endomorphisms body = "class arrows:[object:*; *] { ➝:[object; object; *] } bizen fallback:* arrows { A ➝ B ^ [A; B] } let applied:[@:object arrows; @a:object; f:a ➝ a; *] ^ [g:a ➝ a; a ➝ a] let twice:{x:ℤ ^ x} applied ^ " ++ body

constructionTests :: [Test]
constructionTests =
  [ -- the hole for `keep`'s dictionary sitteth under `a`, so its solution is
    -- `λ a. #instance_n`; applied to `a`, it must not force the record.
    expectEq "a dictionary found under a binder stayeth folded in the final term" (Right ["#instance_0", "#instance_0"]) $ do
      program <- compiled "class stable:[A:*; *] { keep:[A; A] } bizen: ℕ stable { x keep ^ x } let twice:[a: ℕ; ℕ] ^ (a keep) keep"
      let globals term = [symbolName name | Global name _ <- subterms term, symbolName name `notElem` ["ℕ", "keep"]]
      pure [name | (symbol, result) <- sourceDefinitions program, symbolName symbol == "twice", name <- globals (inferredTerm result)],
    normalisesTo
      "a bizen may reuse an ordinary dictionary defined before its class"
      (compiled "let dictionary ^ comatch tag { value ^ 7 } class tag:* { value:ℕ } let read_value:[dictionary:tag; ℕ] ^ value bizen:tag { value ^ dictionary read_value } let answer:ℕ ^ value")
      "answer"
      "7",
    normalisesTo
      "named members supply an ordinary dictionary and its dependent law"
      (compiled "class stable:[A:*; *] { keep:[A; A], rule:[x:A; (x keep) = x] } bizen:[@A:*; A stable] { x keep ^ x, x rule ^ =1 } let proof:3 = 3 ^ 3 rule")
      "proof"
      "(=1:3 = 3)",
    normalisesTo
      "dictionary fields may supply a type, its value, and a dependent proof"
      (compiled "class chosen:* { carrier:*, item:carrier, rule:item = item } bizen:chosen { rule ^ =1, item ^ 3, carrier ^ ℕ } let proof:3 = 3 ^ rule")
      "proof"
      "(=1:3 = 3)"
  ]

-- a member that giveth a type, as a category's morphisms `a ➝ b`, is a field of
-- a dictionary that may still be a hole while its morphisms are met.
morphismTests :: [Test]
morphismTests =
  [ -- with two dictionaries in scope, each `then` taketh the one whose
    -- morphisms it is given, by first-order approximation of the field.
    accepts "a member type's field fixeth its dictionary" $
      morphisms "type pair:[A:*; B:*; *] { pair_of:[A; B; A pair B] } let both:[@: A morphisms; @: B morphisms; @a:A; @b:B; f:a ➝ a; g:b ➝ b; (a ➝ a) pair (b ➝ b)] ^ (f then f) pair_of (g then g)",
    rejectContaining "morphisms of two dictionaries do not compose" "cannot unify" $
      morphisms "let mixed:[@: A morphisms; @: B morphisms; @a:A; @b:B; f:a ➝ a; g:b ➝ b; a ➝ a] ^ f then g",
    -- the morphisms wait on the dictionary that the result's objects find, so
    -- the case functions are checked after the result meeteth the goal.
    accepts "a case function waiteth for its morphisms' dictionary" $
      morphisms "type turned:[@: object morphisms; a:object; b:object; *] { turned_of:[a ➝ b; b ➝ a; a turned b] } let flip:bit turned bit ^ {low ^ high, high ^ low} turned_of {low ^ high, high ^ low}",
    -- a lambda waiteth too when it would apply an input of such morphisms, or
    -- when its own type is one and its body a polymorphic name.
    accepts "a lambda waiteth for its input's morphisms" $
      morphisms "type held:[@: object morphisms; a:object; *] { held_of:[[f: a ➝ a; bit]; a held] } let at_low:bit held ^ {f ^ low f} held_of",
    -- one with a written input type useth it, though the goal's still waiteth.
    accepts "a lambda's written input type is its input's own" $
      morphisms "type held:[@: object morphisms; a:object; *] { held_of:[[f: a ➝ a; bit]; a held] } let at_low:bit held ^ {f: [bit; bit] ^ low f} held_of",
    rejectContaining "a lambda's written input type must meet the goal's" "cannot unify" $
      morphisms "type held:[@: object morphisms; a:object; *] { held_of:[[f: a ➝ a; bit]; a held] } let at_low:bit held ^ {f: bit ^ f} held_of",
    accepts "a lambda waiteth for its own morphisms" $
      morphisms "type turned:[@: object morphisms; a:object; b:object; *] { turned_of:[a ➝ b; b ➝ a; a turned b] } let same:[@A:*; A; A] ^ {a ^ a} let kept:bit turned [bit; bit] ^ {_ ^ same} turned_of {f ^ low f}",
    rejectContaining "a waiting lambda is still checked against the goal" "cannot unify [bit; bit] with bit" $
      morphisms "type held:[@: object morphisms; a:object; *] { held_of:[[f: a ➝ a; bit]; a held] } let at_low:bit held ^ {f ^ f} held_of",
    -- the written objects fix the dictionary, which is found before the
    -- lambda's body meeteth its morphisms.
    accepts "a written object type fixeth the morphisms before a lambda" $
      morphisms "let first:[@: object morphisms; @a:object; @b:object; f:[bit; a ➝ b]; bit] ^ low let chosen:bit ^ {_ ^ {low ^ high, high ^ low}} first @* @bit @bit",
    -- a slot's type stayeth folded, so a morphism of pairs keepeth its
    -- category: forced, it is a pair of morphisms, which `then` cannot read
    -- back, and a later member's type nameth `➝`, not a field of its hole.
    accepts "morphisms of a product category compose" $
      morphisms (pairs ++ "let twice:[@: A morphisms; @: B morphisms; @a:A; @b:B; f:(a pair_of b) ➝ (a pair_of b); (a pair_of b) ➝ (a pair_of b)] ^ f then f"),
    rejectContaining "a product's morphism doth not compose with its part's" "cannot unify" $
      morphisms (pairs ++ "let mixed:[@: A morphisms; @: B morphisms; @a:A; @b:B; f:(a pair_of b) ➝ (a pair_of b); g:a ➝ a; (a pair_of b) ➝ (a pair_of b)] ^ f then g")
  ]
  where
    pairs =
      """
      type pair:[A:*; B:*; *] { pair_of:[A; B; A pair B] }
      let first:[@A, @B:*; A pair B; A] ^ {a pair_of _ ^ a}
      let second:[@A, @B:*; A pair B; B] ^ {_ pair_of b ^ b}
      bizen:[@: A morphisms; @: B morphisms; (A pair B) morphisms] {
        p ➝ q ^ ((p first) ➝ (q first)) pair ((p second) ➝ (q second)),
        f then g ^ ((f first) then (g first)) pair_of ((f second) then (g second))
      }

      """
    morphisms source =
      compiled
        ( """
          let →:[A:*; B:*; *] ^ [A; B]
          class morphisms:[object:*; *] { ➝:[object; object; *], then:[@a:object; @b:object; @c:object; a ➝ b; b ➝ c; a ➝ c] }
          bizen fallback:* morphisms { ➝ ^ →, f then g a ^ (a f) g }
          type bit:* { low:bit, high:bit }

          """
            ++ source
        )

compiled :: String -> Either String SourceProgram
compiled = compileWithEquality "dependent_classes.tung"
