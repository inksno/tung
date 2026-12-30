-- cubical paths in source: the interval `𝕀`, the primitive `path`, path
-- lambdas, paths applied at interval values, coercion, composition, and
-- glue types, and higher inductive types.
-- the kernel's rules are in 'Test.Core'.
module Test.Path (group) where

import Data.Map.Strict qualified as Map
import Test.Compile (compileSource)
import Test.Harness (Test, evaluateSource, expectEq)
import Test.Support
import Tung.Core
import Tung.Source (SourceProgram, sourceDefinitions, sourceEnvironment)

group :: IO [Test]
group = do
  library <- loadLibrary ["homotopy/path.tung", "number/natural.tung", "homotopy/equivalent.tung"]
  pure (acceptedTests ++ transportTests ++ familyTests ++ compositionTests ++ glueTests library ++ higherTests ++ libraryTests library ++ rejectedTests ++ [univalentRun])

-- the runner matcheth on what univalence carrieth, a constructor or an
-- equation, recurseth on it, and applieth it as a function.
univalentRun :: Test
univalentRun =
  evaluateSource source Map.empty
    >>= expectEq "a program computeth through univalence" "eval ok: 'nay yea yea nay nay nay nay yea nay yea nay nay '"
  where
    source =
      """
      bring collection/list.tung
      bring homotopy/equivalent.tung
      bring homotopy/path.tung
      bring equal.tung
      bring logic/and.tung
      bring number/natural.tung
      bring often.tung
      bring type/option.tung

      let twice: [b: 𝟚; ((b ∁) ∁) ≡ b] ^ match b {
        yea ^ {_ ^ yea},
        nay ^ {_ ^ nay}
      }

      let flip: 𝟚 ≡ 𝟚 ^ (∁ invert_to_≃ ∁ twice twice) ≃_to_≡

      let as_text: [𝟚; string] ^ {yea ^ 'yea ', nay ^ 'nay '}

      let texts: [𝟚 list; string] ^ {
        ∅      ^ '',
        a ‥ a… ^ (a as_text) · (a… texts)
      }

      # a list whose elements move along the path, matched and recursed on.
      let moved: 𝟚 list ^ {i ^ (i flip) list} transport (yea ‥ (nay ‥ (nay ‥ ∅)))

      # a function moved along it, given to map.
      let moved_function: [𝟚; 𝟚] ^ {i ^ [i flip; 𝟚]} transport {a ^ a}

      # an equation of types, got from the path, matched on.
      let cast: [@A, @B: *; p: A = B; a: A; B] ^ match p { =1 ^ a }

      let flip_=: 𝟚 = 𝟚 ^ flip ≡_to_=

      let optional: [𝟚 option; string] ^ {a some ^ a as_text, none ^ 'none '}

      let pairs: [𝟚 ∧ 𝟚; string] ^ {a ⸴ b ^ (a as_text) · (b as_text)}

      let counted: [n: ℕ; b: 𝟚; 𝟚] ^ match n {
        0      ^ b,
        m next ^ m counted (flip transport b)
      }

      yield >{·,
        moved texts,
        (yea moved_function) as_text,
        (flip_= cast yea) as_text,
        ({i ^ (i flip) option} transport (yea some)) optional,
        ({i ^ (i flip) ∧ (i flip)} transport (yea ⸴ nay)) pairs,
        (7 counted yea) as_text,
        ((moved ¨ moved_function) texts)
      }
      """

-- `homotopy/path.tung`'s lemmas compute.
libraryTests :: Library -> [Test]
libraryTests library =
  [ normalisesAll
      "a path's lemmas compute at its ends"
      (compileWith library "example.tung" "bring homotopy/path.tung bring number/natural.tung")
      [ ("0 ((3 ≡1) ≡/)", "3"),
        ("1 ((3 ≡1) ≡¨ next)", "4"),
        ("1 ((3 ≡1) ≡/)", "3"),
        ("0 ((ℕ ≡1) transport_fill 3)", "3"),
        ("1 ((ℕ ≡1) transport_fill 3)", "3"),
        ("0 ((3 ≡1) ≡· (3 ≡1))", "3"),
        ("1 ((3 ≡1) ≡· (3 ≡1))", "3"),
        ("1 (0 ((3 ≡1) ≡·_square (3 ≡1)))", "3"),
        ("1 ({_ ^ {_ ^ ℕ} path 3 3} transport (3 ≡1))", "3"),
        ("1 (0 ((3 ≡1) meet))", "3"),
        ("0 (1 ((3 ≡1) join))", "3"),
        ("1 ((3 ≡1) ≡/_≡/)", "3 ≡1"),
        ("1 ((3 ≡1) ≡1_≡·)", "3 ≡1"),
        ("1 ((3 ≡1) ≡·_≡1)", "3 ≡1")
      ],
    accepts
      "path induction proveth reversing twice and associativity"
      ( compileWith
          library
          "example.tung"
          """
          bring homotopy/path.tung
          let back: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ {_ ^ A} path a b} path ((p ≡/) ≡/) p] ^ p ≡/_≡/
          let three: [@A: *; @a: A; @b: A; @c: A; @d: A; p: {_ ^ A} path a b; q: {_ ^ A} path b c; r: {_ ^ A} path c d; {_ ^ {_ ^ A} path a d} path ((p ≡· q) ≡· r) (p ≡· (q ≡· r))] ^ p ≡·_≡· q r
          """
      ),
    -- the scrutinee is a formal coercion, whose normal form is built only
    -- if the goal hath one.
    accepts
      "matching an equality made from a path generaliseth its index"
      ( compileWith
          library
          "example.tung"
          """
          bring equal.tung
          let back: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path b a] ^ match p ≡_to_= { =1 ^ {_ ^ a} }
          """
      ),
    rejectContaining
      "a join square composeth down from one"
      "cannot unify"
      ( compile
          """
          let wrong
            : [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {i ^ {_ ^ A} path (i p) b} path p {_ ^ b}]
            ^ {i ^ {j ^ {k ^ {
              i = 0 ^ {l ^ {k = 0 ^ l p, k = 1 ^ b}} compose 1 j b,
              j = 0 ^ {l ^ {k = 0 ^ l p, k = 1 ^ b}} compose 1 i b,
              i = 1 ^ b,
              j = 1 ^ b
            }} compose 0 1 b}}
          """
      )
  ]

-- the sides of each composition below start at its base `i p`.
compositionTests :: [Test]
compositionTests =
  [ accepts "a composition joineth paths and its filler is the square between" (compile joined),
    normalisesAll
      "a composition is its side where that side's face is one"
      (compile joined)
      [ ("0 ((3 still) join (3 still))", "3"),
        ("1 ((3 still) join (3 still))", "3")
      ],
    accepts "a composition without cases hath its base's type" (compile "let same: [@A: *; a: A; A] ^ {_ ^ {}} compose 0 1 a"),
    accepts "a system's row of several equations holdeth where all hold" (compile "let corner: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; k: 𝕀; A] ^ {i ^ {j = 1, k = 0 ^ 0 p}} compose 0 1 (0 p)"),
    accepts "a face may equate two variables" (compile "let diagonal: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; k: 𝕀; A] ^ {_ ^ {j = k ^ j p}} compose 0 1 (k p)"),
    rejectContaining "a face that equateth two variables holdeth only there" "cannot unify" (compile "let wrong: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; k: 𝕀; A] ^ {_ ^ {j = k ^ j p}} compose 0 1 a"),
    accepts "a local may be named `compose`" (compile "let both: [compose: [ℕ; ℕ; ℕ]; ℕ] ^ 1 compose 2"),
    accepts
      "a face's equation bindeth no name, so a side's `=` is a use of the declaration"
      ( compile
          """
          let keep: [a: ℕ; k: 𝕀; ℕ] ^ {_ ^ {k = 0 ^ a = a}} compose 0 1 (a = a)
          let =: [ℕ; ℕ; ℕ] ^ {a, _ ^ a}
          """
      ),
    rejectContaining "a side at zero is the base on its face" "cannot unify" (compile "let wrong: [@A: *; a: A; b: A; j: 𝕀; A] ^ {_ ^ {j = 0 ^ b}} compose 0 1 a"),
    rejectContaining "sides agree where both faces hold" "cannot unify" (compile "let wrong: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; k: 𝕀; A] ^ {i ^ {j = 1 ^ i p, k = 1 ^ a}} compose 0 1 a"),
    rejectContaining "a face nameth no variable of its system" "own variable" (compile "let wrong: [@A: *; a: A; A] ^ {i ^ {i = 0 ^ a}} compose 0 1 a"),
    rejectContaining "a system's case is a face" "is a face" (compile "let wrong: [@A: *; a: A; j: 𝕀; A] ^ {_ ^ {j ≤ 0 ^ a}} compose 0 1 a"),
    rejectContaining "a composition taketh a system" "taketh a system" (compile "let wrong: [@A: *; a: A; A] ^ a compose 0 1 a"),
    accepts "a composition goeth between any two points, so to a variable one it is a path" (compile "let down: [@A: *; a: A; j: 𝕀; A] ^ {_ ^ {}} compose 1 j a\nlet back: [@A: *; a: A; {_ ^ A} path ({_ ^ {}} compose 1 0 a) a] ^ {k ^ {_ ^ {}} compose 1 k a}"),
    rejectContaining "a side at the first point is the base on its face" "cannot unify" (compile "let wrong: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; A] ^ {i ^ {j = 0 ^ i p}} compose 1 0 a"),
    rejectContaining "a composition taketh the two points it goeth between" "two points it goeth between" (compile "let wrong: [@A: *; a: A; A] ^ {_ ^ {}} compose a"),
    runs "a transport runneth by its line's type" "eval ok: 3" "yield {_ ^ ℕ} transport 3",
    runs "a transport of a function runneth at its input" "eval ok: 4" "let moved: [ℕ; ℕ] ^ {_ ^ [ℕ; ℕ]} transport {a ^ a}\nyield 4 moved",
    runs "a composition runneth to the side whose face holdeth" "eval ok: 3" "let still: [@A: *; a: A; {_ ^ A} path a a] ^ {_ ^ a}\nlet j: [@A: *; @a: A; @b: A; @c: A; p: {_ ^ A} path a b; q: {_ ^ A} path b c; {_ ^ A} path a c] ^ {i ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 1 (i p)}\nlet mid: [𝕀; ℕ] ^ {i ^ i ((3 still) j (3 still))}\nyield 0 mid"
  ]
  where
    joined =
      """
      let still: [@A: *; a: A; {_ ^ A} path a a] ^ {_ ^ a}
      let join: [@A: *; @a: A; @b: A; @c: A; p: {_ ^ A} path a b; q: {_ ^ A} path b c;
        {_ ^ A} path a c]
        ^ {i ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 1 (i p)}
      let square: [@A: *; @a: A; @b: A; @c: A; p: {_ ^ A} path a b; q: {_ ^ A} path b c;
        {i ^ {_ ^ A} path (i p) (i (p join q))} path (a still) q]
        ^ {i ^ {k ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 k (i p)}}
      """
    runs name expected source = evaluateSource source Map.empty >>= expectEq name expected

acceptedTests :: [Test]
acceptedTests =
  [ accepts "paths prove reversal, extensionality, and diagonals" (compile paths),
    normalisesAll
      "a path at an end is that end, and a reversed path is its start where reversed"
      (compile paths)
      [ ("0 (3 constant)", "3"),
        ("1 (3 constant)", "3"),
        ("0 ((3 constant) backwards)", "3")
      ],
    accepts "a local may be named `𝕀`" (compile "let pick: [𝕀: *; a: 𝕀; 𝕀] ^ a"),
    accepts "a path standeth for a function over the interval, and the tidier's η-reduction keepeth it" (compile "let line: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; 𝕀; A] ^ p"),
    accepts "a function over the interval standeth for a path between its ends" (compile "let as_path: [@A: *; f: [𝕀; A]; {_ ^ A} path (0 f) (1 f)] ^ f"),
    accepts "a path at an end hath that end's type" (compile "let start: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path (0 p) a] ^ {_ ^ a}")
  ]
  where
    paths =
      """
      let constant: [@A: *; a: A; {_ ^ A} path a a] ^ {_ ^ a}
      let backwards: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path b a]
        ^ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}
      let extensionality
        : [@A: *; @B: *; @f: [A; B]; @g: [A; B]; h: [a: A; {_ ^ B} path (a f) (a g)];
          {_ ^ [A; B]} path f g]
        ^ {i ^ {a ^ i (a h)}}
      let diagonal: [@A: *; f: [𝕀; 𝕀; A]; {_ ^ A} path (0 (0 f)) (1 (1 f))] ^ {i ^ i (i f)}
      let line: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; [𝕀; A]] ^ {i ^ i p}
      """

transportTests :: [Test]
transportTests =
  [ accepts "transport keepeth a value of a type without parameters and a type in a universe" (compileWithEquality "example.tung" "let same: [n: ℕ; ({_ ^ ℕ} transport n) = n] ^ =1\nlet kept: [A: *; ({_ ^ *} transport A) = A] ^ =1"),
    accepts "transport of a function transporteth its result at its input carried back" (compileWithEquality "example.tung" "let along: [f: [ℕ; ℕ]; ({_ ^ [ℕ; ℕ]} transport f) = f] ^ =1"),
    accepts "transport along a path of types coerceth" (compile "let carry: [@A: *; @B: *; p: {_ ^ *} path A B; A; B] ^ {a ^ {i ^ i p} transport a}"),
    accepts "coercion goeth between any two points" (compile "let back: [A: [𝕀; *]; a: 1 A; 0 A] ^ A coerce 1 0 a\nlet still: [A: [𝕀; *]; i: 𝕀; a: i A; i A] ^ A coerce i i a"),
    accepts "coercion from a point to itself is the value" (compileWithEquality "example.tung" "let same: [A: [𝕀; *]; i: 𝕀; a: i A; (A coerce i i a) = a] ^ =1"),
    accepts "a local may be named `coerce`" (compile "let coerce: [ℕ; ℕ] ^ {n ^ n}\nlet three: ℕ ^ 3 coerce"),
    rejectContaining "a line of neutral types stayeth stuck" "cannot unify" (compileWithEquality "example.tung" "let wrong: [A: [𝕀; *]; a: 0 A; (A transport a) = (A transport a)] ^ =1\nlet loose: [A: *; a: A; ({_ ^ A} transport a) = a] ^ =1"),
    rejectContaining
      "nested coercions probe distinct interval variables"
      "cannot unify"
      ( compileWithEquality
          "example.tung"
          """
          let line: [j: 𝕀; *] ^ {l ^ {_ ^ {j = 0 ^ *, j = 1 ^ *, j = l ^ *}} compose 0 1 *} coerce 0 1 ℕ
          let wrong: (({j ^ j line} transport 3) = 3) ^ =1
          """
      )
  ]

-- coercion and composition in a family without indices move a
-- constructor's fields.
familyTests :: [Test]
familyTests =
  [ accepts "coercion carrieth a constructor's field along its moving parameter" (family "let carried: [@A: *; @B: *; p: {_ ^ *} path A B; a: A; ({i ^ (i p) box} transport (a put)) = ((p transport a) put)] ^ =1"),
    accepts "coercion keepeth a constructor without fields" (family "let still: [A: *; ({_ ^ A maybe} transport none) = none] ^ =1"),
    accepts
      "coercion carrieth a later field along its type at the earlier fields"
      (family "let both: [f: [ℕ; *]; b: 3 f; ({_ ^ ℕ S f} transport (3 pair b)) = (3 pair ({_ ^ 3 f} transport b))] ^ =1"),
    rejectContaining "coercion of a family's value that is no constructor is stuck" "cannot unify" (family "let wrong: [A: *; b: A box; ({_ ^ A box} transport b) = b] ^ =1"),
    accepts
      "composition of a constructor whose sides are that constructor composeth its field"
      (family "let boxed: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; j: 𝕀; ({i ^ {j = 0 ^ (i p) put}} compose 0 1 (a put)) = (({i ^ {j = 0 ^ i p}} compose 0 1 a) put)] ^ =1"),
    accepts
      "composition of a constructor composeth a later field along its type at the earlier fields composed"
      (family "let four: ℕ S {_ ^ ℕ} ^ 3 pair 4\nlet both: [j: 𝕀; ({_ ^ {j = 0 ^ four}} compose 0 1 four) = (({_ ^ {j = 0 ^ 3}} compose 0 1 3) pair ({_ ^ {j = 0 ^ 4}} compose 0 1 4))] ^ =1"),
    rejectContaining
      "a later field whose type nameth a moving earlier field is composed heterogeneously"
      "cannot unify"
      (family "let both: [f: [ℕ; *]; b: 3 f; j: 𝕀; ({_ ^ {j = 0 ^ 3 pair b}} compose 0 1 (3 pair b)) = (3 pair ({_ ^ {j = 0 ^ b}} compose 0 1 b))] ^ =1"),
    rejectContaining
      "composition of a family with one constructor composeth each side's field, not the side"
      "cannot unify"
      (family "let wrong: [@A: *; a: A; q: {_ ^ A box} path (a put) (a put); j: 𝕀; ({i ^ {j = 0 ^ i q}} compose 0 1 (a put)) = (({_ ^ {j = 0 ^ a}} compose 0 1 a) put)] ^ =1"),
    rejectContaining
      "composition in a family of several constructors is formal, even of a constructor"
      "cannot unify"
      (family "let wrong: [j: 𝕀; ({_ ^ {j = 0 ^ 3}} compose 0 1 3) = 3] ^ =1"),
    accepts
      "elimination of a formal composition composeth in the motive"
      ( family
          """
          let size: [@A: *; m: A maybe; ℕ] ^ match m { none ^ 0, _ some ^ 1 }
          let through: [@A: *; a: A; j: 𝕀; (({_ ^ {j = 0 ^ a some}} compose 0 1 (a some)) size) = ({_ ^ {j = 0 ^ 1}} compose 0 1 1)] ^ =1
          """
      ),
    accepts
      "coercion carrieth a formal composition's base and sides"
      (family "let carried: [@A: *; @B: *; p: {_ ^ *} path A B; a: A; j: 𝕀; ({i ^ (i p) maybe} transport ({_ ^ {j = 0 ^ a some}} compose 0 1 (a some))) = ({_ ^ {j = 0 ^ (p transport a) some}} compose 0 1 ((p transport a) some))] ^ =1"),
    rejectContaining
      "coercion along an indexed family moveth a constructor's fields, then carrieth it formally along the indices left unmatched"
      "carry 1 0 (({a ^ a v2} transport v3) cons"
      (family "let shown: [@A: *; @B: *; p: {_ ^ *} path A B; a: A; ({i ^ (i p) vec 1} transport (a cons nil)) = ((p transport a) cons nil)] ^ =1"),
    -- `moved` is computed before the face maketh its two points one, so its
    -- normal form must then be the value itself.
    accepts
      "a coercion computed between two points is its value where they meet"
      ( family
          """
          let still: [@A: *; @B: *; p: {_ ^ *} path A B; r, s: 𝕀; a: r p; (s p) vec 1]
            ^ (let moved: (s p) vec 1 ^ {i ^ (i p) vec 1} coerce r s (a cons nil)
               yield {_ ^ {s = r ^ a cons nil}} compose 0 1 moved)
          """
      ),
    expectEq "a coercion's normal form keepeth its type" (Right ()) do
      program <- family "let moved: [@A: *; @B: *; p: {_ ^ *} path A B; @m: ℕ; q: {_ ^ ℕ} path 1 m; a: A; s: 𝕀; (s p) vec (s q)] ^ {i ^ (i p) vec (i q)} coerce 0 s (a cons nil)"
      sequence_
        [ normalise (sourceEnvironment program) (inferredTerm definition) >>= \term -> validate (sourceEnvironment program) definition {inferredTerm = term}
        | (symbol, definition) <- sourceDefinitions program,
          symbolName symbol == "moved"
        ],
    accepts
      "an eliminator computeth on a formal coercion by coercing in the motive"
      (family "let one: [@A: *; @B: *; p: {_ ^ *} path A B; a: A; (({i ^ (i p) vec 1} transport (a cons nil)) vec_size) = 1] ^ =1\nlet zero: [@m: ℕ; q: {_ ^ ℕ} path 0 m; (({i ^ ℕ vec (i q)} transport nil) vec_size) = 0] ^ =1"),
    accepts
      "an equality coerced along a path is matched as `=1`"
      (family "let count: [@A: *; @a: A; @b: A; a = b; ℕ] ^ {=1 ^ 3}\nlet three: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; (({i ^ a = (i p)} transport =1) count) = 3] ^ =1"),
    accepts
      "an eliminator computeth on a formal composition in an indexed family"
      (family "let empty: ℕ vec 0 ^ nil\nlet same: [j: 𝕀; (({_ ^ {j = 0 ^ empty}} compose 0 1 empty) vec_size) = ({_ ^ {j = 0 ^ 0}} compose 0 1 0)] ^ =1"),
    accepts
      "coercion carrieth a formal coercion through a square of indices"
      (family "let zero: [@A: *; @B: *; p: {_ ^ *} path A B; @m: ℕ; q: {_ ^ ℕ} path 0 m; (({i ^ (i p) vec m} transport ({k ^ A vec (k q)} transport nil)) vec_size) = 0] ^ =1")
  ]
  where
    family source =
      compileWithEquality
        "example.tung"
        ( unlines
            [ "type box: [A: *; *] { put: [A; A box] }",
              "type maybe: [A: *; *] { none: A maybe, some: [A; A maybe] }",
              "type S: [A: *; B: [A; *]; *] { pair: [a: A; a B; A S B] }",
              "type vec: [A: *; ℕ; *] { nil: A vec 0, cons: [@n: ℕ; A; A vec n; A vec (n next)] }",
              "let vec_size: [@A: *; @n: ℕ; A vec n; ℕ] ^ { nil ^ 0, _ cons _ ^ 1 }",
              source
            ]
        )

-- a glue type is its case's type on that case's face; along a glued line,
-- coercion and composition go through each case's equivalence.
glueTests :: Library -> [Test]
glueTests library =
  [ normalisesAll
      "transport along a glued path of types is the equivalence's function"
      (glued "")
      [ ("(flip glued_path) transport yea", formal (up 2) "nay"),
        ("(flip glued_path) coerce 1 0 yea", formal (up 1 ++ down) "nay"),
        ("(flip glued_path) transport ((flip glued_path) transport yea)", formal (up 4) "yea"),
        ("yea ({i ^ [i (flip glued_path); bool]} transport {a ^ a})", formal (up 1 ++ down) "nay"),
        ("yea ({i ^ [bool; i (flip glued_path)]} transport {a ^ a})", formal (up 2) "nay")
      ],
    accepts
      "a glued value is its side on its face, and unglued it is its base value"
      ( glued
          """
          let middle: [i: 𝕀; i (flip glued_path)] ^ {i = 0 ^ yea, i = 1 ^ nay} englue nay
          let ends: {i ^ i (flip glued_path)} path yea nay ^ {i ^ i middle}
          let unglued: {_ ^ bool} path nay nay ^ {i ^ (i middle) unglue}
          let composed: [i: 𝕀; i (flip glued_path)] ^ {j ^ {i = 0 ^ i middle, i = 1 ^ i middle}} compose 0 1 (i middle)
          let composed_ends: {i ^ i (flip glued_path)} path yea nay ^ {i ^ i composed}
          let composed_unglued: {_ ^ bool} path nay nay ^ {i ^ (i composed) unglue}
          """
      ),
    accepts
      "univalence turneth an equivalence into a path along which transport is its function"
      ( compileWith
          library
          "example.tung"
          """
          bring homotopy/equivalent.tung
          let law: [@A: *; @B: *; e: A ≃ B; a: A; {_ ^ B} path ((e ≃_to_≡) transport a) (a (e forth))] ^ e ≃_to_≡_transport a
          let same: {_ ^ ℕ} path ((≃1 ≃_to_≡) transport 3) ({_ ^ {}} compose 0 1 ({_ ^ {}} compose 0 1 3)) ^ {_ ^ (≃1 ≃_to_≡) transport 3}
          """
      ),
    accepts
      "univalence: ≡_to_≃ undoeth ≃_to_≡ on both sides, inverse functions are an equivalence, and the pair is one equivalence a universe up"
      ( compileWith
          library
          "example.tung"
          """
          bring homotopy/equivalent.tung
          type bool: * { yea: bool, nay: bool }
          let not: [bool; bool] ^ {yea ^ nay, nay ^ yea}
          let twice: [b: bool; {_ ^ bool} path ((b not) not) b] ^ match b {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}}
          let flip: bool ≃ bool ^ not invert_to_≃ not twice twice
          let there: {_ ^ bool ≃ bool} path ((flip ≃_to_≡) ≡_to_≃) flip ^ flip ≃_to_≡_to_≃
          let back: [p: {_ ^ *} path bool bool; {_ ^ {_ ^ *} path bool bool} path ((p ≡_to_≃) ≃_to_≡) p] ^ p ≡_to_≃_to_≡
          let moved: {_ ^ bool} path (yea (flip forth)) nay ^ {_ ^ nay}
          let single: (bool ≃ bool) ≃ ({_ ^ *} path bool bool) ^ univalence
          """
      ),
    rejectContaining
      "functions are an equivalence only with their round trips"
      "cannot unify"
      ( compileWith
          library
          "example.tung"
          """
          bring homotopy/equivalent.tung
          type bool: * { yea: bool, nay: bool }
          let not: [bool; bool] ^ {yea ^ nay, nay ^ yea}
          let wrong: bool ≃ bool ^ not invert_to_≃ not {b ^ {_ ^ b}} {b ^ {_ ^ b}}
          """
      ),
    accepts
      "a composition's side is typed only on its face, where a glue type is its case's type"
      ( glued
          """
          let middle: [i: 𝕀; i (flip glued_path)] ^ {i = 0 ^ yea, i = 1 ^ nay} englue nay
          let walled: [i: 𝕀; i (flip glued_path)] ^ {j ^ {i = 0 ^ yea, i = 1 ^ nay}} compose 0 1 (i middle)
          let walled_ends: {i ^ i (flip glued_path)} path yea nay ^ {i ^ i walled}
          """
      ),
    normalisesAll
      "composition of types glueth along its sides, so joined paths of equivalences transport by both"
      ( compileWith
          library
          "example.tung"
          ("bring homotopy/equivalent.tung\nbring homotopy/path.tung\n" ++ flipping)
      )
      [ ("((flip ≃_to_≡) ≡· (flip ≃_to_≡)) transport yea", formal (up 6) "yea"),
        ("((flip ≃_to_≡) ≡/) transport yea", formal (up 3 ++ down) "nay"),
        ("((bool ≡1) ≡· (flip ≃_to_≡)) transport yea", formal (up 4) "nay"),
        ("((flip ≃_to_≡) ≡· (bool ≡1)) transport nay", formal (up 4) "yea"),
        ("(((flip ≃_to_≡) ≡· (flip ≃_to_≡)) ≡· (flip ≃_to_≡)) transport yea", formal (up 10) "nay"),
        ("yea (((flip ≃_to_≡) coerce_≃ 0 1) forth)", formal (up 2) "nay"),
        ("nay (((flip ≃_to_≡) coerce_≃ 0 1) back)", formal (up 1 ++ down) "yea")
      ],
    runs
      "univalence runneth, the formal compositions observed as their bases"
      "eval ok: nay"
      ("bring homotopy/equivalent.tung\nbring homotopy/path.tung\n" ++ flipping ++ "yield (((flip ≃_to_≡) ≡· (flip ≃_to_≡)) ≡· (flip ≃_to_≡)) transport yea"),
    runs
      "coercion along a path of types as an equivalence runneth"
      "eval ok: nay"
      ("bring homotopy/equivalent.tung\n" ++ flipping ++ "yield yea (((flip ≃_to_≡) ≡_to_≃) forth)"),
    runs
      "univalence as one equivalence runneth there and back"
      "eval ok: nay"
      ( unlines
          [ "bring homotopy/equivalent.tung",
            "type bool: * { yea: bool, nay: bool }",
            "let not: [bool; bool] ^ {yea ^ nay, nay ^ yea}",
            "let twice: [b: bool; {_ ^ bool} path ((b not) not) b] ^ match b {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}}",
            "let flip: bool ≃ bool ^ not invert_to_≃ not twice twice",
            "yield yea (((flip (univalence forth)) (univalence back)) forth)"
          ]
      ),
    rejectContaining "a glued value's side is its base value under the equivalence" "cannot unify" (glued "let wrong: [i: 𝕀; i (flip glued_path)] ^ {i = 0 ^ yea, i = 1 ^ yea} englue nay"),
    rejectContaining "a glue type's case is an equivalence to its base" "cannot unify" (glued "let wrong: [i: 𝕀; *] ^ {i = 0 ^ not} glue bool"),
    rejectContaining "a glue type's cases agree where both faces hold" "cannot unify" (glued "let wrong: [A: *; e: A ≃ bool; i: 𝕀; *] ^ {i = 0 ^ e, i = 0 ^ ≃1} glue bool"),
    rejectContaining "only a value of a glue type is unglued" "a value of a glue type" (glued "let wrong: bool ^ yea unglue"),
    rejectContaining "a glued value needeth its glue type" "against a glue type" (glued "let wrong: bool ^ {} englue yea"),
    rejectContaining "a glued value hath one side for each case" "one side for each case" (glued "let wrong: [i: 𝕀; i (flip glued_path)] ^ {i = 0 ^ yea} englue nay"),
    runs "glue runneth by its faces" "eval ok: 3" "let wrap: [b: 𝕀; *] ^ {b = 1 ^ {a ^ a} equivalent {a ^ a} {a ^ {_ ^ a}} {_, _, p ^ p} sorry} glue ℕ\nlet wrapped: [b: 𝕀; b wrap] ^ {b = 1 ^ 3} englue 3\nyield (0 wrapped) unglue"
  ]
  where
    -- `not` is its own inverse, so `flip` is an equivalence.
    flipping =
      """
      type bool: * { yea: bool, nay: bool }
      let not: [bool; bool] ^ {yea ^ nay, nay ^ yea}
      let flip: bool ≃ bool ^ not equivalent not {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}} sorry sorry

      """
    glued source =
      compile . (flipping ++) . unlines $
        [ "let ≃1: [@B: *; B ≃ B] ^ {a ^ a} equivalent {b ^ b} {b ^ {_ ^ b}} {_, _, p ^ p} sorry",
          "let glued_path: [@A: *; @B: *; e: A ≃ B; {_ ^ *} path A B] ^ {i ^ {i = 0 ^ e, i = 1 ^ ≃1} glue B}",
          source
        ]
    runs name expected source = evaluateSource source Map.empty >>= expectEq name expected
    -- `bool` hath two constructors, so its compositions stay formal, even
    -- those of empty systems that coercion into a glue type maketh.
    formal ends value = foldr (\(from, to) inner -> "{_ ^ {}} compose " ++ from ++ " " ++ to ++ " (" ++ inner ++ ")") value ends
    up count = replicate count ("0", "1")
    down = [("1", "0")]

-- a higher inductive type's path constructor is induced as a path between
-- the point methods, and coerced through its ends.
higherTests :: [Test]
higherTests =
  [ accepts
      "a path constructor's method is a path between the point methods, and induction computeth on it"
      ( higher
          """
          let around: [circle; ℕ] ^ {c ^ {_: circle ^ ℕ} recur circle 0 {_ ^ 0} c}
          let still: {_ ^ ℕ} path 0 0 ^ {i ^ (i loop) around}
          let self: [circle; circle] ^ {c ^ {_: circle ^ circle} recur circle base loop c}
          let same: {_ ^ ({_ ^ circle} path base base)} path {i ^ (i loop) self} loop ^ {_ ^ loop}
          let wind: [@A: *; s: A suspension; circle] ^ {_: A suspension ^ circle} recur suspension base base {_ ^ loop} s
          let wound: {_ ^ ({_ ^ circle} path base base)} path {i ^ (i (3 meridian)) wind} loop ^ {_ ^ loop}
          """
      ),
    accepts
      "a recursive field of a path constructor is an end, taken by its hypothesis"
      ( higher
          """
          let map: [@A: *; @B: *; f: [A; B]; t: A truncate; B truncate] ^ {_: A truncate ^ B truncate} recur truncate {a ^ (a f) inside} {_, a, _, b ^ {i ^ i (a squash b)}} t
          let squashed: [@A: *; @B: *; f: [A; B]; a: A truncate; b: A truncate; {_ ^ ({_ ^ B truncate} path (a (f map)) (b (f map)))} path {i ^ (i (a squash b)) (f map)} ((a (f map)) squash (b (f map)))] ^ {_ ^ (a (f map)) squash (b (f map))}
          """
      ),
    accepts
      "coercion of a path constructor at a point composeth back through its ends"
      (higher "let moved: [i: 𝕀; {_ ^ ℕ suspension} path ({_ ^ ℕ suspension} transport (i (3 meridian))) ({_ ^ {i = 0 ^ north, i = 1 ^ south}} compose 1 0 (i (3 meridian)))] ^ {_ ^ {_ ^ ℕ suspension} transport (i (3 meridian))}"),
    rejectContaining "a path constructor's method goeth between the point methods" "cannot unify 1 with 0" (higher "let wrong: [circle; ℕ] ^ {c ^ {_: circle ^ ℕ} recur circle 0 {_ ^ 1} c}"),
    accepts
      "a match row of a path constructor bindeth its points, and computeth as its method"
      ( higher
          """
          let around: [circle; ℕ] ^ {base ^ 0, i loop ^ 0}
          let still: {_ ^ ℕ} path 0 0 ^ {i ^ (i loop) around}
          let map: [@A: *; @B: *; f: [A; B]; t: A truncate; B truncate] ^ match t {a inside ^ (a f) inside, i (a squash b) ^ i ((f map a) squash (f map b))}
          let squashed: [@A: *; @B: *; f: [A; B]; a: A truncate; b: A truncate; {_ ^ ({_ ^ B truncate} path (f map a) (f map b))} path {i ^ f map (i (a squash b))} ((f map a) squash (f map b))] ^ {_ ^ (f map a) squash (f map b)}
          let constant: [circle; ℕ] ^ {base ^ 0, _ ^ 0}
          """
      ),
    accepts "a match row of a square bindeth both points" (squares "let level: [sphere; ℕ] ^ {north ^ 0, j (i surface) ^ 0}"),
    accepts
      "a match on a type with path constructors reverteth an input whose type nameth the matched value"
      ( higher
          """
          type tag: [circle; *] { tagged: [c: circle; c tag] }
          let keep: [c: circle; t: c tag; c tag] ^ match c {base ^ t, i loop ^ t}
          let size: [c: circle; t: c tag; ℕ] ^ match c {base ^ 3, i loop ^ 3}
          let same: [c: circle; t: c tag; {_ ^ ℕ} path (c size t) 3] ^ match c {base ^ {_ ^ 3}, i loop ^ {_ ^ 3}}
          """
      ),
    rejectContaining "a reverted input's path row goeth between the point rows" "cannot unify 4 with 3" (higher "type tag: [circle; *] { tagged: [c: circle; c tag] }\nlet wrong: [c: circle; t: c tag; ℕ] ^ match c {base ^ 3, i loop ^ 4}"),
    rejectContaining
      "an index of a type with path constructors is not matched by its constructors"
      "a type with path constructors"
      (higher "type tag: [circle; *] { tagged: [c: circle; c tag] }\nlet wrong: [t: base tag; circle] ^ match t {d tagged ^ d}"),
    rejectContaining "a match row of a path constructor goeth between the point rows" "cannot unify 1 with 0" (higher "let wrong: [circle; ℕ] ^ {base ^ 0, i loop ^ 1}"),
    rejectContaining "a match row of a path constructor taketh its points" "taketh its points, as `i loop`" (higher "let wrong: [circle; ℕ] ^ {base ^ 0, loop ^ 0}"),
    rejectContaining "a match row of a square taketh two points" "a pattern of surface taketh 2 points" (squares "let wrong: [sphere; ℕ] ^ {north ^ 0, i surface ^ {_ ^ 0}}"),
    rejectContaining "the rows of one path constructor name each point alike" "must name each point alike" (higher "let wrong: [circle; circle] ^ {base ^ base, i loop ^ i loop, j loop ^ j loop}"),
    accepts
      "an indexed path constructor's method is a path over the motive at its indices"
      ( compile
          """
          type spot: [ℕ; *] {
            here: [n: ℕ; n spot],
            turn: [n: ℕ; {_ ^ n spot} path (n here) (n here)]
          }
          let size: [@n: ℕ; s: n spot; ℕ] ^ {_, _ ^ ℕ} recur spot {m ^ m} {m ^ {_ ^ m}} n s
          let turned: {_ ^ ℕ} path 3 3 ^ {i ^ (i (3 turn)) size}
          """
      ),
    accepts
      "along an indexed family whose parameters stay put, coercion is formal, so an eliminator computeth through a path constructor at any point"
      ( spot
          """
          let value: [i: 𝕀; ℕ] ^ ({_ ^ 3 spot} transport (i (3 turn))) size
          let still: [i: 𝕀; {_ ^ ℕ} path (i value) 3] ^ {_ ^ 3}
          let moved: [@n: ℕ; @m: ℕ; p: {_ ^ ℕ} path n m; i: 𝕀; {_ ^ ℕ} path (({j ^ (j p) spot} transport (i (n turn))) size) (({j ^ (j p) spot} transport (n here)) size)]
            ^ {_ ^ ({j ^ (j p) spot} transport (n here)) size}
          """
      ),
    rejectContaining "a formal coercion keepeth its value" "cannot unify" (spot "let wrong: [i: 𝕀; {_ ^ ℕ} path (({_ ^ 3 spot} transport (i (3 turn))) size) 4] ^ {_ ^ 4}"),
    -- along moving parameters and indices, a path constructor at a point is
    -- a composition formal in its indices too, so an eliminator computeth
    -- through it, and at its ends it is those ends coerced.
    accepts
      "an indexed path constructor is coerced along moving parameters"
      ( compile
          """
          type marked: [A: *; ℕ; *] {
            mark: [n: ℕ; A; A marked n],
            join: [n: ℕ; a: A; b: A; {_ ^ A marked n} path (n mark a) (n mark b)]
          }
          let count: [@A: *; @n: ℕ; s: A marked n; ℕ] ^ {_, _ ^ ℕ} recur marked {_, _ ^ 1} {_, _, _ ^ {_ ^ 1}} n s
          let computed
            : [@A: *; @B: *; p: {_ ^ *} path A B; @n: ℕ; @m: ℕ; q: {_ ^ ℕ} path n m; a: A; b: A; i: 𝕀;
              {_ ^ ℕ} path (({j ^ (j p) marked (j q)} transport (i (n join a b))) count) ({_ ^ {i = 0 ^ 1, i = 1 ^ 1}} compose 1 0 1)]
            ^ {_ ^ {_ ^ {i = 0 ^ 1, i = 1 ^ 1}} compose 1 0 1}
          let ends
            : [@A: *; @B: *; p: {_ ^ *} path A B; @n: ℕ; @m: ℕ; q: {_ ^ ℕ} path n m; a: A; b: A;
              {_ ^ (1 p) marked m} path ({j ^ (j p) marked (j q)} transport (n mark a)) ({j ^ (j p) marked (j q)} transport (n mark b))]
            ^ {i ^ {j ^ (j p) marked (j q)} transport (i (n join a b))}
          """
      ),
    accepts
      "a mutual path constructor's ends may hold a peer's fields"
      ( compile
          """
          type a_side: * {
            a_base: a_side,
            a_hop: [b_side; a_side],
            a_back: [b: b_side; {_ ^ a_side} path a_base (b a_hop)]
          }
          type b_side: * {
            b_base: b_side,
            b_hop: [a_side; b_side]
          }
          let count: [a_side; ℕ] ^ {_ ^ ℕ} recur a_side {_ ^ ℕ} 0 {_, _ ^ 0} {_, _ ^ {_ ^ 0}} 0 {_, n ^ n}
          let hopped: {_ ^ ℕ} path 0 0 ^ {i ^ (i (b_base a_back)) count}
          """
      ),
    accepts
      "a square's method is a square over the motive, and induction computeth on it"
      ( squares
          """
          let map: [@A: *; @B: *; f: [A; B]; t: A set_truncate; B set_truncate] ^ {_: A set_truncate ^ B set_truncate} recur set_truncate {a ^ (a f) hold} {_, a, _, b, _, p, _, q ^ a flat b p q} t
          let computed
            : [@A: *; @B: *; f: [A; B]; a: A set_truncate; b: A set_truncate; p: {_ ^ A set_truncate} path a b; q: {_ ^ A set_truncate} path a b;
              {_ ^ {_ ^ {_ ^ B set_truncate} path (f map a) (f map b)} path {k ^ f map (k p)} {k ^ f map (k q)}} path {i ^ {j ^ f map (j (i (a flat b p q)))}} {i ^ {j ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))}}]
            ^ {_ ^ {i ^ {j ^ f map (j (i (a flat b p q)))}}}
          let same: [torus; torus] ^ {t ^ {_: torus ^ torus} recur torus point around across face t}
          let same_face: {_ ^ {i ^ {_ ^ torus} path (i around) (i around)} path across across} path {i ^ {j ^ (j (i face)) same}} face ^ {_ ^ face}
          let flat_sphere: [sphere; sphere] ^ {s ^ {_: sphere ^ sphere} recur sphere north {_ ^ {_ ^ north}} s}
          """
      ),
    accepts
      "coercion of a square agreeth with coercion of its sides"
      ( compile
          """
          type sheet: [A: *; *] {
            corner: A sheet,
            edge: [a: A; {_ ^ A sheet} path corner corner],
            fold: [a: A; {i ^ {_ ^ A sheet} path (i (a edge)) corner} path (a edge) {_ ^ corner}]
          }
          let moved
            : {i ^ {_ ^ ℕ sheet} path ({_ ^ ℕ sheet} transport (i (3 edge))) ({_ ^ ℕ sheet} transport corner)}
              path {j ^ {_ ^ ℕ sheet} transport (j (3 edge))} {_ ^ {_ ^ ℕ sheet} transport corner}
            ^ {i ^ {j ^ {_ ^ ℕ sheet} transport (j (i (3 fold)))}}
          """
      ),
    accepts
      "a square's match row recurreth through a path field at a point by that field's hypothesis"
      ( squares
          """
          let map: [@A: *; @B: *; f: [A; B]; t: A set_truncate; B set_truncate] ^ match t {
            a hold ^ (a f) hold,
            j (i (a flat b p q)) ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))
          }
          let computed
            : [@A: *; @B: *; f: [A; B]; a: A set_truncate; b: A set_truncate; p: {_ ^ A set_truncate} path a b; q: {_ ^ A set_truncate} path a b;
              {_ ^ {_ ^ {_ ^ B set_truncate} path (f map a) (f map b)} path {k ^ f map (k p)} {k ^ f map (k q)}} path {i ^ {j ^ f map (j (i (a flat b p q)))}} {i ^ {j ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))}}]
            ^ {_ ^ {i ^ {j ^ f map (j (i (a flat b p q)))}}}
          """
      ),
    rejectContaining
      "a match row recurreth only through a path field, not a path built in the row"
      "direct child"
      ( squares
          """
          let wrong: [@A: *; t: A set_truncate; A set_truncate] ^ match t {
            a hold ^ a hold,
            j (i (a flat b p q)) ^ j (i ((a wrong) flat (b wrong) {k ^ (k (i (a flat b p q))) wrong} {k ^ (k q) wrong}))
          }
          """
      ),
    runs
      "a square's match row runneth at its ends"
      "eval ok: (4 hold)"
      ( unlines
          [ "type set_truncate: [A: *; *] {",
            "  hold: [A; A set_truncate],",
            "  flat: [a: A set_truncate; b: A set_truncate; p: {_ ^ A set_truncate} path a b; q: {_ ^ A set_truncate} path a b; {_ ^ {_ ^ A set_truncate} path a b} path p q]",
            "}",
            "let map: [@A: *; @B: *; f: [A; B]; t: A set_truncate; B set_truncate] ^ match t {",
            "  a hold ^ (a f) hold,",
            "  j (i (a flat b p q)) ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))",
            "}",
            "let p: {_ ^ ℕ set_truncate} path (3 hold) (3 hold) ^ {_ ^ 3 hold}",
            "yield {a ^ a next} map (1 (0 ((3 hold) flat (3 hold) p p)))"
          ]
      ),
    rejectContaining "a square's method is a square between the path methods" "cannot unify" (squares "let wrong: [ℕ set_truncate; ℕ set_truncate] ^ {t ^ {_: ℕ set_truncate ^ ℕ set_truncate} recur set_truncate {a ^ a hold} {_, a, _, b, _, p, _, q ^ a flat b q p} t}"),
    rejectContaining "a path constructor's ends name earlier constructors" "unknown name 'base'" (compile "type circle: * {\n  loop: {_ ^ circle} path base base,\n  base: circle\n}"),
    rejectContaining "a path constructor's type stayeth put along its path" "must remain uniform" (compile "type moving: [A: *; *] {\n  point: A moving,\n  bend: [p: {_ ^ *} path A A; {i ^ (i p) moving} path point point]\n}"),
    rejectContaining "a path field taketh no inputs" "a path field cannot take inputs" (compile "type many: * {\n  one: many,\n  two: many,\n  all: [f: [ℕ; {_ ^ many} path one two]; many]\n}"),
    rejectContaining "a path constructor's type recurreth through no container" "cannot recur through a container" (compile "type row: [A: *; *] {\n  stop: A row,\n  more: [A; A row; A row]\n}\ntype tree: * {\n  leaf: tree,\n  node: [tree row; tree],\n  twist: {_ ^ tree} path leaf leaf\n}"),
    rejectContaining "a type recurreth through no container with a path constructor" "cannot recur through a container" (higher "type tree: * {\n  leaf: tree,\n  node: [tree truncate; tree]\n}"),
    runs "a square at its ends runneth as its sides" "eval ok: 0" (squaresSource ++ "\nlet count: [sphere; ℕ] ^ {s ^ {_: sphere ^ ℕ} recur sphere 0 {_ ^ {_ ^ 0}} s}\nyield (1 (0 surface)) count"),
    runs "a path constructor at an end runneth as that end" "eval ok: 0" (higherSource ++ "\nlet around: [circle; ℕ] ^ {c ^ {_: circle ^ ℕ} recur circle 0 {_ ^ 0} c}\nyield (0 loop) around"),
    runs "a path constructor runneth at a point as its end" "eval ok: 0" (higherSource ++ "\nlet around: [circle; ℕ] ^ {c ^ {_: circle ^ ℕ} recur circle 0 {_ ^ 0} c}\nlet middle: [𝕀; ℕ] ^ {i ^ (i loop) around}\nyield 0 middle")
  ]
  where
    higher source = compile (higherSource ++ "\n" ++ source)
    higherSource =
      """
      type circle: * {
        base: circle,
        loop: {_ ^ circle} path base base
      }
      type suspension: [A: *; *] {
        north: A suspension,
        south: A suspension,
        meridian: [a: A; {_ ^ A suspension} path north south]
      }
      type truncate: [A: *; *] {
        inside: [A; A truncate],
        squash: [a: A truncate; b: A truncate; {_ ^ A truncate} path a b]
      }
      """
    spot source =
      compile . unlines $
        [ "type spot: [ℕ; *] {",
          "  here: [n: ℕ; n spot],",
          "  turn: [n: ℕ; {_ ^ n spot} path (n here) (n here)]",
          "}",
          "let size: [@n: ℕ; s: n spot; ℕ] ^ {_, _ ^ ℕ} recur spot {m ^ m} {m ^ {_ ^ m}} n s",
          source
        ]
    squares source = compile (squaresSource ++ "\n" ++ source)
    squaresSource =
      """
      type set_truncate: [A: *; *] {
        hold: [A; A set_truncate],
        flat: [a: A set_truncate; b: A set_truncate; p: {_ ^ A set_truncate} path a b; q: {_ ^ A set_truncate} path a b; {_ ^ {_ ^ A set_truncate} path a b} path p q]
      }
      type torus: * {
        point: torus,
        around: {_ ^ torus} path point point,
        across: {_ ^ torus} path point point,
        face: {i ^ {_ ^ torus} path (i around) (i around)} path across across
      }
      type sphere: * {
        north: sphere,
        surface: {_ ^ {_ ^ sphere} path north north} path {_ ^ north} {_ ^ north}
      }
      """
    runs name expected source = evaluateSource source Map.empty >>= expectEq name expected

rejectedTests :: [Test]
rejectedTests =
  [ rejectContaining "a path's ends are its body's" "cannot unify" (compile "let wrong: [@A: *; a: A; b: A; {_ ^ A} path a b] ^ {_ ^ a}"),
    rejectContaining "a reversed path swappeth its ends" "cannot unify" (compile "let wrong: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path a b] ^ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}"),
    rejectContaining "reversing twice is the path only up to a square" "cannot unify" (compile "let back: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path b a] ^ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}\nlet twice: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ {_ ^ A} path a b} path ((p back) back) p] ^ {_ ^ p}"),
    rejectContaining "the interval hath no meet, join, or reversal" "unknown name" (compile "let wrong: [@A: *; @a: A; @b: A; p: {_ ^ A} path a b; {_ ^ A} path a b] ^ {i ^ (i ⊓ i) p}"),
    rejectContaining "the interval is no value" "only the input of a function" (compile "let wrong: [𝕀; *] ^ {i ^ 𝕀}"),
    rejectContaining "the interval is no type" "only the input of a function" (compile "let wrong: 𝕀 ^ 0"),
    rejectContaining "a path is applied at an interval value" "cannot unify" (compile "let wrong: [@A: *; @a: A; p: {_ ^ A} path a a; A] ^ a p"),
    rejectContaining "an interval value is no other value" "cannot unify 𝕀 with natural~ℕ" (compile "let wrong: [i: 𝕀; ℕ] ^ i"),
    rejectContaining "a function standeth for a path only between its own ends" "cannot unify" (compile "let wrong: [@A: *; f: [𝕀; A]; {_ ^ A} path (0 f) (0 f)] ^ f"),
    rejectContaining "a path's input is an interval variable" "of type 𝕀" (compile "let wrong: [@A: *; a: A; {_ ^ A} path a a] ^ {i: ℕ ^ a}")
  ]

compile :: String -> Either String SourceProgram
compile = compileSource (SourceModule "example.tung")
