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
import Tung.Source (SourceProgram)

group :: IO [Test]
group = do
  library <- loadLibrary ["type/path.tung", "type/equivalent.tung"]
  pure (acceptedTests ++ transportTests ++ familyTests ++ compositionTests ++ glueTests library ++ higherTests ++ libraryTests library ++ rejectedTests)

-- `type/path.tung`'s lemmas compute.
libraryTests :: Library -> [Test]
libraryTests library =
  [ normalisesAll
      "a path's lemmas compute at its ends"
      (compileWith library "example.tung" "bring type/path.tung")
      [ ("0 ((3 constant) symmetry)", "3"),
        ("1 (next leibnitz (3 constant))", "4"),
        ("1 ((3 constant) symmetry)", "3"),
        ("0 ((ℕ constant) transport_fill 3)", "3"),
        ("1 ((ℕ constant) transport_fill 3)", "3"),
        ("0 ((3 constant) transit (3 constant))", "3"),
        ("1 ((3 constant) transit (3 constant))", "3"),
        ("1 (0 ((3 constant) transit_square (3 constant)))", "3"),
        ("1 ({_ ^ {_ ^ ℕ} path 3 3} transport (3 constant))", "3"),
        ("1 (0 ((3 constant) meet))", "3"),
        ("0 (1 ((3 constant) join))", "3"),
        ("1 ((3 constant) symmetry_symmetry)", "3 constant"),
        ("1 ((3 constant) constant_transit)", "3 constant"),
        ("1 ((3 constant) transit_constant)", "3 constant")
      ],
    accepts
      "path induction proveth reversing twice and associativity"
      ( compileWith
          library
          "example.tung"
          """
          bring type/path.tung
          let back: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ {_ ^ α} path a b} path ((p symmetry) symmetry) p] ≔ p symmetry_symmetry
          let three: [@α: *, @a: α, @b: α, @c: α, @d: α, p: {_ ^ α} path a b, q: {_ ^ α} path b c, r: {_ ^ α} path c d, {_ ^ {_ ^ α} path a d} path ((p transit q) transit r) (p transit (q transit r))] ≔ p transit_transit q r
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
          bring is.tung
          let back: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path b a] ≔ match p path_to_= { reflect ^ {_ ^ a} }
          """
      ),
    rejectContaining
      "a join square composeth down from one"
      "cannot unify"
      ( compile
          """
          let wrong
            : [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {i ^ {_ ^ α} path (i p) b} path p {_ ^ b}]
            ≔ {i ^ {j ^ {k ^ {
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
    accepts "a composition without cases hath its base's type" (compile "let same: [@α: *, a: α, α] ≔ {_ ^ {}} compose 0 1 a"),
    accepts "a system's row of several equations holdeth where all hold" (compile "let corner: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, k: 𝕀, α] ≔ {i ^ {j = 1, k = 0 ^ 0 p}} compose 0 1 (0 p)"),
    accepts "a face may equate two variables" (compile "let diagonal: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, k: 𝕀, α] ≔ {_ ^ {j = k ^ j p}} compose 0 1 (k p)"),
    rejectContaining "a face that equateth two variables holdeth only there" "cannot unify" (compile "let wrong: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, k: 𝕀, α] ≔ {_ ^ {j = k ^ j p}} compose 0 1 a"),
    accepts "a local may be named `compose`" (compile "let both: [compose: [ℕ, ℕ, ℕ], ℕ] ≔ 1 compose 2"),
    accepts
      "a face's equation bindeth no name, so a side's `=` is a use of the declaration"
      ( compile
          """
          let keep: [a: ℕ, k: 𝕀, ℕ] ≔ {_ ^ {k = 0 ^ a = a}} compose 0 1 (a = a)
          let =: [ℕ, ℕ, ℕ] ≔ {a, _ ^ a}
          """
      ),
    rejectContaining "a side at zero is the base on its face" "cannot unify" (compile "let wrong: [@α: *, a: α, b: α, j: 𝕀, α] ≔ {_ ^ {j = 0 ^ b}} compose 0 1 a"),
    rejectContaining "sides agree where both faces hold" "cannot unify" (compile "let wrong: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, k: 𝕀, α] ≔ {i ^ {j = 1 ^ i p, k = 1 ^ a}} compose 0 1 a"),
    rejectContaining "a face nameth no variable of its system" "own variable" (compile "let wrong: [@α: *, a: α, α] ≔ {i ^ {i = 0 ^ a}} compose 0 1 a"),
    rejectContaining "a system's case is a face" "is a face" (compile "let wrong: [@α: *, a: α, j: 𝕀, α] ≔ {_ ^ {j ≤ 0 ^ a}} compose 0 1 a"),
    rejectContaining "a composition taketh a system" "taketh a system" (compile "let wrong: [@α: *, a: α, α] ≔ a compose 0 1 a"),
    accepts "a composition goeth between any two points, so to a variable one it is a path" (compile "let down: [@α: *, a: α, j: 𝕀, α] ≔ {_ ^ {}} compose 1 j a\nlet back: [@α: *, a: α, {_ ^ α} path ({_ ^ {}} compose 1 0 a) a] ≔ {k ^ {_ ^ {}} compose 1 k a}"),
    rejectContaining "a side at the first point is the base on its face" "cannot unify" (compile "let wrong: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, α] ≔ {i ^ {j = 0 ^ i p}} compose 1 0 a"),
    rejectContaining "a composition taketh the two points it goeth between" "two points it goeth between" (compile "let wrong: [@α: *, a: α, α] ≔ {_ ^ {}} compose a"),
    rejectContaining "a filler is a composition to a variable point, not a primitive" "unknown name 'fill'" (compile "let wrong: [@α: *, a: α, {_ ^ α} path a a] ≔ {_ ^ {}} fill 0 a"),
    runs "a transport runneth by its line's type" "eval ok: 3" "yield {_ ^ ℕ} transport 3",
    runs "a transport of a function runneth at its input" "eval ok: 4" "let moved: [ℕ, ℕ] ≔ {_ ^ [ℕ, ℕ]} transport {a ^ a}\nyield 4 moved",
    runs "a composition runneth to the side whose face holdeth" "eval ok: 3" "let still: [@α: *, a: α, {_ ^ α} path a a] ≔ {_ ^ a}\nlet j: [@α: *, @a: α, @b: α, @c: α, p: {_ ^ α} path a b, q: {_ ^ α} path b c, {_ ^ α} path a c] ≔ {i ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 1 (i p)}\nlet mid: [𝕀, ℕ] ≔ {i ^ i ((3 still) j (3 still))}\nyield 0 mid"
  ]
  where
    joined =
      """
      let still: [@α: *, a: α, {_ ^ α} path a a] ≔ {_ ^ a}
      let join: [@α: *, @a: α, @b: α, @c: α, p: {_ ^ α} path a b, q: {_ ^ α} path b c,
        {_ ^ α} path a c]
        ≔ {i ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 1 (i p)}
      let square: [@α: *, @a: α, @b: α, @c: α, p: {_ ^ α} path a b, q: {_ ^ α} path b c,
        {i ^ {_ ^ α} path (i p) (i (p join q))} path (a still) q]
        ≔ {i ^ {k ^ {j ^ {i = 0 ^ a, i = 1 ^ j q}} compose 0 k (i p)}}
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
    accepts "a local may be named `𝕀`" (compile "let pick: [𝕀: *, a: 𝕀, 𝕀] ≔ a"),
    accepts "a path standeth for a function over the interval, and the tidier's η-reduction keepeth it" (compile "let line: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, 𝕀, α] ≔ p"),
    accepts "a function over the interval standeth for a path between its ends" (compile "let as_path: [@α: *, f: [𝕀, α], {_ ^ α} path (0 f) (1 f)] ≔ f"),
    accepts "a path at an end hath that end's type" (compile "let start: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path (0 p) a] ≔ {_ ^ a}")
  ]
  where
    paths =
      """
      let constant: [@α: *, a: α, {_ ^ α} path a a] ≔ {_ ^ a}
      let backwards: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path b a]
        ≔ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}
      let extensionality
        : [@α: *, @β: *, @f: [α, β], @g: [α, β], h: [a: α, {_ ^ β} path (a f) (a g)],
          {_ ^ [α, β]} path f g]
        ≔ {i ^ {a ^ i (a h)}}
      let diagonal: [@α: *, f: [𝕀, 𝕀, α], {_ ^ α} path (0 (0 f)) (1 (1 f))] ≔ {i ^ i (i f)}
      let line: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, [𝕀, α]] ≔ {i ^ i p}
      """

transportTests :: [Test]
transportTests =
  [ accepts "transport keepeth a value of a type without parameters and a type in a universe" (compileWithEquality "example.tung" "let same: [n: ℕ, ({_ ^ ℕ} transport n) = n] ≔ reflect\nlet kept: [α: *, ({_ ^ *} transport α) = α] ≔ reflect"),
    accepts "transport of a function transporteth its result at its input carried back" (compileWithEquality "example.tung" "let along: [f: [ℕ, ℕ], ({_ ^ [ℕ, ℕ]} transport f) = f] ≔ reflect"),
    accepts "transport along a path of types coerceth" (compile "let carry: [@α: *, @β: *, p: {_ ^ *} path α β, α, β] ≔ {a ^ {i ^ i p} transport a}"),
    accepts "coercion goeth between any two points" (compile "let back: [α: [𝕀, *], a: 1 α, 0 α] ≔ α coerce 1 0 a\nlet still: [α: [𝕀, *], i: 𝕀, a: i α, i α] ≔ α coerce i i a"),
    accepts "coercion from a point to itself is the value" (compileWithEquality "example.tung" "let same: [α: [𝕀, *], i: 𝕀, a: i α, (α coerce i i a) = a] ≔ reflect"),
    accepts "a local may be named `coerce`" (compile "let coerce: [ℕ, ℕ] ≔ {n ^ n}\nlet three: ℕ ≔ 3 coerce"),
    rejectContaining "a line of neutral types stayeth stuck" "cannot unify" (compileWithEquality "example.tung" "let wrong: [α: [𝕀, *], a: 0 α, (α transport a) = (α transport a)] ≔ reflect\nlet loose: [α: *, a: α, ({_ ^ α} transport a) = a] ≔ reflect"),
    rejectContaining
      "nested coercions probe distinct interval variables"
      "cannot unify"
      ( compileWithEquality
          "example.tung"
          """
          let line: [j: 𝕀, *] ≔ {l ^ {_ ^ {j = 0 ^ *, j = 1 ^ *, j = l ^ *}} compose 0 1 *} coerce 0 1 ℕ
          let wrong: (({j ^ j line} transport 3) = 3) ≔ reflect
          """
      )
  ]

-- coercion and composition in a family without indices move a
-- constructor's fields.
familyTests :: [Test]
familyTests =
  [ accepts "coercion carrieth a constructor's field along its moving parameter" (family "let carried: [@α: *, @β: *, p: {_ ^ *} path α β, a: α, ({i ^ (i p) box} transport (a put)) = ((p transport a) put)] ≔ reflect"),
    accepts "coercion keepeth a constructor without fields" (family "let still: [α: *, ({_ ^ α maybe} transport none) = none] ≔ reflect"),
    accepts
      "coercion carrieth a later field along its type at the earlier fields"
      (family "let both: [f: [ℕ, *], b: 3 f, ({_ ^ ℕ σ f} transport (3 pair b)) = (3 pair ({_ ^ 3 f} transport b))] ≔ reflect"),
    rejectContaining "coercion of a family's value that is no constructor is stuck" "cannot unify" (family "let wrong: [α: *, b: α box, ({_ ^ α box} transport b) = b] ≔ reflect"),
    accepts
      "composition of a constructor whose sides are that constructor composeth its field"
      (family "let boxed: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, j: 𝕀, ({i ^ {j = 0 ^ (i p) put}} compose 0 1 (a put)) = (({i ^ {j = 0 ^ i p}} compose 0 1 a) put)] ≔ reflect"),
    accepts
      "composition of a constructor composeth a later field along its type at the earlier fields composed"
      (family "let four: ℕ σ {_ ^ ℕ} ≔ 3 pair 4\nlet both: [j: 𝕀, ({_ ^ {j = 0 ^ four}} compose 0 1 four) = (({_ ^ {j = 0 ^ 3}} compose 0 1 3) pair ({_ ^ {j = 0 ^ 4}} compose 0 1 4))] ≔ reflect"),
    rejectContaining
      "a later field whose type nameth a moving earlier field is composed heterogeneously"
      "cannot unify"
      (family "let both: [f: [ℕ, *], b: 3 f, j: 𝕀, ({_ ^ {j = 0 ^ 3 pair b}} compose 0 1 (3 pair b)) = (3 pair ({_ ^ {j = 0 ^ b}} compose 0 1 b))] ≔ reflect"),
    rejectContaining
      "composition of a family with one constructor composeth each side's field, not the side"
      "cannot unify"
      (family "let wrong: [@α: *, a: α, q: {_ ^ α box} path (a put) (a put), j: 𝕀, ({i ^ {j = 0 ^ i q}} compose 0 1 (a put)) = (({_ ^ {j = 0 ^ a}} compose 0 1 a) put)] ≔ reflect"),
    rejectContaining
      "composition in a family of several constructors is formal, even of a constructor"
      "cannot unify"
      (family "let wrong: [j: 𝕀, ({_ ^ {j = 0 ^ 3}} compose 0 1 3) = 3] ≔ reflect"),
    accepts
      "elimination of a formal composition composeth in the motive"
      ( family
          """
          let size: [@α: *, m: α maybe, ℕ] ≔ match m { none ^ 0, _ some ^ 1 }
          let through: [@α: *, a: α, j: 𝕀, (({_ ^ {j = 0 ^ a some}} compose 0 1 (a some)) size) = ({_ ^ {j = 0 ^ 1}} compose 0 1 1)] ≔ reflect
          """
      ),
    accepts
      "coercion carrieth a formal composition's base and sides"
      (family "let carried: [@α: *, @β: *, p: {_ ^ *} path α β, a: α, j: 𝕀, ({i ^ (i p) maybe} transport ({_ ^ {j = 0 ^ a some}} compose 0 1 (a some))) = ({_ ^ {j = 0 ^ (p transport a) some}} compose 0 1 ((p transport a) some))] ≔ reflect"),
    rejectContaining
      "coercion along an indexed family moveth a constructor's fields, then carrieth it formally along the indices left unmatched"
      "unify {a ^ v1 vec ({b ^ {a = 0 ^ 1, a = 1 ^ 1}} compose 0 1 1)} carry 0 1 (({a ^ a v2} transport v3) cons ({a ^ v1 vec ({b ^ {a = 0 ^ 0, a = 1 ^ 0}} compose 0 1 0)} carry 0 1 nil))"
      (family "let shown: [@α: *, @β: *, p: {_ ^ *} path α β, a: α, ({i ^ (i p) vec 1} transport (a cons nil)) = ((p transport a) cons nil)] ≔ reflect"),
    accepts
      "an eliminator computeth on a formal coercion by coercing in the motive"
      (family "let one: [@α: *, @β: *, p: {_ ^ *} path α β, a: α, (({i ^ (i p) vec 1} transport (a cons nil)) vec_size) = 1] ≔ reflect\nlet zero: [@m: ℕ, q: {_ ^ ℕ} path 0 m, (({i ^ ℕ vec (i q)} transport nil) vec_size) = 0] ≔ reflect"),
    accepts
      "an equality coerced along a path is matched as `reflect`"
      (family "let count: [@α: *, @a: α, @b: α, a = b, ℕ] ≔ {reflect ^ 3}\nlet three: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, (({i ^ a = (i p)} transport reflect) count) = 3] ≔ reflect"),
    accepts
      "an eliminator computeth on a formal composition in an indexed family"
      (family "let empty: ℕ vec 0 ≔ nil\nlet same: [j: 𝕀, (({_ ^ {j = 0 ^ empty}} compose 0 1 empty) vec_size) = ({_ ^ {j = 0 ^ 0}} compose 0 1 0)] ≔ reflect"),
    accepts
      "coercion carrieth a formal coercion through a square of indices"
      (family "let zero: [@α: *, @β: *, p: {_ ^ *} path α β, @m: ℕ, q: {_ ^ ℕ} path 0 m, (({i ^ (i p) vec m} transport ({k ^ α vec (k q)} transport nil)) vec_size) = 0] ≔ reflect")
  ]
  where
    family source =
      compileWithEquality
        "example.tung"
        ( unlines
            [ "type box: [α: *, *] { put: [α, α box] }",
              "type maybe: [α: *, *] { none: α maybe, some: [α, α maybe] }",
              "type σ: [α: *, β: [α, *], *] { pair: [a: α, a β, α σ β] }",
              "type vec: [α: *, ℕ, *] { nil: α vec 0, cons: [@n: ℕ, α, α vec n, α vec (n next)] }",
              "let vec_size: [@α: *, @n: ℕ, α vec n, ℕ] ≔ { nil ^ 0, _ cons _ ^ 1 }",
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
        ("yea ({i ^ [i (flip glued_path), bool]} transport {a ^ a})", formal (up 1 ++ down) "nay"),
        ("yea ({i ^ [bool, i (flip glued_path)]} transport {a ^ a})", formal (up 2) "nay")
      ],
    accepts
      "a glued value is its side on its face, and unglued it is its base value"
      ( glued
          """
          let middle: [i: 𝕀, i (flip glued_path)] ≔ {i = 0 ^ yea, i = 1 ^ nay} englue nay
          let ends: {i ^ i (flip glued_path)} path yea nay ≔ {i ^ i middle}
          let unglued: {_ ^ bool} path nay nay ≔ {i ^ (i middle) unglue}
          let composed: [i: 𝕀, i (flip glued_path)] ≔ {j ^ {i = 0 ^ i middle, i = 1 ^ i middle}} compose 0 1 (i middle)
          let composed_ends: {i ^ i (flip glued_path)} path yea nay ≔ {i ^ i composed}
          let composed_unglued: {_ ^ bool} path nay nay ≔ {i ^ (i composed) unglue}
          """
      ),
    accepts
      "univalence turneth an equivalence into a path along which transport is its function"
      ( compileWith
          library
          "example.tung"
          """
          bring type/equivalent.tung
          let law: [@α: *, @β: *, e: α ≃ β, a: α, {_ ^ β} path ((e ≃_to_path) transport a) (a (e forth))] ≔ e ≃_to_path_transport a
          let same: {_ ^ ℕ} path ((≃_reflect ≃_to_path) transport 3) ({_ ^ {}} compose 0 1 ({_ ^ {}} compose 0 1 3)) ≔ {_ ^ (≃_reflect ≃_to_path) transport 3}
          """
      ),
    accepts
      "univalence: path_to_≃ undoeth ≃_to_path on both sides, inverse functions are an equivalence, and the pair is one equivalence a universe up"
      ( compileWith
          library
          "example.tung"
          """
          bring type/equivalent.tung
          type bool: * { yea: bool, nay: bool }
          let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}
          let twice: [b: bool, {_ ^ bool} path ((b not) not) b] ≔ match b {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}}
          let flip: bool ≃ bool ≔ not inverse_to_≃ not twice twice
          let there: {_ ^ bool ≃ bool} path ((flip ≃_to_path) path_to_≃) flip ≔ flip ≃_to_path_to_≃
          let back: [p: {_ ^ *} path bool bool, {_ ^ {_ ^ *} path bool bool} path ((p path_to_≃) ≃_to_path) p] ≔ p path_to_≃_to_path
          let moved: {_ ^ bool} path (yea (flip forth)) nay ≔ {_ ^ nay}
          let single: (bool ≃ bool) ≃ ({_ ^ *} path bool bool) ≔ univalence
          """
      ),
    rejectContaining
      "functions are an equivalence only with their round trips"
      "cannot unify"
      ( compileWith
          library
          "example.tung"
          """
          bring type/equivalent.tung
          type bool: * { yea: bool, nay: bool }
          let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}
          let wrong: bool ≃ bool ≔ not inverse_to_≃ not {b ^ {_ ^ b}} {b ^ {_ ^ b}}
          """
      ),
    accepts
      "a composition's side is typed only on its face, where a glue type is its case's type"
      ( glued
          """
          let middle: [i: 𝕀, i (flip glued_path)] ≔ {i = 0 ^ yea, i = 1 ^ nay} englue nay
          let walled: [i: 𝕀, i (flip glued_path)] ≔ {j ^ {i = 0 ^ yea, i = 1 ^ nay}} compose 0 1 (i middle)
          let walled_ends: {i ^ i (flip glued_path)} path yea nay ≔ {i ^ i walled}
          """
      ),
    normalisesAll
      "composition of types glueth along its sides, so joined paths of equivalences transport by both"
      ( compileWith
          library
          "example.tung"
          """
          bring type/equivalent.tung
          bring type/path.tung
          type bool: * { yea: bool, nay: bool }
          let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}
          let flip: bool ≃ bool ≔ not equivalent not {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}} sorry sorry
          """
      )
      [ ("((flip ≃_to_path) transit (flip ≃_to_path)) transport yea", formal (up 6) "yea"),
        ("((flip ≃_to_path) symmetry) transport yea", formal (up 3 ++ down) "nay"),
        ("((bool constant) transit (flip ≃_to_path)) transport yea", formal (up 4) "nay"),
        ("((flip ≃_to_path) transit (bool constant)) transport nay", formal (up 4) "yea"),
        ("(((flip ≃_to_path) transit (flip ≃_to_path)) transit (flip ≃_to_path)) transport yea", formal (up 10) "nay"),
        ("yea (((flip ≃_to_path) coerce_≃ 0 1) forth)", formal (up 2) "nay"),
        ("nay (((flip ≃_to_path) coerce_≃ 0 1) back)", formal (up 1 ++ down) "yea")
      ],
    runs
      "univalence runneth, the formal compositions observed as their bases"
      "eval ok: nay"
      ( unlines
          [ "bring type/equivalent.tung",
            "bring type/path.tung",
            "type bool: * { yea: bool, nay: bool }",
            "let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}",
            "let flip: bool ≃ bool ≔ not equivalent not {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}} sorry sorry",
            "yield (((flip ≃_to_path) transit (flip ≃_to_path)) transit (flip ≃_to_path)) transport yea"
          ]
      ),
    runs
      "coercion along a path of types as an equivalence runneth"
      "eval ok: nay"
      ( unlines
          [ "bring type/equivalent.tung",
            "type bool: * { yea: bool, nay: bool }",
            "let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}",
            "let flip: bool ≃ bool ≔ not equivalent not {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}} sorry sorry",
            "yield yea (((flip ≃_to_path) path_to_≃) forth)"
          ]
      ),
    runs
      "univalence as one equivalence runneth there and back"
      "eval ok: nay"
      ( unlines
          [ "bring type/equivalent.tung",
            "type bool: * { yea: bool, nay: bool }",
            "let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}",
            "let twice: [b: bool, {_ ^ bool} path ((b not) not) b] ≔ match b {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}}",
            "let flip: bool ≃ bool ≔ not inverse_to_≃ not twice twice",
            "yield yea (((flip (univalence forth)) (univalence back)) forth)"
          ]
      ),
    rejectContaining "a glued value's side is its base value under the equivalence" "cannot unify" (glued "let wrong: [i: 𝕀, i (flip glued_path)] ≔ {i = 0 ^ yea, i = 1 ^ yea} englue nay"),
    rejectContaining "a glue type's case is an equivalence to its base" "cannot unify" (glued "let wrong: [i: 𝕀, *] ≔ {i = 0 ^ not} glue bool"),
    rejectContaining "a glue type's cases agree where both faces hold" "cannot unify" (glued "let wrong: [α: *, e: α ≃ bool, i: 𝕀, *] ≔ {i = 0 ^ e, i = 0 ^ ≃_reflect} glue bool"),
    rejectContaining "only a value of a glue type is unglued" "a value of a glue type" (glued "let wrong: bool ≔ yea unglue"),
    rejectContaining "a glued value needeth its glue type" "against a glue type" (glued "let wrong: bool ≔ {} englue yea"),
    rejectContaining "a glued value hath one side for each case" "one side for each case" (glued "let wrong: [i: 𝕀, i (flip glued_path)] ≔ {i = 0 ^ yea} englue nay"),
    runs "glue runneth by its faces" "eval ok: 3" "let wrap: [b: 𝕀, *] ≔ {b = 1 ^ {a ^ a} equivalent {a ^ a} {a ^ {_ ^ a}} {_, _, p ^ p} sorry} glue ℕ\nlet wrapped: [b: 𝕀, b wrap] ≔ {b = 1 ^ 3} englue 3\nyield (0 wrapped) unglue"
  ]
  where
    glued source =
      compile . unlines $
        [ "type bool: * { yea: bool, nay: bool }",
          "let not: [bool, bool] ≔ {yea ^ nay, nay ^ yea}",
          "let flip: bool ≃ bool ≔ not equivalent not {yea ^ {_ ^ yea}, nay ^ {_ ^ nay}} sorry sorry",
          "let ≃_reflect: [@β: *, β ≃ β] ≔ {a ^ a} equivalent {b ^ b} {b ^ {_ ^ b}} {_, _, p ^ p} sorry",
          "let glued_path: [@α: *, @β: *, e: α ≃ β, {_ ^ *} path α β] ≔ {i ^ {i = 0 ^ e, i = 1 ^ ≃_reflect} glue β}",
          source
        ]
    runs name expected source = evaluateSource source Map.empty >>= expectEq name expected
    -- `bool` hath two constructors, so its compositions stay formal, even
    -- those of empty systems that coercion into a glue type maketh.
    formal ends value = foldr (\(from, to) inner -> "{_ ^ {}} compose " ++ from ++ " " ++ to ++ " (" ++ inner ++ ")") value ends
    up count = replicate count ("0", "1")
    down = [("1", "0")]

-- a higher inductive type's path constructor is unbuilt as a path between
-- the point methods, and coerced through its ends.
higherTests :: [Test]
higherTests =
  [ accepts
      "a path constructor's method is a path between the point methods, and induction computeth on it"
      ( higher
          """
          let around: [circle, ℕ] ≔ {c ^ {_: circle ^ ℕ} unbuild circle 0 {_ ^ 0} c}
          let still: {_ ^ ℕ} path 0 0 ≔ {i ^ (i loop) around}
          let self: [circle, circle] ≔ {c ^ {_: circle ^ circle} unbuild circle base loop c}
          let same: {_ ^ ({_ ^ circle} path base base)} path {i ^ (i loop) self} loop ≔ {_ ^ loop}
          let wind: [@α: *, s: α suspension, circle] ≔ {_: α suspension ^ circle} unbuild suspension base base {_ ^ loop} s
          let wound: {_ ^ ({_ ^ circle} path base base)} path {i ^ (i (3 meridian)) wind} loop ≔ {_ ^ loop}
          """
      ),
    accepts
      "a recursive field of a path constructor is an end, taken by its hypothesis"
      ( higher
          """
          let map: [@α: *, @β: *, f: [α, β], t: α truncate, β truncate] ≔ {_: α truncate ^ β truncate} unbuild truncate {a ^ (a f) inside} {_, a, _, b ^ {i ^ i (a squash b)}} t
          let squashed: [@α: *, @β: *, f: [α, β], a: α truncate, b: α truncate, {_ ^ ({_ ^ β truncate} path (a (f map)) (b (f map)))} path {i ^ (i (a squash b)) (f map)} ((a (f map)) squash (b (f map)))] ≔ {_ ^ (a (f map)) squash (b (f map))}
          """
      ),
    accepts
      "coercion of a path constructor at a point composeth back through its ends"
      (higher "let moved: [i: 𝕀, {_ ^ ℕ suspension} path ({_ ^ ℕ suspension} transport (i (3 meridian))) ({_ ^ {i = 0 ^ north, i = 1 ^ south}} compose 1 0 (i (3 meridian)))] ≔ {_ ^ {_ ^ ℕ suspension} transport (i (3 meridian))}"),
    rejectContaining "a path constructor's method goeth between the point methods" "cannot unify 1 with 0" (higher "let wrong: [circle, ℕ] ≔ {c ^ {_: circle ^ ℕ} unbuild circle 0 {_ ^ 1} c}"),
    accepts
      "a match row of a path constructor bindeth its points, and computeth as its method"
      ( higher
          """
          let around: [circle, ℕ] ≔ {base ^ 0, i loop ^ 0}
          let still: {_ ^ ℕ} path 0 0 ≔ {i ^ (i loop) around}
          let map: [@α: *, @β: *, f: [α, β], t: α truncate, β truncate] ≔ match t {a inside ^ (a f) inside, i (a squash b) ^ i ((f map a) squash (f map b))}
          let squashed: [@α: *, @β: *, f: [α, β], a: α truncate, b: α truncate, {_ ^ ({_ ^ β truncate} path (f map a) (f map b))} path {i ^ f map (i (a squash b))} ((f map a) squash (f map b))] ≔ {_ ^ (f map a) squash (f map b)}
          let constant: [circle, ℕ] ≔ {base ^ 0, _ ^ 0}
          """
      ),
    accepts "a match row of a square bindeth both points" (squares "let level: [sphere, ℕ] ≔ {north ^ 0, j (i surface) ^ 0}"),
    accepts
      "a match on a type with path constructors reverteth an input whose type nameth the matched value"
      ( higher
          """
          type tag: [circle, *] { tagged: [c: circle, c tag] }
          let keep: [c: circle, t: c tag, c tag] ≔ match c {base ^ t, i loop ^ t}
          let size: [c: circle, t: c tag, ℕ] ≔ match c {base ^ 3, i loop ^ 3}
          let same: [c: circle, t: c tag, {_ ^ ℕ} path (c size t) 3] ≔ match c {base ^ {_ ^ 3}, i loop ^ {_ ^ 3}}
          """
      ),
    rejectContaining "a reverted input's path row goeth between the point rows" "cannot unify 4 with 3" (higher "type tag: [circle, *] { tagged: [c: circle, c tag] }\nlet wrong: [c: circle, t: c tag, ℕ] ≔ match c {base ^ 3, i loop ^ 4}"),
    rejectContaining
      "an index of a type with path constructors is not matched by its constructors"
      "a type with path constructors"
      (higher "type tag: [circle, *] { tagged: [c: circle, c tag] }\nlet wrong: [t: base tag, circle] ≔ match t {d tagged ^ d}"),
    rejectContaining "a match row of a path constructor goeth between the point rows" "cannot unify 1 with 0" (higher "let wrong: [circle, ℕ] ≔ {base ^ 0, i loop ^ 1}"),
    rejectContaining "a match row of a path constructor taketh its points" "taketh its points, as `i loop`" (higher "let wrong: [circle, ℕ] ≔ {base ^ 0, loop ^ 0}"),
    rejectContaining "a match row of a square taketh two points" "a pattern of surface taketh 2 points" (squares "let wrong: [sphere, ℕ] ≔ {north ^ 0, i surface ^ {_ ^ 0}}"),
    rejectContaining "the rows of one path constructor name each point alike" "must name each point alike" (higher "let wrong: [circle, circle] ≔ {base ^ base, i loop ^ i loop, j loop ^ j loop}"),
    rejectContaining "a path constructor's ends name earlier constructors" "unknown name 'base'" (compile "type circle: * {\n  loop: {_ ^ circle} path base base,\n  base: circle\n}"),
    accepts
      "an indexed path constructor's method is a path over the motive at its indices"
      ( compile
          """
          type spot: [ℕ, *] {
            here: [n: ℕ, n spot],
            turn: [n: ℕ, {_ ^ n spot} path (n here) (n here)]
          }
          let size: [@n: ℕ, s: n spot, ℕ] ≔ {_, _ ^ ℕ} unbuild spot {m ^ m} {m ^ {_ ^ m}} n s
          let turned: {_ ^ ℕ} path 3 3 ≔ {i ^ (i (3 turn)) size}
          """
      ),
    accepts
      "along an indexed family whose parameters stay put, coercion is formal, so an eliminator computeth through a path constructor at any point"
      ( spot
          """
          let value: [i: 𝕀, ℕ] ≔ ({_ ^ 3 spot} transport (i (3 turn))) size
          let still: [i: 𝕀, {_ ^ ℕ} path (i value) 3] ≔ {_ ^ 3}
          let moved: [@n: ℕ, @m: ℕ, p: {_ ^ ℕ} path n m, i: 𝕀, {_ ^ ℕ} path (({j ^ (j p) spot} transport (i (n turn))) size) (({j ^ (j p) spot} transport (n here)) size)]
            ≔ {_ ^ ({j ^ (j p) spot} transport (n here)) size}
          """
      ),
    rejectContaining "a formal coercion keepeth its value" "cannot unify" (spot "let wrong: [i: 𝕀, {_ ^ ℕ} path (({_ ^ 3 spot} transport (i (3 turn))) size) 4] ≔ {_ ^ 4}"),
    -- along moving parameters and indices, a path constructor at a point is
    -- a composition formal in its indices too, so an eliminator computeth
    -- through it, and at its ends it is those ends coerced.
    accepts
      "an indexed path constructor is coerced along moving parameters"
      ( compile
          """
          type marked: [α: *, ℕ, *] {
            mark: [n: ℕ, α, α marked n],
            join: [n: ℕ, a: α, b: α, {_ ^ α marked n} path (n mark a) (n mark b)]
          }
          let count: [@α: *, @n: ℕ, s: α marked n, ℕ] ≔ {_, _ ^ ℕ} unbuild marked {_, _ ^ 1} {_, _, _ ^ {_ ^ 1}} n s
          let computed
            : [@α: *, @β: *, p: {_ ^ *} path α β, @n: ℕ, @m: ℕ, q: {_ ^ ℕ} path n m, a: α, b: α, i: 𝕀,
              {_ ^ ℕ} path (({j ^ (j p) marked (j q)} transport (i (n join a b))) count) ({_ ^ {i = 0 ^ 1, i = 1 ^ 1}} compose 1 0 1)]
            ≔ {_ ^ {_ ^ {i = 0 ^ 1, i = 1 ^ 1}} compose 1 0 1}
          let ends
            : [@α: *, @β: *, p: {_ ^ *} path α β, @n: ℕ, @m: ℕ, q: {_ ^ ℕ} path n m, a: α, b: α,
              {_ ^ (1 p) marked m} path ({j ^ (j p) marked (j q)} transport (n mark a)) ({j ^ (j p) marked (j q)} transport (n mark b))]
            ≔ {i ^ {j ^ (j p) marked (j q)} transport (i (n join a b))}
          """
      ),
    accepts
      "a mutual path constructor's ends may hold a peer's fields"
      ( compile
          """
          type a_side: * {
            a_base: a_side,
            a_hop: [b_side, a_side],
            a_back: [b: b_side, {_ ^ a_side} path a_base (b a_hop)]
          }
          type b_side: * {
            b_base: b_side,
            b_hop: [a_side, b_side]
          }
          let count: [a_side, ℕ] ≔ {_ ^ ℕ} unbuild a_side {_ ^ ℕ} 0 {_, _ ^ 0} {_, _ ^ {_ ^ 0}} 0 {_, n ^ n}
          let hopped: {_ ^ ℕ} path 0 0 ≔ {i ^ (i (b_base a_back)) count}
          """
      ),
    accepts
      "a square's method is a square over the motive, and induction computeth on it"
      ( squares
          """
          let map: [@α: *, @β: *, f: [α, β], t: α set_truncate, β set_truncate] ≔ {_: α set_truncate ^ β set_truncate} unbuild set_truncate {a ^ (a f) hold} {_, a, _, b, _, p, _, q ^ a flat b p q} t
          let computed
            : [@α: *, @β: *, f: [α, β], a: α set_truncate, b: α set_truncate, p: {_ ^ α set_truncate} path a b, q: {_ ^ α set_truncate} path a b,
              {_ ^ {_ ^ {_ ^ β set_truncate} path (f map a) (f map b)} path {k ^ f map (k p)} {k ^ f map (k q)}} path {i ^ {j ^ f map (j (i (a flat b p q)))}} {i ^ {j ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))}}]
            ≔ {_ ^ {i ^ {j ^ f map (j (i (a flat b p q)))}}}
          let same: [torus, torus] ≔ {t ^ {_: torus ^ torus} unbuild torus point around across face t}
          let same_face: {_ ^ {i ^ {_ ^ torus} path (i around) (i around)} path across across} path {i ^ {j ^ (j (i face)) same}} face ≔ {_ ^ face}
          let flat_sphere: [sphere, sphere] ≔ {s ^ {_: sphere ^ sphere} unbuild sphere north {_ ^ {_ ^ north}} s}
          """
      ),
    accepts
      "coercion of a square agreeth with coercion of its sides"
      ( compile
          """
          type sheet: [α: *, *] {
            corner: α sheet,
            edge: [a: α, {_ ^ α sheet} path corner corner],
            fold: [a: α, {i ^ {_ ^ α sheet} path (i (a edge)) corner} path (a edge) {_ ^ corner}]
          }
          let moved
            : {i ^ {_ ^ ℕ sheet} path ({_ ^ ℕ sheet} transport (i (3 edge))) ({_ ^ ℕ sheet} transport corner)}
              path {j ^ {_ ^ ℕ sheet} transport (j (3 edge))} {_ ^ {_ ^ ℕ sheet} transport corner}
            ≔ {i ^ {j ^ {_ ^ ℕ sheet} transport (j (i (3 fold)))}}
          """
      ),
    accepts
      "a square's match row recurreth through a path field at a point by that field's hypothesis"
      ( squares
          """
          let map: [@α: *, @β: *, f: [α, β], t: α set_truncate, β set_truncate] ≔ match t {
            a hold ^ (a f) hold,
            j (i (a flat b p q)) ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))
          }
          let computed
            : [@α: *, @β: *, f: [α, β], a: α set_truncate, b: α set_truncate, p: {_ ^ α set_truncate} path a b, q: {_ ^ α set_truncate} path a b,
              {_ ^ {_ ^ {_ ^ β set_truncate} path (f map a) (f map b)} path {k ^ f map (k p)} {k ^ f map (k q)}} path {i ^ {j ^ f map (j (i (a flat b p q)))}} {i ^ {j ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))}}]
            ≔ {_ ^ {i ^ {j ^ f map (j (i (a flat b p q)))}}}
          """
      ),
    rejectContaining
      "a match row recurreth only through a path field, not a path built in the row"
      "direct child"
      ( squares
          """
          let wrong: [@α: *, t: α set_truncate, α set_truncate] ≔ match t {
            a hold ^ a hold,
            j (i (a flat b p q)) ^ j (i ((a wrong) flat (b wrong) {k ^ (k (i (a flat b p q))) wrong} {k ^ (k q) wrong}))
          }
          """
      ),
    runs
      "a square's match row runneth at its ends"
      "eval ok: (4 hold)"
      ( unlines
          [ "type set_truncate: [α: *, *] {",
            "  hold: [α, α set_truncate],",
            "  flat: [a: α set_truncate, b: α set_truncate, p: {_ ^ α set_truncate} path a b, q: {_ ^ α set_truncate} path a b, {_ ^ {_ ^ α set_truncate} path a b} path p q]",
            "}",
            "let map: [@α: *, @β: *, f: [α, β], t: α set_truncate, β set_truncate] ≔ match t {",
            "  a hold ^ (a f) hold,",
            "  j (i (a flat b p q)) ^ j (i ((f map a) flat (f map b) {k ^ f map (k p)} {k ^ f map (k q)}))",
            "}",
            "let p: {_ ^ ℕ set_truncate} path (3 hold) (3 hold) ≔ {_ ^ 3 hold}",
            "yield {a ^ a next} map (1 (0 ((3 hold) flat (3 hold) p p)))"
          ]
      ),
    rejectContaining "a square's method is a square between the path methods" "cannot unify" (squares "let wrong: [ℕ set_truncate, ℕ set_truncate] ≔ {t ^ {_: ℕ set_truncate ^ ℕ set_truncate} unbuild set_truncate {a ^ a hold} {_, a, _, b, _, p, _, q ^ a flat b q p} t}"),
    rejectContaining "a path constructor's ends name earlier constructors" "unknown name 'base'" (compile "type circle: * {\n  loop: {_ ^ circle} path base base,\n  base: circle\n}"),
    rejectContaining "a path constructor's type stayeth put along its path" "must remain uniform" (compile "type moving: [α: *, *] {\n  point: α moving,\n  bend: [p: {_ ^ *} path α α, {i ^ (i p) moving} path point point]\n}"),
    rejectContaining "a path field taketh no inputs" "a path field cannot take inputs" (compile "type many: * {\n  one: many,\n  two: many,\n  all: [f: [ℕ, {_ ^ many} path one two], many]\n}"),
    rejectContaining "a path constructor's type recurreth through no container" "cannot recur through a container" (compile "type row: [α: *, *] {\n  stop: α row,\n  more: [α, α row, α row]\n}\ntype tree: * {\n  leaf: tree,\n  node: [tree row, tree],\n  twist: {_ ^ tree} path leaf leaf\n}"),
    runs "a square at its ends runneth as its sides" "eval ok: 0" (squaresSource ++ "\nlet count: [sphere, ℕ] ≔ {s ^ {_: sphere ^ ℕ} unbuild sphere 0 {_ ^ {_ ^ 0}} s}\nyield (1 (0 surface)) count"),
    runs "a path constructor at an end runneth as that end" "eval ok: 0" (higherSource ++ "\nlet around: [circle, ℕ] ≔ {c ^ {_: circle ^ ℕ} unbuild circle 0 {_ ^ 0} c}\nyield (0 loop) around"),
    runs "a path constructor runneth at a point as its end" "eval ok: 0" (higherSource ++ "\nlet around: [circle, ℕ] ≔ {c ^ {_: circle ^ ℕ} unbuild circle 0 {_ ^ 0} c}\nlet middle: [𝕀, ℕ] ≔ {i ^ (i loop) around}\nyield 0 middle")
  ]
  where
    higher source = compile (higherSource ++ "\n" ++ source)
    higherSource =
      """
      type circle: * {
        base: circle,
        loop: {_ ^ circle} path base base
      }
      type suspension: [α: *, *] {
        north: α suspension,
        south: α suspension,
        meridian: [a: α, {_ ^ α suspension} path north south]
      }
      type truncate: [α: *, *] {
        inside: [α, α truncate],
        squash: [a: α truncate, b: α truncate, {_ ^ α truncate} path a b]
      }
      """
    spot source =
      compile . unlines $
        [ "type spot: [ℕ, *] {",
          "  here: [n: ℕ, n spot],",
          "  turn: [n: ℕ, {_ ^ n spot} path (n here) (n here)]",
          "}",
          "let size: [@n: ℕ, s: n spot, ℕ] ≔ {_, _ ^ ℕ} unbuild spot {m ^ m} {m ^ {_ ^ m}} n s",
          source
        ]
    squares source = compile (squaresSource ++ "\n" ++ source)
    squaresSource =
      """
      type set_truncate: [α: *, *] {
        hold: [α, α set_truncate],
        flat: [a: α set_truncate, b: α set_truncate, p: {_ ^ α set_truncate} path a b, q: {_ ^ α set_truncate} path a b, {_ ^ {_ ^ α set_truncate} path a b} path p q]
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
  [ rejectContaining "a path's ends are its body's" "cannot unify" (compile "let wrong: [@α: *, a: α, b: α, {_ ^ α} path a b] ≔ {_ ^ a}"),
    rejectContaining "a reversed path swappeth its ends" "cannot unify" (compile "let wrong: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path a b] ≔ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}"),
    rejectContaining "reversing twice is the path only up to a square" "cannot unify" (compile "let back: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path b a] ≔ {i ^ {j ^ {i = 0 ^ j p, i = 1 ^ a}} compose 0 1 a}\nlet twice: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ {_ ^ α} path a b} path ((p back) back) p] ≔ {_ ^ p}"),
    rejectContaining "the interval hath no meet, join, or reversal" "unknown name" (compile "let wrong: [@α: *, @a: α, @b: α, p: {_ ^ α} path a b, {_ ^ α} path a b] ≔ {i ^ (i ⊓ i) p}"),
    rejectContaining "the interval is no value" "only the input of a function" (compile "let wrong: [𝕀, *] ≔ {i ^ 𝕀}"),
    rejectContaining "the interval is no type" "only the input of a function" (compile "let wrong: 𝕀 ≔ 0"),
    rejectContaining "a path is applied at an interval value" "cannot unify" (compile "let wrong: [@α: *, @a: α, p: {_ ^ α} path a a, α] ≔ a p"),
    rejectContaining "an interval value is no other value" "cannot unify 𝕀 with ℕ" (compile "let wrong: [i: 𝕀, ℕ] ≔ i"),
    rejectContaining "a function standeth for a path only between its own ends" "cannot unify" (compile "let wrong: [@α: *, f: [𝕀, α], {_ ^ α} path (0 f) (0 f)] ≔ f"),
    rejectContaining "a path's input is an interval variable" "of type 𝕀" (compile "let wrong: [@α: *, a: α, {_ ^ α} path a a] ≔ {i: ℕ ^ a}")
  ]

compile :: String -> Either String SourceProgram
compile = compileSource (SourceModule "example.tung")
