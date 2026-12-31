module Test.Format (group) where

import Data.Char (isSpace)
import Test.Harness (Test, expect, expectEq)
import Tung (formatSource)

group :: IO [Test]
group = pure (map tidyCase cases ++ [refusal, idempotence, canonical])

tidyCase :: (String, String, String) -> Test
tidyCase (name, source, expected) = expectEq name (Right expected) (formatSource source)

refusal :: Test
refusal = expectEq "source that doth not parse is refused" (Left "expected an expression") (formatSource "let value ^ (\n")

idempotence :: Test
idempotence = expect "tidying is idempotent" (all (\(_, source, _) -> formatSource source == (formatSource source >>= formatSource)) cases)

-- the tidy form followeth the tokens alone: breaking every space into a
-- line, or joining every line into one, changeth nothing while each
-- comment keepeth its place before or after a line end, and its blank line
-- before another.
canonical :: Test
canonical = expect "whitespace never changeth the tidy form" (all same cases)
  where
    same (_, source, _) = all (\respaced -> formatSource respaced == formatSource source) [respace True source, respace False source]

respace :: Bool -> String -> String
respace split = go False
  where
    go _ [] = []
    go _ ('\'' : rest) = let (text, remaining) = quoted rest in '\'' : text ++ go False remaining
    go _ ('#' : rest) = let (comment, remaining) = break (== '\n') rest in '#' : comment ++ '\n' : go True (drop 1 remaining)
    go _ ('/' : '*' : rest) = let (comment, remaining) = block rest in "/*" ++ comment ++ go False remaining
    go afterComment text@(character : _)
      | isSpace character =
          let (blank, remaining) = span isSpace text
              beforeComment = take 1 remaining == "#" || take 2 remaining == "/*"
              broken = '\n' `elem` blank
           in (if beforeComment then (if broken then "\n" else " ") else if split then "\n  " else if afterComment then "" else " ") ++ go False remaining
    go _ (character : rest) = character : go False rest
    block = \case
      '*' : '/' : rest -> ("*/", rest)
      character : rest -> let (comment, remaining) = block rest in (character : comment, remaining)
      [] -> ([], [])
    quoted = \case
      '\\' : character : rest -> let (text, remaining) = quoted rest in ('\\' : character : text, remaining)
      '\'' : rest -> ("'", rest)
      character : rest -> let (text, remaining) = quoted rest in (character : text, remaining)
      [] -> ([], [])

cases :: [(String, String, String)]
cases =
  [ ( "a row whose sign a comment precedeth or whose `;` one followeth keepeth it",
      "let f ^ {0; # zero\n1 # one\n^ a, b ^ c}\n",
      "let f ^ {\n  0; # zero\n  1 # one\n  ^ a,\n  b ^ c\n}\n"
    ),
    ( "a wide comment that endeth a line is not wrapped, and one on its own line decideth no break",
      "let a ^ b # word word word word word word word word word word word word word word word word word word word word\nlet c ^\n# word word word word word word word word word word word word word word word word word word word word\nd\n",
      "let a\n  ^ b # word word word word word word word word word word word word word word word word word word word word\n\nlet c ^\n  # word word word word word word word word word word word word word word word\n  # word word word word word\n  d\n"
    ),
    ( "a shortened lambda joineth no name beside it",
      "let a ^ f{b ^ b m}\n",
      "let a ^ f m\n"
    ),
    ( "the rows after several scrutinees are no lambda, and a lambda after them is one",
      "let f ^ match a, b {x, y ^ m k x y}\nlet g ^ match a {b ^ m} {b ^ m t b}\n",
      "let f ^ match a, b { x, y ^ m k x y }\n\nlet g ^ match a { b ^ m } (m t)\n"
    ),
    ( "a lambda in a match head keepeth its parentheses",
      "let f ^ match a ({x ^ y k}) {b ^ m}\n",
      "let f ^ match a ({x ^ y k}) { b ^ m }\n"
    ),
    ( "alternatives of one type are not one row of several patterns",
      "let f ^ {0; n: ℕ; m: ℕ; k ^ n}\n",
      "let f ^ {\n  0;\n  n: ℕ;\n  m: ℕ;\n  k    ^ n\n}\n"
    ),
    ( "a literal keepeth the spaces that end its lines",
      "let a ^ 'b  \nc'\n",
      "let a ^ 'b  \nc'\n"
    ),
    ( "a bundle's fields stand on their own lines, and a comatch's rows align unless it fitteth on one line",
      "show bundle duo:[A:*;*]{first:A, other:A}\nbundle box:*{value:ℤ}\nlet a: ℤ duo ^ comatch{first^+1,other^(+2)}\nlet b ^ comatch box{value^(a.first f)}\nlet long_name: ℤ duo ^ comatch{first^a.first long_function a.other,f other@a^a.other long_function a.first}\n",
      """
      show bundle duo: [A: *; *] {
        first: A,
        other: A
      }

      bundle box: * { value: ℤ }

      let a: ℤ duo ^ comatch { first ^ +1, other ^ +2 }

      let b ^ comatch box { value ^ a.first f }

      let long_name: ℤ duo ^ comatch {
        first      ^ a.first long_function a.other,
        f other @a ^ a.other long_function a.first
      }

      """
    ),
    ( "a bundle's parents stand as a class's do",
      "bundle box: [A:*;*] A   duo,(ℤ duo) other{value:A}\nbundle holder: [domain: *; codomain: *; *] domain long_parent_name codomain, codomain other_parent{value: ℤ}\n",
      """
      bundle box: [A: *; *] A duo, (ℤ duo) other { value: A }

      bundle holder: [domain, codomain: *; *] domain long_parent_name codomain,
        codomain other_parent { value: ℤ }

      """
    ),
    ( "redundant parentheses are dropped where the parse cannot change",
      "let a ^ (m map)\nlet b ^ g ((x)) (h) f(x)y [(q r); (c)]\nlet c ^ g (m tweak) @([A; B]) @({a ^ a}) @(A) @(ℕ list) (p).left (x: ℕ) ((a b) c)\nlet d ^ ({a ^ (a f)})\nlet e ^ (a /* kept */ b)\nyield (a b)\n",
      """
      let a ^ m map

      let b ^ g x h f x y [q r; c]

      let c ^ g (m tweak) @[A; B] @{a ^ a} @A @(ℕ list) p.left (x: ℕ) ((a b) c)

      let d ^ f

      let e ^ (a /* kept */
        b)

      yield a b

      """
    ),
    ( "a term with its projections needeth no parentheses, but an application before one doth",
      "let a ^ f (b.c) @(d.e.f) ((g).h) (1).i\nlet b ^ ((c d)).e (f.g: A) (h.i j)\n",
      """
      let a ^ f b.c @d.e.f g.h 1.i

      let b ^ (c d).e (f.g: A) (h.i j)

      """
    ),
    ( "a whole expression needeth no parentheses, whatever it holdeth",
      "let a: (A b) ^ (c f) $ g $ (h i) $ (j)\nlet b ^ (c $ f @d)\nlet c ^ {(a b) ^ (match d {}), (x: (A b)) ^ c}\nlet d ^ match (a f), (b $ g) { c, _ ^ (recur A) }\nlet e ^ comatch (A b) {(c d) ^ (let f ^ g yield (f h))}\nbizen: (A b) {c ^ d}\n",
      """
      let a: A b ^ c f $ g $ (h i) $ j

      let b ^ c $ f @d

      let c ^ {
        a b      ^ match d {},
        (x: A b) ^ c
      }

      let d ^ match a f, b $ g { c, _ ^ recur A }

      let e ^ comatch A b { c d ^ (let f ^ g yield f h) }

      bizen: A b { c ^ d }

      """
    ),
    ( "a head's parentheses stay around a brace, a `$` that it taketh not, and a signature, as do those around a let's named slots",
      "let a ^ match b, (f {x ^ x g x} h), c { _, _, _ ^ d }\nlet b ^ comatch (A $ c) {d ^ e}\nclass c: [A: *; *] A d, ({x ^ x} e A), (A $ f), (A f) {g: A}\nbundle d: (A e) {f: A}\nlet e: ([x: A; B]) ^ f\nlet g: ([A; B]) ^ f\n",
      """
      let a ^ match b, (f {x ^ x g x} h), c { _, _, _ ^ d }

      let b ^ comatch (A $ c) { d ^ e }

      class c: [A: *; *] A d, ({x ^ x} e A), (A $ f), A f { g: A }

      bundle d: (A e) { f: A }

      let e: ([x: A; B]) ^ f

      let g: [A; B] ^ f

      """
    ),
    ( "a product's last item of bare slots is flattened into it; named, implicit, and earlier inner products keep their brackets",
      "type count: [[ℕ; *]] {}\ntype row: [A: *; [ℕ; *]] {}\nlet f: [x: ℤ; [[ℤ; ℤ]]] ^ sorry\nlet g: [x: ℤ; [y: ℤ; ℤ]] ^ sorry\nlet h: [[ℤ; ℤ]; ℤ] ^ sorry\nlet i: [@a: *; [@b: *; b]] ^ sorry\nlet j: [x: ℤ; [/* kept */ ℤ; ℤ]] ^ sorry\n",
      """
      type count: [ℕ; *] {}

      type row: [A: *; ℕ; *] {}

      let f: [x: ℤ; ℤ; ℤ] ^ sorry

      let g: [x: ℤ; [y: ℤ; ℤ]] ^ sorry

      let h: [[ℤ; ℤ]; ℤ] ^ sorry

      let i: [@a: *; [@b: *; b]] ^ sorry

      let j: [x: ℤ; [ /* kept */
          ℤ; ℤ]] ^ sorry

      """
    ),
    ( "a redundant η-expansion is shortened, to a parenthesised partial application when arguments remain; rows, annotations, and comments keep theirs",
      "let a ^ g {x, y ^ x f y} {x ^ x {y ^ y h}}\nlet t ^ g {b ^ m tweak b} ({b ^ m tweak b}) {b ^ b tweak m}\nlet b ^ match q { x ^ x f, y ^ {x ^ x f} }\nlet c ^ {x: ℕ ^ x f} {@x ^ x f} {x ^ x x} {x, x ^ x f x}\nlet d ^ {x ^ /* kept */ x f}\n",
      """
      let a ^ g f h

      let t ^ g (m tweak) (m tweak) {b ^ b tweak m}

      let b ^ match q {
        x ^ x f,
        y ^ f
      }

      let c ^ {x: ℕ ^ x f} {@x ^ x f} {x ^ x x} {x, x ^ x f x}

      let d ^ {x ^ /* kept */
        x f}

      """
    ),
    ( "adjacent slots of one kind and one written type are joined; a type naming a name, a requirement, or a comment keepeth them apart",
      "let a: [@A: *; @B: *; x: A; y: A; z: B; A] ^ x\nlet b: [n: ℕ; i: n fin; j: n fin; a: a fin; b: a fin; ℕ] ^ n\nlet c: [a lower: A; b lower: A; f: ℕ; ℕ] ^ f\nlet d: [n: ℕ; m: n fin; @: A hath_≍; @: A hath_≍; ℕ] ^ n\nlet e: [x: ℕ; /* kept */ y: ℕ; ℕ] ^ x\nlet f: [[a: ℕ; [c: ℕ; ℕ]]; ℕ] ^ sorry\nlet g: [(a: ℕ); (a: ℕ); ℕ] ^ sorry\n",
      """
      let a: [@A, @B: *; x, y: A; z: B; A] ^ x

      let b: [n: ℕ; i, j: n fin; a: a fin; b: a fin; ℕ] ^ n

      let c: [a lower, b lower: A; f: ℕ; ℕ] ^ f

      let d: [n: ℕ; m: n fin; @: A hath_≍; @: A hath_≍; ℕ] ^ n

      let e: [x: ℕ; /* kept */
          y: ℕ; ℕ] ^ x

      let f: [[a: ℕ; [c: ℕ; ℕ]]; ℕ] ^ sorry

      let g: [(a: ℕ); (a: ℕ); ℕ] ^ sorry

      """
    ),
    ( "neighbouring shared inputs stand together",
      "bring ring.tung\nhave   R ring\n\nhave @A,@B:*\nlet a: R ^ zero\nhave R field\n",
      "bring ring.tung\n\nhave R ring\nhave @A, @B: *\n\nlet a: R ^ zero\n\nhave R field\n"
    ),
    ( "spacing is fixed and brings are sorted and deduplicated while keeping aliases and comments",
      "bring finite/two.tung\n\n\nbring collection/list.tung\nbring finite/two.tung\nbring collection/list.tung items\nbring finite/one.tung\n# kept note\nbring finite/one.tung\nbring finite/zero.tung # trailing\nbring finite/zero.tung\nlet   a:ℕ^1\nlet b\n  :ℕ ^\n   2\n",
      """
      bring collection/list.tung
      bring collection/list.tung items
      # kept note
      bring finite/one.tung
      bring finite/two.tung
      bring finite/zero.tung # trailing

      let a: ℕ ^ 1

      let b: ℕ ^ 2

      """
    ),
    ( "comments keep their tokens and case blocks of several rows break",
      "## doc for f.\nlet f: [𝟚; ℕ] ^ { yea ^ 1, nay ^ 0 } # trailing\n# before g\nlet g: [x: ℕ; ℕ] ^ match x { 0 ^ 0, k next ^ k }\n",
      """
      ## doc for f.
      let f: [𝟚; ℕ] ^ {
        yea ^ 1,
        nay ^ 0
      } # trailing

      # before g
      let g: [x: ℕ; ℕ] ^ match x {
        0      ^ 0,
        k next ^ k
      }

      """
    ),
    ( "blank lines between two comments become one; none is added, and none stayeth between a comment and what it standeth before",
      "# the file.\n\n\n# a note.\n\n## a duty.\n# close by.\n\nbring finite/two.tung\n\nlet f: [𝟚; ℕ] ^ {\n  yea ^ 1,\n\n  # one\n  \n  # two\n  nay ^ 0 }\n# last\n\n# end\n\n",
      """
      # the file.

      # a note.

      ## a duty.
      # close by.
      bring finite/two.tung

      let f: [𝟚; ℕ] ^ {
        yea ^ 1,
        # one

        # two
        nay ^ 0
      }

      # last

      # end

      """
    ),
    ( "a wide binding putteth its body, and its annotation when wide, on lines of their own",
      "let exchange: [a: ℕ; b: ℕ; c, d: ℤ; e: ℕ; ((a + b) + (c + d)) = ((a + c) + (b + d))] ^ sorry\nlet total: ℕ ^ first_long_name + second_long_name + third_long_name + fourth_name\nlet chain: [a = d] ^ >{transit, first_long_proof_step, second_long_proof_step, third_long_proof_step}\n",
      """
      let exchange
        : [a, b: ℕ; c, d: ℤ; e: ℕ; ((a + b) + (c + d)) = ((a + c) + (b + d))]
        ^ sorry

      let total: ℕ
        ^ first_long_name + second_long_name + third_long_name + fourth_name

      let chain: [a = d] ^ >{transit,
        first_long_proof_step,
        second_long_proof_step,
        third_long_proof_step
      }

      """
    ),
    ( "a wide member or axiom without a body keepeth its annotation beside the name",
      "class laws: [A, B, C: *; *] { regroup: [a: A; b: A; longer: A; c, d: B; e: C; ((a + b) + (c + d)) = ((a + c) + (b + d))] }\naxiom regroup_numbers: [a, b: ℕ; c, d: ℤ; e: ℕ; ((a + b) + (c + d)) = ((a + c) + (b + d))]\n",
      """
      class laws: [A, B, C: *; *] {
        regroup: [a, b, longer: A; c, d: B; e: C;
          ((a + b) + (c + d)) = ((a + c) + (b + d))]
      }

      axiom regroup_numbers: [a, b: ℕ; c, d: ℤ; e: ℕ;
        ((a + b) + (c + d)) = ((a + c) + (b + d))]

      """
    ),
    ( "wide comments wrap; quoted text and block comments stay whole",
      "## a comment that runneth past the limit is broken at the last space that fitteth within it.\nlet greeting: string ^ 'a long quoted greeting that must never be broken across two lines and more'\n/* a block\n   comment */\nlet after ^ 1\n",
      """
      ## a comment that runneth past the limit is broken at the last space that
      ## fitteth within it.
      let greeting: string
        ^ 'a long quoted greeting that must never be broken across two lines and more'

      /* a block
         comment */
      let after ^ 1

      """
    ),
    ( "a class's parents break before the first or between two, and never inside one",
      "show class hath_inner_yield: [R: * out; M: *; *] R field, R order_total, R module M { inner: [M; M; R] }\nshow class hath_inner_of_a_whole_space: [scalar, vector: *; *] scalar module vector { inner: [vector; scalar] }\n",
      """
      show class hath_inner_yield: [R: * out; M: *; *] R field, R order_total,
        R module M { inner: [M; M; R] }

      show class hath_inner_of_a_whole_space: [scalar, vector: *; *]
        scalar module vector { inner: [vector; scalar] }

      """
    ),
    ( "a class body of several members breaketh with its `:` aligned, and a short lambda stayeth whole",
      "class hath_flip: [A: *; *] { flip: [A; A], flip_flip: [x: A; (x flip $ flip) = x] }\nlet twice: [ℕ; ℕ] ^ {x ^ (x + x)}\n",
      """
      class hath_flip: [A: *; *] {
        flip     : [A; A],
        flip_flip: [x: A; (x flip $ flip) = x]
      }

      let twice: [ℕ; ℕ] ^ {x ^ x + x}

      """
    ),
    ( "a bizen's rows stand on consecutive lines and align, one alone may fit its line, and none is shortened",
      "bizen: ℕ hath_flip {\n# a method\n a flip^a next,\n\n\n  flip_flip ^ sorry }\nbizen: (ℕ box) hath_flip { a flip ^ a next }\n",
      """
      bizen: ℕ hath_flip {
        # a method
        a flip    ^ a next,
        flip_flip ^ sorry
      }

      bizen: (ℕ box) hath_flip { a flip ^ a next }

      """
    ),
    ( "a wide block breaketh while its binding keepeth one line",
      "let kept ^ (let a ^ 1 yield a)\nlet wide ^ (let first_long_name ^ 1 let second_long_name ^ 2 let third_long_name ^ 3 yield first_long_name)\n",
      """
      let kept ^ (let a ^ 1 yield a)

      let wide ^ (
        let first_long_name ^ 1
        let second_long_name ^ 2
        let third_long_name ^ 3
        yield first_long_name
      )

      """
    )
  ]
