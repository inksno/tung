-- recursion selection useth checked bindings, including aliases and shadowing.
module Test.Recursion (group) where

import Data.Map.Strict qualified as Map
import Test.Harness (Test, evalOkWith)
import Test.Support
import Tung.Source (SourceProgram)

group :: IO [Test]
group = do
  indexed <- fixtureSource "index_recursion.tung"
  memo <- fixtureSource "index_memo.tung"
  functions <- fixtureSource "function_recursion.tung"
  mutual <- fixtureSource "mutual_recursion.tung"
  wellFounded <- fixtureSource "wellfounded.tung"
  accessible <- loadLibrary ["type/accessible.tung", "collection/list_theorem.tung", "number/natural.tung", "often.tung"]
  pure (wellFoundedTests accessible wellFounded ++ boundedTests accessible ++ positiveTests ++ indexRecursionTests accessible indexed ++ indexMemoTests memo ++ functionRecursionTests accessible functions ++ mutualTests mutual ++ rejectionTests)

-- library measure recursion retaineth checked decrease proofs and dependent results.
wellFoundedTests :: Library -> String -> [Test]
wellFoundedTests library example =
  normalisesAll
    "measure recursion computeth for direct, computed and rebuilt inputs"
    (compile example >>= validateDefinitions)
    [ ("three count", "three"),
      ("three add (zero after)", "three after"),
      ("three shifted", "three"),
      ("(three pack) unpack_count", "three"),
      ("(three pack) selfsame", "(=1:(three pack) = (three pack))")
    ]
    : [ rejectContaining label "cannot unify" (compile (example ++ source))
      | (label, source) <-
          [ ("a callback cannot recurse at the same measure", "let bad:[n:unary; unary] ^ n wellfounded_recur_by {_ ^ unary} {x ^ x} reach {n, again ^ match n { zero ^ zero, m after ^ (m after) again step }}"),
            ("a callback requires the decrease proof", "let bad:[n:unary; unary] ^ n wellfounded_recur_by {_ ^ unary} {x ^ x} reach {n, again ^ match n { zero ^ zero, m after ^ m again }}")
          ]
      ]
  where
    compile = compileWith library "dependent_wellfounded.tung"

-- the library's well-founded `below` on `ℕ` serveth numeric and size measures.
boundedTests :: Library -> [Test]
boundedTests library =
  [ normalisesAll
      "below measures count down by two and over list cardinality"
      (compile "")
      [("7 halve", "3"), ("(1 ‥ (2 ‥ (3 ‥ ∅))) total", "6")],
    evalOkWith "the runner computeth library measure recursion" (prelude ++ "yield (1 ‥ (2 ‥ (3 ‥ ∅))) total") Map.empty "eval ok: 6",
    rejectContaining "a number is not below itself" "cannot unify" (compile "let bad: [n: ℕ; n < n] ^ n <_next"),
    rejectContaining "a list is not below its own cardinality" "cannot unify" (compile "let bad: [x: ℕ; l: ℕ list; ((x ‥ l) cardinality) < ((x ‥ l) cardinality)] ^ x ‥_cardinality_< l")
  ]
  where
    compile extra = compileWith library "below.tung" (prelude ++ extra)
    prelude =
      """
      bring class/hath_cardinality.tung
      bring often.tung
      bring type/accessible.tung
      bring collection/list.tung
      bring collection/list_theorem.tung
      bring number/natural.tung
      let halve: [n:ℕ; ℕ] ^
        n wellfounded_recur_by {_ ^ ℕ} {x ^ x} <_wellfounded
          {n, again ^ match n {
            0 ^ 0,
            1 ^ 0,
            (k next) next ^ (k again ((k <_next) <· ((k next) <_next))) + 1
          }}
      let total: [l:ℕ list; ℕ] ^
        l wellfounded_recur_by {_:ℕ list ^ ℕ} cardinality <_wellfounded
          {l, again ^ match l {
            ∅ ^ 0,
            x ‥ leftover ^ x + (leftover again (x ‥_cardinality_< leftover))
          }}

      """

functionRecursionTests :: Library -> String -> [Test]
functionRecursionTests library example =
  normalisesAll
    "function descendants and partial recursive calls retain checked induction evidence"
    (compileFunctions example >>= validateDefinitions)
    [ ("sample depth", "2"),
      ("sample deep_accumulate 4", "6"),
      ("3 accumulate 4", "7"),
      ("leaf depth", "1"),
      ("sample proof", "(=1:sample = sample)"),
      ("fan_sample fan_depth", "2"),
      ("rose_sample height", "2"),
      ("2 retain =1", "0")
    ]
    : evalOkWith "the runner computeth pointwise descendant records" (example ++ "yield sample deep_accumulate 4") Map.empty "eval ok: 6"
    : [ rejectContaining label expected (compileFunctions (example ++ source))
      | (label, expected, source) <-
          [ ("an unrelated function cannot supply descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[x:tree; other:[ℕ;tree]; ℕ] ^ match x {tip ^ 0, _ node children ^ (0 other) bad other}"),
            ("a shadowing function cannot supply descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[x:tree;ℕ] ^ match x {tip ^ 0, _ node children ^ (let children:[ℕ;tree] ^ {_ ^ x} yield (0 children) bad)}"),
            ("a function field must return the decreasing value before a recursive call", "cannot unify [natural~ℕ; natural~ℕ] with natural~ℕ", "let bad:[tree;ℕ] ^ {tip ^ 0, _ node children ^ children bad}"),
            ("a generic function input cannot inherit pointwise evidence", "a recursive call must pass a direct child of the matched input", "let bad:[tree;ℕ] ^ {tip ^ 0, _ node children ^ (let run:[call:[ℕ;tree];ℕ] ^ (0 call) bad yield children run)}"),
            ("a function descendant must retain its actual index", "a recursive call must pass a direct child of the matched input", "let bad:[n:ℕ;x:n fan;ℕ] ^ match x {stop ^ 0, children more ^ match =1 children @0 {stop ^ 1, smaller more ^ 0 bad (=1 smaller @1)}}"),
            ("a recursive name without a decreasing input cannot be passed as a value", "a recursive reference to 'bad' must only be called", "let bad:[ℕ;ℕ] ^ {0 ^ 0, n next ^ (let run ^ bad yield n run)}"),
            ("a partial call cannot omit its structural input", "a recursive call must supply its structural, fixed, and index inputs", "type chain:[ℕ;*] {halt:0 chain, step:[n:ℕ;n chain;(n next) chain]} let bad:[n:ℕ;x:n chain;total:ℕ;ℕ] ^ match x {halt ^ total, k step child ^ (let leftover ^ k bad yield 0 leftover)}")
          ]
      ]
  where
    compileFunctions = compileWith library "dependent_function_recursion.tung"

indexRecursionTests :: Library -> String -> [Test]
indexRecursionTests library example =
  normalisesAll
    "constructor-index recursion retaineth fixed domains, dependent results, and quantified inputs"
    (compileIndex (example ++ vectorSource ++ nonemptyDefinitions) >>= validateDefinitions)
    [ (grown ++ " depth", "2"),
      (grown ++ " copy", "(=1:" ++ grown ++ " = " ++ grown ++ ")"),
      (grown ++ " accumulate 3", "5"),
      ("0 shifted " ++ grown, "2"),
      (vectorPair ++ " unempty_length", "2"),
      (vectorPair ++ " unempty_copy", vectorPair)
    ]
    : evalOkWith "the runner computeth recursive hypotheses at constructor indices" (example ++ "yield " ++ grown ++ " accumulate 3") Map.empty "eval ok: 5"
    : [ rejectContaining label expected (compileIndex (example ++ source))
      | (label, expected, source) <-
          [ ("a recursive call must pass the child's matching index leaf", "cannot unify 1 with 0", "let bad:[k:ℕ; x:(k next) tag; ℕ] ^ match x { one_case ^ 0, child grow ^ 1 bad child }"),
            ("a fixed-index root is not its own child", "a recursive call must pass a direct child of the matched input", "let bad:[x:1 tag; ℕ] ^ match x { one_case ^ 0, child grow ^ x bad }"),
            ("a rebuilt fixed-index root is not a child", "a recursive call must pass a direct child of the matched input", "let bad:[1 tag; ℕ] ^ { one_case ^ 0, child grow ^ (child grow) bad }"),
            ("an unrelated fixed-index input is not a child", "a recursive call must pass a direct child of the matched input", "let bad:[1 tag; 1 tag; ℕ] ^ { one_case, _ ^ 0, child grow, y ^ y bad y }"),
            ("a fixed vector's tail cannot change its recursive domain", "the indices do not match the declared index shape", vectorSource ++ "let bad:[@A:*; A vec 2; ℕ] ^ { _ cons _ tail ^ tail bad }"),
            ("a unempty vector's arbitrary tail need not be unempty", "the indices do not match the declared index shape", vectorSource ++ "let bad:[@A:*; @n:ℕ; A vec (n next); ℕ] ^ { _ cons _ tail ^ tail bad }"),
            ("reverted induction evidence cannot justify an unrelated vector", "a recursive call must pass a direct child of the matched input", vectorSource ++ "let bad:[@A:*; @n:ℕ; v:A vec (n next); other:A vec (n next); ℕ] ^ match v { k cons _ tail ^ match k { 0 ^ 0, m next ^ other bad other } }")
          ]
      ]
  where
    compileIndex = compileWith library "dependent_index_recursion.tung"
    grown = "((one_case grow) grow)"
    vectorPair = "(1 cons @ℕ 3 (0 cons @ℕ 7 (nil @ℕ)))"
    vectorSource = "type vec:[A:*; [ℕ; *]] { nil:A vec 0, cons:[n:ℕ; head:A; tail:A vec n; A vec (n next)] } "
    nonemptyDefinitions =
      """
      let unempty_length:[@A:*; @n:ℕ; v:A vec (n next); ℕ] ^ match v {
        k cons _ tail ^ match k {
          0 ^ 1,
          m next ^ (tail unempty_length) next
        }
      }
      let unempty_copy:[@A:*; @n:ℕ; v:A vec (n next); A vec (n next)] ^ match v {
        0 cons _ _ ^ v,
        (m next) cons _ tail ^ (let known:A vec (m next) ^ tail unempty_copy yield v)
      }
      """

indexMemoTests :: String -> [Test]
indexMemoTests example =
  normalisesAll
    "indexed descendant records retain indices, dependent results, and joint targets"
    (compileMemo (example ++ aliases ++ nested ++ mutual) >>= validateDefinitions)
    [ (chain3 ++ " depth", "3"),
      (chain3 ++ " copy", chain3),
      (chain3 ++ " named_depth", "3"),
      ("3 accumulate " ++ chain3 ++ " 4", "7"),
      ("((((stop up) down) up) down) laps", "2"),
      ("0 turns (((stop up) down) up)", "1"),
      ("((leaf cons nil) node) height", "1"),
      ("(0 to_one 2 (2 to_two @0 initial)) count", "1")
    ]
    : evalOkWith "the runner computeth indexed descendant records" (example ++ "yield 3 accumulate " ++ chain3 ++ " 4") Map.empty "eval ok: 7"
    : [ rejectContaining label expected (compileMemo (example ++ source))
      | (label, expected, source) <-
          [ ("a constructor-shaped memo call must pass the matching leaf", "a recursive call must pass a direct child of the matched input", "let bad:[k:ℕ;x:(k next) cycle;ℕ] ^ match x {stop up ^ 0,(child down) up ^ 1 bad child}"),
            ("an off-domain memo result cannot be used as the source result", "the indices do not match the declared index shape", "let bad:[0 cycle;ℕ] ^ {stop ^ 0, child down ^ child bad}"),
            ("a deep indexed recursive call must pass the child's actual index", "a recursive call must pass a direct child of the matched input", "let bad:[n:ℕ;x:n chain;ℕ] ^ match x {∅ ^ 0,_ link ∅ ^ 1,_ link (_ link child) ^ 0 bad child}"),
            ("an unrelated indexed value carrieth no descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[@n:ℕ;v:n chain;other:n chain;ℕ] ^ match v {∅ ^ 0,_ link _ ^ other bad other}"),
            ("a rebuilt indexed root carrieth no descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[@n:ℕ;n chain;ℕ] ^ {∅ ^ 0,k link child ^ (k link child) bad}")
          ]
      ]
  where
    compileMemo = compileAs "dependent_index_memo.tung"
    chain3 = "(2 link (1 link (0 link ∅)))"
    aliases =
      """
      let named_depth:[@n:ℕ;x:n chain;ℕ] ^ match x {
        ∅ ^ 0,
        _ link tail ^ (let alias ^ tail yield match alias {
          ∅ ^ 1,
          _ link child ^ (let known ^ child yield ((known named_depth) next) next)
        })
      }
      """
    nested =
      """
      type links:[A:*;*] {nil:A links, cons:[A;A links;A links]}
      type tree:[ℕ;*] {zero_leaf:0 tree,leaf:1 tree,node:[(1 tree) links;1 tree]}
      let height:[@n:ℕ;n tree;ℕ] ^ {
        zero_leaf ^ 0,
        leaf ^ 0,
        nil node ^ 0,
        (child cons _) node ^ (child height) next
      }
      """
    mutual =
      """
      type one:[ℕ;*] {
        initial:0 one,
        to_one:[n:ℕ;m:ℕ;m two @(n next);(n next) one]
      }
      type two:[@j:ℕ;m:ℕ;*] {
        to_two:[@n:ℕ;m:ℕ;n one;m two @(n next)]
      }
      let count:[@n:ℕ;n one;ℕ] ^ {
        initial ^ 0,
        _ to_one _ (_ to_two child) ^ (child count) next
      }
      """

positiveTests :: [Test]
positiveTests =
  [ normalisesTo label (compile source) actual expected
  | (label, source, actual, expected) <-
      [ ( "the input the first row matcheth is split first",
          "let sub:[nat; nat; nat] ^ {m, zero ^ m, zero, _ next ^ zero, j next, k next ^ j sub k} ",
          "{x: nat ^ x sub zero}",
          "{x: nat ^ x}"
        ),
        ("a lambda may shadow the recursive binding", count "(n count) keep ({z ^ z} {count:[nat;nat] ^ zero count})", two ++ " count", two),
        ("a case variable may shadow the recursive binding", count "(n count) keep (zero {count ^ count})", two ++ " count", two),
        ("a local binding may shadow the recursive binding", count "(let value ^ n count let count ^ zero yield value keep count)", two ++ " count", two),
        ("a local initialiser still seeth the outer recursive binding", count "(let count ^ n count yield count)", two ++ " count", two),
        ("a direct child's alias denoteth the same recursive input", count "(let smaller ^ n yield smaller count)", two ++ " count", two),
        ( "a rebound first child leaveth the second input structural",
          """
          let right:[x:nat; y:nat; nat] ^ match x,y {
            zero,_ ^ zero,
            n next,zero ^ zero,
            n next,m next ^ (let n ^ n next yield n right m) next
          }
          """,
          two ++ " right " ++ three,
          three
        ),
        ( "nested recursion retaineth an outer induction hypothesis",
          count
            """
            (let local:[nat;nat] ^ {
              zero ^ n count,
              m next ^ m local
            } yield n local)
            """,
          two ++ " count",
          two
        ),
        ( "nested deep recursion retaineth an outer memoised hypothesis",
          """
          let deep:[nat;nat] ^ {
            zero ^ zero,
            zero next ^ zero next,
            (n next) next ^ (let local:[nat;nat] ^ {
              zero ^ (n next) deep,
              zero next ^ (n next) deep,
              (m next) next ^ (m next) local
            } yield n local) next
          }
          """,
          four ++ " deep",
          four
        ),
        ( "overlapping memo records preserve their respective recursive results",
          """
          let deep:[nat;nat] ^ {
            zero ^ zero,
            zero next ^ zero next,
            (n next) next ^ match n {
              zero ^ (let inner:[nat;nat] ^ {
                zero ^ zero next,
                zero next ^ zero next,
                (m next) next ^ match m {
                  zero ^ match zero {
                    zero ^ (zero deep) keep (zero inner),
                    _ next ^ zero
                  },
                  k next ^ (k inner) next
                }
              } yield ((zero next) next) inner) next,
              k next ^ (k deep) next
            }
          }
          """,
          two ++ " deep",
          "zero next"
        ),
        ( "a recursive lambda retaineth its binder annotation",
          "let count:[nat;nat] ^ {x:nat ^ match x {zero ^ zero, n next ^ (n count) next}}",
          two ++ " count",
          two
        ),
        ( "mutual descendant records retain quantified accumulators",
          """
          type left:* { stop:left, step:[right;left] }
          type right:* { back:[left;right] }
          let accumulate:[left;nat;nat] ^ {
            stop,total ^ total,
            (child back) step,total ^ child accumulate (total next)
          }
          """,
          "((stop back) step) accumulate (zero next)",
          two
        ),
        ( "course-of-values recursion crosses an indexed peer",
          """
          type plain:* { stop:plain, from_indexed:[zero indexed;plain] }
          type indexed:[nat;*] { to_indexed:[plain;zero indexed] }
          let deep:[plain;nat] ^ {
            stop ^ zero,
            (child to_indexed) from_indexed ^ (child deep) next
          }
          """,
          "((stop to_indexed) from_indexed) deep",
          "zero next"
        ),
        -- an indexed structural input whose indices are earlier inputs.
        ("recursion may match an indexed value whose index is an implicit input", vector ++ "let length:[@A:*; @n:nat; v:A vec n; nat] ^ match v { nil ^ zero, _ cons _ t ^ (t length) next }", pair ++ " length", two),
        ("an indexed recursion's result may mention the index", vector ++ "let map:[@A:*; @B:*; @n:nat; v:A vec n; f:[A; B]; B vec n] ^ match v { nil ^ nil, k cons a t ^ k cons (a f) (t map f) }", pair ++ " map {x ^ x next}", "(zero next) cons @nat (zero next) ((zero cons @nat (zero next) (nil @nat)))"),
        ("an explicit index input is refined in each branch", vector ++ "let cardinality:[@A:*; n:nat; v:A vec n; nat] ^ match v { nil ^ n, k cons _ t ^ (k cardinality t) next }", two ++ " cardinality " ++ pair, two),
        ("an index input may be matched beside its indexed value", vector ++ "let cardinality:[@A:*; n:nat; v:A vec n; nat] ^ match n, v { zero, nil ^ zero, _, k cons _ t ^ (k cardinality t) next }", two ++ " cardinality " ++ pair, two)
      ]
  ]

-- lets that call each other lower to one joint eliminator, so they compute,
-- are proved about, and are refused as single recursive lets are.
mutualTests :: String -> [Test]
mutualTests example =
  normalisesAll
    "mutual lets compute over one type, peers, containers, and indices"
    (compile proofs >>= validateDefinitions)
    [ ("5 odd", "yea"),
      ("6 odd", "nay"),
      ("5 first", "5"),
      ("copse size", "4"),
      ("(({n ^ n next} map copse) size) add 1", "5"),
      ("copse gather empty", "(1 node empty) more ((2 node empty) more ((3 node empty) more ((4 node empty) more empty)))"),
      ("bloom count", "4"),
      ("2 fill", "5"),
      ("3 fill", "yea"),
      ("2 height climb", "4"),
      ("copse sized", "(=1:4 = 4)")
    ]
    : evalOkWith "the runner computeth mutual lets" (example ++ "yield (copse size) add (bloom count)") Map.empty "eval ok: 8"
    : accepts "an input whose type nameth the matched value is refined in each branch" (compile dependent)
    : accepts "a let's requirements are fixed across its peers" (compile "class hath_unit: [A: *; *] { unit: A } let walk: [@A: *; @: A hath_unit; A tree; A] ^ {_ node f ^ f walks} let walks: [@A: *; @: A hath_unit; A forest; A] ^ {empty ^ unit, t more _ ^ t walk}")
    : [ rejectContaining label expected (compile source)
      | (label, expected, source) <-
          [ ("a peer cannot take the matched input itself", descendant, "let f: [n: ℕ; ℕ] ^ match n {0 ^ 0, _ next ^ n g} let g: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n f}"),
            ("a peer cannot take a rebuilt input", descendant, "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ (n next) g} let g: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n f}"),
            ("a peer cannot take a greater input", descendant, "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n g} let g: [n: ℕ; ℕ] ^ (n next) f"),
            ("lets that only call each other never end", descendant, "let f: [n: ℕ; ℕ] ^ n g let g: [n: ℕ; ℕ] ^ n f"),
            ("a peer cannot take an unrelated value", descendant, "let f: [ℕ; ℕ; ℕ] ^ {0, _ ^ 0, _ next, m ^ m g} let g: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n f n}"),
            ("a peer cannot be passed on", "a recursive reference to 'f' must only be called", "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n g} let g: [n: ℕ; ℕ] ^ (let h ^ f yield 0)"),
            ("a peer's rows cover its type", "the match is not exhaustive", "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n g} let g: [ℕ; ℕ] ^ {n next ^ n f}"),
            ("a peer's rows are all used", "case 3 is redundant", "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n g} let g: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n f, _ ^ 0}"),
            ("a peer's call is typed", "cannot unify truth with", "let f: [ℕ; ℕ] ^ {0 ^ 0, n next ^ n g} let g: [ℕ; truth] ^ {0 ^ yea, n next ^ match (n f) {0 ^ yea, _ next ^ nay}}"),
            ("mutual lets need annotations", "'f' is called by a let it calleth, so it needs a type annotation", "let f ^ {0 ^ 0, n next ^ n g} let g: [n: ℕ; ℕ] ^ n f"),
            ("mutual lets need an input to recur on", "'f' needs a structurally decreasing input", "let f: ℕ ^ g let g: ℕ ^ f"),
            ("mutual lets recur over types of one group", "'f', 'g' call each other, so they must recur over one type, mutual types, or a type and what containeth it", "let f: [truth; ℕ] ^ {yea ^ 0 g, nay ^ 0} let g: [ℕ; ℕ] ^ {0 ^ 0, n next ^ yea f}"),
            ("mutual lets share their implicit inputs", "they must take the same implicit inputs", "let f: [@A: *; A tree; ℕ] ^ {_ node f ^ f g} let g: [ℕ forest; ℕ] ^ {empty ^ 0, t more _ ^ t f}"),
            ("mutual lets agree in their implicit inputs' types", "cannot unify", "let f: [@A: *; @a: A; A tree; ℕ] ^ {_ node l ^ l g} let g: [@A: *; @a: ℕ; A forest; ℕ] ^ {empty ^ 0, t more _ ^ t f}"),
            ("mutual lets need plain indices", "each index of its structural input must be an input", "let f: [1 up; ℕ] ^ {_ raise d ^ d g} let g: [@n: ℕ; n down; ℕ] ^ {_ lower ^ (0 raise (start lower)) f}"),
            ("mutual lets need types without path constructors", "they must recur over types without path constructors", "type wheel: * { hub: wheel, arm: [wheel; wheel], rim: {_ ^ wheel} path hub hub } let f: [wheel; ℕ] ^ {hub ^ 0, w arm ^ w g, i rim ^ 0} let g: [wheel; ℕ] ^ {hub ^ 0, w arm ^ w f, i rim ^ 0}"),
            ("a type in the cycle is no mutual let", "declaration cycle: f -> f_type", "let f: [ℕ; f_type] ^ {_ ^ 0} let f_type: * ^ (0 f) = 0"),
            ("fast declarations are not mutual", "declaration cycle: f -> g", "fast f: [ℕ; ℕ effect] ^ {n ^ n g} fast g: [ℕ; ℕ effect] ^ {n ^ n f}")
          ]
      ]
  where
    compile = compileWithEquality "mutual_recursion.tung" . (example ++)
    descendant = "a recursive call must pass a descendant of the matched input"
    proofs =
      """
      let both: [@a, @b, @c, @d: ℕ; a = b; c = d; (a add c) = (b add d)] ^ {=1, =1 ^ =1}
      let raised: [@a, @b: ℕ; a = b; (a next) = (b next)] ^ {=1 ^ =1}
      let sized: [@A: *; t: A tree; (({a: A ^ a} map t) size) = (t size)] ^ match t {
        _ node f ^ (f all_sized) raised
      }
      let all_sized: [@A: *; f: A forest; (({a: A ^ a} maps f) sizes) = (f sizes)] ^ match f {
        empty ^ =1,
        t more f ^ (t sized) both (f all_sized)
      }
      """
    dependent =
      """
      let absurd: [@A: *; nay = yea; A] ^ {}
      let halve: [n: ℕ; (n even) = yea; ℕ] ^ match n {0 ^ {_ ^ 0}, m next ^ {p ^ m halve_odd p}}
      let halve_odd: [n: ℕ; p: (n odd) = yea; ℕ] ^ match n {0 ^ p absurd, m next ^ (m halve p) next}
      """

rejectionTests :: [Test]
rejectionTests =
  [ rejectContaining label expected (compile source)
  | (label, expected, source) <-
      [ ("a shadowing value is not the former child", "a recursive call must pass a direct child of the matched input", count "(let n ^ zero yield n count)"),
        ("an explicit index argument must be the child's index", "cannot unify zero with v3", vector ++ "let cardinality:[@A:*; n:nat; v:A vec n; nat] ^ match v { nil ^ n, k cons _ t ^ (zero cardinality t) next }"),
        ("a recursive lambda cannot ignore a wrong binder annotation", "cannot unify string with nat", "let count:[nat;nat] ^ {x:string ^ match x {zero ^ zero, n next ^ (n count) next}}"),
        ("a rebuilt matched input is not a descendant", "a recursive call must pass a direct child of the matched input", count "(n next) count"),
        ("no implicit input followeth the structural input", "implicit inputs after the structural input are not supported", "let bad:[x:nat; @y:nat; nat] ^ match x { zero ^ zero, n next ^ n bad @y }"),
        ( "an inner child is not an outer induction hypothesis",
          "a recursive call must pass a direct child of the matched input",
          count
            """
            (let local:[nat;nat] ^ {
              zero ^ zero,
              m next ^ (m count) keep (m local)
            } yield n local)
            """
        )
      ]
  ]

count :: String -> String
count body = "let count:[x:nat;nat] ^ match x { zero ^ zero, n next ^ (" ++ body ++ ") next }"

vector, pair :: String
vector = "type vec:[A:*; [nat; *]] { nil:A vec zero, cons:[n:nat; head:A; tail:A vec n; A vec (n next)] } "
pair = "((zero next) cons @nat zero (zero cons @nat zero (nil @nat)))"

two, three, four :: String
two = "((zero next) next)"
three = "(" ++ two ++ " next)"
four = "(" ++ three ++ " next)"

compile :: String -> Either String SourceProgram
compile = compileAs "dependent_recur.tung" . (prefix ++)
  where
    prefix =
      """
      type nat:* { zero:nat, next:[nat;nat] }
      let keep:[x:nat;y:nat;nat] ^ x

      """
