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
  wellFounded <- fixtureSource "wellfounded.tung"
  accessible <- loadLibrary ["type/accessible.tung", "collection/list_theorem.tung", "number/natural.tung", "often.tung"]
  pure (wellFoundedTests accessible wellFounded ++ boundedTests accessible ++ positiveTests ++ indexRecursionTests accessible indexed ++ indexMemoTests memo ++ functionRecursionTests accessible functions ++ rejectionTests)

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
      ("(three pack) selfsame", "(reflect:(three pack) = (three pack))")
    ]
    : [ rejectContaining label "cannot unify" (compile (example ++ source))
      | (label, source) <-
          [ ("a callback cannot recurse at the same measure", "let bad:[n:unary; unary] ^ {_ ^ unary} wellfounded_recur_by {x ^ x} reach {n, again ^ match n { zero ^ zero, m after ^ (m after) again step }} n"),
            ("a callback requires the decrease proof", "let bad:[n:unary; unary] ^ {_ ^ unary} wellfounded_recur_by {x ^ x} reach {n, again ^ match n { zero ^ zero, m after ^ m again }} n")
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
      [("7 halve", "3"), ("(1 ‥ (2 ‥ (3 ‥ empty))) total", "6")],
    evalOkWith "the runner computeth library measure recursion" (prelude ++ "yield (1 ‥ (2 ‥ (3 ‥ empty))) total") Map.empty "eval ok: 6",
    rejectContaining "a number is not below itself" "cannot unify" (compile "let bad: [n: ℕ; n below n] ^ n below_next"),
    rejectContaining "a list is not below its own cardinality" "cannot unify" (compile "let bad: [x: ℕ; l: ℕ list; ((x ‥ l) cardinality) below ((x ‥ l) cardinality)] ^ x ‥_cardinality_below l")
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
        {_ ^ ℕ} wellfounded_recur_by {x ^ x} below_wellfounded
          {n, again ^ match n {
            0 ^ 0,
            1 ^ 0,
            (k next) next ^ (k again (k below_transit (k next) ((k next) next) (k below_next) ((k next) below_next))) + 1
          }} n
      let total: [l:ℕ list; ℕ] ^
        {_:ℕ list ^ ℕ} wellfounded_recur_by cardinality below_wellfounded
          {l, again ^ match l {
            empty ^ 0,
            x ‥ leftover ^ x + (leftover again (x ‥_cardinality_below leftover))
          }} l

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
      ("sample proof", "(reflect:sample = sample)"),
      ("fan_sample fan_depth", "2"),
      ("rose_sample height", "2"),
      ("2 retain reflect", "0")
    ]
    : evalOkWith "the runner computeth pointwise descendant records" (example ++ "yield sample deep_accumulate 4") Map.empty "eval ok: 6"
    : [ rejectContaining label expected (compileFunctions (example ++ source))
      | (label, expected, source) <-
          [ ("an unrelated function cannot supply descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[x:tree; other:[ℕ;tree]; ℕ] ^ match x {tip ^ 0, _ node children ^ (0 other) bad other}"),
            ("a shadowing function cannot supply descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[x:tree;ℕ] ^ match x {tip ^ 0, _ node children ^ (let children:[ℕ;tree] ^ {_ ^ x} yield (0 children) bad)}"),
            ("a function field must return the decreasing value before a recursive call", "cannot unify [natural~ℕ; natural~ℕ] with natural~ℕ", "let bad:[tree;ℕ] ^ {tip ^ 0, _ node children ^ children bad}"),
            ("a generic function input cannot inherit pointwise evidence", "a recursive call must pass a direct child of the matched input", "let bad:[tree;ℕ] ^ {tip ^ 0, _ node children ^ (let run:[call:[ℕ;tree];ℕ] ^ (0 call) bad yield children run)}"),
            ("a function descendant must retain its actual index", "a recursive call must pass a direct child of the matched input", "let bad:[n:ℕ;x:n fan;ℕ] ^ match x {stop ^ 0, children more ^ match reflect children @0 {stop ^ 1, smaller more ^ 0 bad (reflect smaller @1)}}"),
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
      (grown ++ " copy", "(reflect:" ++ grown ++ " = " ++ grown ++ ")"),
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
            ("a deep indexed recursive call must pass the child's actual index", "a recursive call must pass a direct child of the matched input", "let bad:[n:ℕ;x:n chain;ℕ] ^ match x {empty ^ 0,_ link empty ^ 1,_ link (_ link child) ^ 0 bad child}"),
            ("an unrelated indexed value carrieth no descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[@n:ℕ;v:n chain;other:n chain;ℕ] ^ match v {empty ^ 0,_ link _ ^ other bad other}"),
            ("a rebuilt indexed root carrieth no descendant evidence", "a recursive call must pass a direct child of the matched input", "let bad:[@n:ℕ;n chain;ℕ] ^ {empty ^ 0,k link child ^ (k link child) bad}")
          ]
      ]
  where
    compileMemo = compileAs "dependent_index_memo.tung"
    chain3 = "(2 link (1 link (0 link empty)))"
    aliases =
      """
      let named_depth:[@n:ℕ;x:n chain;ℕ] ^ match x {
        empty ^ 0,
        _ link tail ^ (let alias ^ tail yield match alias {
          empty ^ 1,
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
