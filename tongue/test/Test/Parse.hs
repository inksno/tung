-- declaration and expression syntax, application order, and malformed separators.
module Test.Parse (group) where

import Data.List (sortOn)
import Test.Harness (Test, expectEq, filesWithExtension, integerSource, parseErr, parseOk, propertyTest)
import Test.QuickCheck qualified as QuickCheck
import Tung (Leaf (..), NodeKind (..), Piece (..), PieceKind (..), SourceFailure (..), SourceSpan (..), SourceSyntax (..), Token (..), Tree (..), sourceSyntaxSummary, sourceTree, treeText)
import Tung.Source (Declaration (..), parseExpression, parseProgram, parseSource, recoverSnapshot, sketch, sourceSnapshot)

group :: IO [Test]
group =
  pure $
    map (uncurry parseOk) accepted
      ++ map (\(name, expected, source) -> parseErr name expected source) rejected
      ++ importCases
      ++ map expressionCase expressions
      ++ parserProperties
      ++ recoveryCases
      ++ [treeCorpus, brokenTree, brokenLines, localScopes]

accepted :: [(String, String)]
accepted =
  [ ("inferred value", "let answer ^ +42"),
    ("value annotation", "let answer:ℤ ^ +42"),
    ("declaration endeth at the next declaration", "let answer:ℤ ^ +42 let other ^ +1"),
    ("value annotation may be a quantified function type", "let identity:[@a:*; [a; a]] ^ { x ^ x }"),
    ("an inferred slot type", "let identity: [x:;] ^ x"),
    ("a class with several parents", "class child:[a:*; *] a hath_≍, a hath_one {}"),
    ("an inferred result after a bare slot", "let identity: [ℤ;] ^ {x ^ x}"),
    ("bare slots describe a function value", "let identity:[@a:*; a; a] ^ { x ^ x }"),
    ("named slot with inferred result", "let identity:[@a:*; x: a;] ^ x"),
    ("type parameters before value arguments", "let constant:[@a:*; @b:*; x:a; _:b; a] ^ x"),
    ("names before one colon share its type", "let constant:[@a, @b:*; x, y:a; _:b; a] ^ x let twice:[@: o₀, @: o₁:*; *] ^ o₀"),
    ("patterns before one colon share its type", "let add:[a lower, b lower:; ℕ] ^ a + b"),
    ("constraints, then type parameters, then values", "let keep:[@a:*; @:a hath_≍; @b:*; x:a; y:b; a] ^ x"),
    ("quantified parameter kind may be a type constructor", "let choose:[f:[@a:[*; *]; ℤ a; ℤ]; ℤ] ^ +1"),
    ("named prefix and nested bare argument", "let f: [@b:*; @c:*; @d:*; x:; y: b; [c; d]; d] ^ { z ^ z }"),
    ("infix slot pattern with or without grouping", "type ∧: [a:*; b:*; *] { both: [a; b; a ∧ b] } let f:[(a both b): a ∧ b; ℤ] ^ +1 let g:[a both b: a ∧ b; ℤ] ^ +1"),
    ("sorry is an expression", "let answer:ℤ ^ sorry"),
    ("a let inside a row", "let next: [ℕ; ℕ] ^ { n ^ (let m ^ n let k: ℕ ^ m yield k + 1) }"),
    ("string-keyed foreign let", "let plus:[ℤ; ℤ; ℤ] ^ 'add_integer' foreign"),
    ("adjacent declarations and final yield", "let x ^ +1 let y ^ +2 yield x + y"),
    ("type aliases", "let count:* ^ ℤ let answer:count ^ +42 let powerset:[a:*; *] ^ a → 𝟚"),
    ("type composition aliases", "let paired:* ^ >{pair, ℤ, string, unicode} let nested:* ^ >{pair, >{pair, ℤ, string}, string}"),
    ("algebraic data", "type option: [a:*; *] { none: a option, some: [a; a option] }"),
    ("adjacent constructor signatures", "type list: [a:*; *] { ∅: a list, ‥: [a; a list; a list] }"),
    ("higher-kinded data parameter", "type free: [f:[*; *]; a:*; *] { done: [a; f free a], more: [(f free a) f; f free a] }"),
    ("nullary signatures and empty data", "type ℕ: * { zero: ℕ, suc: [ℕ; ℕ] } type 𝟘: * {}"),
    ("a function type may start a constructor header", "type _request: [a:*; *] { ask: [[ℤ; a]; a _request], stop: a _request }"),
    ("effect is an ordinary type constructor", "let echo:[string; 𝟙 effect] ^ write let main:𝟙 effect ^ 'x' echo"),
    ("fast declarations take a let header and may be shown", "fast echo:𝟙 effect ^ echo show fast count:[n:ℕ; 𝟙 effect] ^ (n next) count"),
    ("class member with local type parameters", "class owner:[a:*; *] { member:[@b:*; b; a] }"),
    ("higher-order class members", "class catamorphism:[f:[*; *]; *] { gather₀:[@a:*; @b:*; a f; b; [a; b; b]; b] }"),
    ("class parents follow parameters", "class convert:[a:*; b:*; *] a hath_≍ { convert:[a; b] }"),
    ("class member requirement", "class hath_traverse:[f:[*; *]; *] { traverse:[@m:[*; *]; @:m applicative; @a:*; @b:*; a f; [a; b m]; (b f) m] }"),
    ("class without parameters", "class marker:* { mark:ℤ }"),
    ("class with a binary type constructor", "class category:[➝:[*; *; *]; *] { hath_≍:[@a:*; a ➝ a] }"),
    ("a named input that no call writeth", "class category:[@object:*; ➝:[object; object; *]; *] { identity:[@a:object; a ➝ a] } let twice:[@: object:*; @➝:[object; object; *]; *] ^ ➝"),
    ("law sides may contain local blocks", "class identity:[a:*; *] { rule:[x: a; (let y ^ x yield y) = (let z ^ x yield z)] }"),
    ("law parameters use ordinary bracket parsing", "class identity:[a:*; *] { rule:[x:; x = x] }"),
    ("bizen members are rows that take inputs as patterns", "bizen:[@a:*; @:a hath_≍; (a box) hath_≍] { (x box) ≍ (y box) ^ x ≍ y }"),
    ("bizen uses second-is-function order", "class convert:[a:*; b:*; *] { convert:[a; b] } bizen:ℤ convert string { x convert ^ 'x' }"),
    ("bizen heads may be function types", "bizen:[@a:*; a; a] marker {} bizen:ℤ marker [@a:*; a; a] (ℤ list) {}"),
    ("commas part bizen members", "bizen:ℤ linked { x first ^ x, @a x second ^ x first, third @_ ^ +1 }"),
    ("show prefixeth declarations", "show let answer ^ +42 show let count:* ^ ℤ show type option: [a:*; *] { none: a option, some: [a; a option] } show class hath_≍:[a:*; *] { ≍:[a; a; 𝟚] }"),
    ("re-exports", "bring file.tung show file~value show file~first, file~second"),
    ("matches", "yield match +1, 'yes' { +0, 'yes' ^ +1, _, _ ^ +0 }"),
    ("anonymous curried function", "yield {x, y, z ^ z}"),
    ("empty consuming match", "yield match x {}"),
    ("local blocks", "yield (let x ^ +1 let y ^ +2 yield x + y)")
  ]

rejected :: [(String, String, String)]
rejected =
  [ ("bare final expression requireth yield", "expected a declaration: let, fast, type, bundle, class, bizen, axiom, have, bring, or show", "42"),
    ("axiom requireth a type annotation", "expected 'name:' after axiom", "axiom bad"),
    ("type composition requireth a closing brace", "expected ',' or '}' after composition item", "let bad:* ^ >{pair, ℤ, string"),
    ("declaration requireth a body", "expected an expression", "let answer ^"),
    ("fast requireth a name", "expected fast name", "fast : 𝟙 effect ^ x"),
    ("a definition is written with ^", "expected ':' or '^' after let name", "let answer +42"),
    ("value annotation requireth ^", "expected '^' after let annotation", "let answer:ℤ +42"),
    ("function annotation requireth ^", "expected '^' after let annotation", "let identity:[x:ℤ; ℤ] x"),
    ("value annotation requireth a type", "expected an expression", "let answer: ^ +42"),
    ("omitted argument types require positional binders", "expected an expression", "let bad:[x:[]; ℤ] ^ x"),
    ("duplicate type parameters", "'a' nameth two slots of one bracket", "let bad:[@a:*; @a:*; x:a; a] ^ x"),
    ("nested quantifiers have distinct names", "'a' nameth two slots of one bracket", "let bad:[f:[@a:*; @a:*; a; a]; ℤ] ^ +1"),
    ("polymorphic type parameter requireth a kind", "implicit parameters require '@name:type', '@_:type', or '@:requirement'", "let bad:[@a; x:a; a] ^ x"),
    ("type parameter requireth a name", "implicit parameters require '@name:type', '@_:type', or '@:requirement'", "let bad:[@a:*; @; x:a; a] ^ x"),
    ("named slots precede bare slots", "named slots and requirements must precede bare slots", "let bad: [@a:*; @b:*; @c:*; x:; a; y: b; c] ^ x"),
    ("a comma doth not separate bare slots", "a bracket's slots are separated by ';', and ',' joineth names that share one type, as in [a, b: A; B]", "let bad:[[ℤ, ℤ]; ℤ] ^ x"),
    ("a slot group requireth a colon", "a bracket's slots are separated by ';', and ',' joineth names that share one type, as in [a, b: A; B]", "let bad:[x, y; ℤ] ^ x"),
    ("class member requireth a bracketed type", "expected a class member, as name: type, or '}'", "class bad:[a:*; *] { member a }"),
    ("a class signature endeth in a kind", "brackets requireth a final result expression", "class bad:[a:*] {}"),
    ("a let bracket requireth a result", "end the bracket with ';' to infer it", "let identity: [x: ℤ] ^ x"),
    ("a comma requireth another parent", "expected a class's parent, or '{' and its members", "class bad:[a:*; *] a hath_≍, {}"),
    ("a class requireth members", "expected a class's parent, or '{' and its members", "class bad:[a:*; *] let one ^ +1"),
    ("an implicit slot is no result", "end the bracket with ';' to infer it", "let identity: [@a: *] ^ {x: a ^ x}"),
    ("an omitted result needeth an input", "expected an expression", "let bad: [;] ^ +1"),
    ("an inner bracket requireth its result", "expected an expression", "let bad: [x: [ℤ;]; ℤ] ^ +1"),
    ("a class member requireth its result", "expected an expression", "class bad:[a:*; *] { rule:[x:a;] }"),
    ("member brackets require a final result expression", "brackets requireth a final result expression", "class bad:[a:*; *] { rule:[x:a] }"),
    ("bring requireth a path", "expected a bring path", "bring"),
    ("extensionless bring path", "bring path 'often' must end in '.tung'", "bring often"),
    ("qualified type alias name", "declared name 'left~right' must be unqualified", "let left~right:* ^ ℤ"),
    ("qualified constructor name", "declared name 'left~right' must be unqualified", "type value: * { left~right: value }"),
    ("qualified class member name", "declared name 'right~op' must be unqualified", "class left:[a:*; *] { right~op:[a; a] }"),
    ("a class member hath no body", "expected ',' or '}' after a class member", "class bad:[a:*; *] { same:[x: a; a] ^ x }"),
    ("bizen evidence cannot be shown", "show must precede a let, fast, type, bundle, class, or axiom declaration or a name", "show bizen:ℤ missing {}"),
    ("have cannot be shown", "show must precede a let, fast, type, bundle, class, or axiom declaration or a name", "show have R ring"),
    ("have writeth no marker before a requirement", "a requirement shared by have is written without '@:'", "have @: R ring"),
    ("have shareth no explicit input", "have shareth implicit names", "have a: ℤ"),
    ("have shareth no searched name", "have shareth implicit names", "have @A, @: B: *"),
    ("a shared name is not a discard", "a name shared by have cannot be '_'", "have @_: *"),
    ("have must be file-level", "have declarations must be top-level", "yield (let a ^ 1 have @A: * yield a)"),
    ("foreign let requireth an annotation", "a foreign binding requireth a type annotation", "let plus ^ 'add_integer' foreign"),
    ("foreign marker cannot be nested", "foreign bindeth only an annotated top-level let", "let bad:ℤ ^ ('add_integer' foreign)"),
    ("foreign let must be file-level", "foreign bindings must be top-level", "let outer: [_:;] ^ (let plus:[ℤ; ℤ; ℤ] ^ 'add_integer' foreign yield +1)"),
    ("use alias must be unqualified", "bring alias 'list~short' must be one plain name", "bring collection/list.tung list~short"),
    ("use alias must be slash-free", "bring alias 'sequence/list' must be one plain name", "bring collection/list.tung sequence/list"),
    ("show requireth a name", "show must precede a let, fast, type, bundle, class, or axiom declaration or a name", "show"),
    ("show cannot prefix use", "show must precede a let, fast, type, bundle, class, or axiom declaration or a name", "show bring often.tung"),
    ("show cannot prefix an expression", "show must precede a let, fast, type, bundle, class, or axiom declaration or a name", "show +42"),
    ("local block requireth yield", "expected a declaration: let, fast, type, bundle, class, bizen, axiom, have, bring, or show", "yield (let x ^ +1 x)"),
    ("no comma before a closing brace", "expected a constructor, as name: type, or '}'", "type bit: * { low: bit, }"),
    ("a constructor needeth a name", "a constructor needeth a name", "type bit: * { _: bit }"),
    ("type requireth a body", "expected type name and ':signature'", "type option"),
    ("data header requireth a result kind", "brackets requireth a final result expression", "type box: [a:*] { box: [a; a box] }"),
    ("constructor signature requireth a result", "expected an expression", "type box: [a:*; *] { box: [] }"),
    ("a class member beginneth with its name", "expected a class member, as name: type, or '}'", "class bad:[a:*; *] { a bad: a }"),
    ("match arm requireth ^", "expected '^' after patterns", "yield match +1 { _ +1 }"),
    ("dollar requireth a left expression", "expected an expression", "yield $ + +1 +2"),
    ("dollar requireth a function", "expected an expression", "yield a f $"),
    ("association markers must touch their bodies", "expected '^' after patterns", "yield < {+, +1, +2}"),
    ("association requireth a combining function", "composition requireth a function and at least two operands", "yield >{}"),
    ("association requireth values", "composition requireth a function and at least two operands", "yield <{f}"),
    ("association requireth at least two values", "composition requireth a function and at least two operands", "yield >{f, a}"),
    ("a bizen member is no declaration", "expected a member, as name ^ value or a name ^ value", "bizen:ℤ hath_≍ { ≍ ^ same, type inner:* {} }"),
    ("a bizen member is headed by its name", "expected a member, as name ^ value or a name ^ value", "bizen:ℤ hath_≍ { 'a' ^ same }"),
    ("commas part bizen members", "expected ',' or '}' after a member", "bizen:ℤ hath_≍ { ≍ ^ same; ≭ ^ other }"),
    ("bizen requireth named members", "expected '{' after bizen type", "bizen:ℤ hath_≍ ^ same")
  ]

importCases :: [Test]
importCases =
  [ expectEq ("complete use " ++ source) (Right [ImportDeclaration path alias]) (parseSource source)
  | path <- ["often.tung", "collection/list.tung", "a.extra.tung", "pkg.one/query.tung"],
    alias <- [Nothing, Just "chosen"],
    let source = "bring " ++ path ++ maybe "" (" " ++) alias
  ]

-- each expression and its location-free sketch, function first.
expressions :: [(String, String, String)]
expressions =
  [ ("term type ascription", "(+1: ℤ)", "(+1: ℤ)"),
    ("field access expression", "person.age", "person.age"),
    ("chained bundle access expression", "person.address.city", "person.address.city"),
    ("left-associated sequence", "<{+, a, b, c, d}", "(+ (+ (+ a b) c) d)"),
    ("right-associated sequence", ">{‥, a, b, c, d}", "(‥ a (‥ b (‥ c d)))"),
    ("separated left marker remaineth an ordinary name", "+1 < (+2)", "(< +1 +2)"),
    ("separated right marker remaineth an ordinary name", "+1 > (+2)", "(> +1 +2)"),
    ("ℤ match pattern", "match +1 { +0 ^ +2, _ ^ +3 }", "match +1 {+0 ^ +2, _ ^ +3}"),
    ("';' joineth rows sharing a result", "match +1 { +0; +1 ^ +2, _ ^ +3 }", "match +1 {+0 ^ +2, +1 ^ +2, _ ^ +3}"),
    ("multi-pattern match preserves order", "match +1, +2, +3 { +0, +1, +2 ^ +4 }", "match +1, +2, +3 {+0, +1, +2 ^ +4}"),
    ("a slot group is one slot per name", "[@a, @b: *; x, y: a; b]", "[@a: *; @b: *; x: a; y: a; b]"),
    ("string match pattern", "match 'yes' { 'yes' ^ +1, _ ^ +0 }", "match 'yes' {'yes' ^ +1, _ ^ +0}"),
    ("second term is function", "+1 + +2", "(+ +1 +2)"),
    ("an unsigned literal is a natural", "match 1 { 0 ^ 2 }", "match 1 {0 ^ 2}"),
    ("explicit types are separate from value argument order", "a f @string @(string list) b", "(f a @string @(list string) b)"),
    ("explicit type application alone", "f @ℤ", "(f @ℤ)"),
    ("a skipped implicit argument is a bare `@`", "a f @ @(d ▷ e) b", "(f a @ @(▷ d e) b)"),
    ("dollar application accepteth type inputs", "a $f @string b", "(f a @string b)"),
    ("unmarked sequence sendeth every argument", "a f b g", "(f a b g)"),
    ("dollar bare segment", "a f $h b g", "(h (f a) b g)"),
    ("dollar accepteth space before function", "a f $ h b g", "(h (f a) b g)"),
    ("dollar chain", "a f $g b $h c", "(h (g (f a) b) c)"),
    ("dollar bare tail is function first", "a f $g b c $h d", "(h (g (f a) b c) d)"),
    ("a parenthesised function after a dollar is one term", "a f $ (b g c) $ h d", "(h ((g b c) (f a)) d)"),
    ("dollar keepeth multiple parenthesised arguments separate", "a f $ if (a some) none", "(if (f a) (some a) none)"),
    ("anonymous function argument", "l gather₁ natural~zero {n, _ ^ n suc}", "(gather₁ l natural~zero {n, _ ^ (suc n)})")
  ]

expressionCase :: (String, String, String) -> Test
expressionCase (name, source, expected) = expectEq name (Right expected) (sketch <$> parseExpression source)

parserProperties :: [Test]
parserProperties =
  [ propertyTest ("property: top-level let boundary " ++ show separator) $
      QuickCheck.forAll (QuickCheck.chooseInteger (-999, 999)) \first ->
        QuickCheck.forAll (QuickCheck.chooseInteger (-999, 999)) \second ->
          let source = "let first ^ " ++ integerSource first ++ separator ++ "let second ^ " ++ integerSource second
              summary declarations = [(declarationName, sketch declarationBody) | Declaration {..} <- declarations]
           in QuickCheck.counterexample source (fmap summary (parseSource source) QuickCheck.=== Right [("first", integerSource first), ("second", integerSource second)])
  | separator <- [" ", "\n", "\t", " # boundary\n", " /* boundary */ "]
  ]

-- recovery collecteth complete syntax without weakening the strict parser.
recoveryCases :: [Test]
recoveryCases =
  [ expectEq "recovery reuseth complete declarations and yield" (parseProgram complete, []) $
      let (declarations, yielded, failures) = recoverSnapshot (sourceSnapshot complete)
       in (Right (map snd declarations, yielded), failures),
    expectEq "recovery retaineth UTF-16 spans and the final yield" ([Just (SourceSpan 9 15), Just (SourceSpan 45 50)], ["before", "after"], Just "sorry", [Just (SourceSpan 39 40)]) $
      let (declarations, yielded, failures) = recoverSnapshot (sourceSnapshot broken)
       in (map fst declarations, names declarations, sketch <$> yielded, map failureSpan failures),
    parseErr "recovered syntax remaineth a strict parse failure" "expected an expression" broken
  ]
    ++ [ expectEq label (expected, Nothing, 1) (summary source)
       | (label, source, expected) <-
           [ ("recovery doth not promote members from a malformed class", "class broken:* {\nnested:ℤ ^ sorry\n}\nlet after:ℤ ^ sorry", ["after"]),
             ("an unclosed delimiter preventeth suffix recovery", "let before:ℤ ^ sorry\nclass broken:* {\nlet nested:ℤ ^ sorry\nlet after:ℤ ^ sorry", ["before"]),
             ("a lexical error retaineth only complete prefix declarations", "let before:ℤ ^ sorry\nlet broken ^ '\nlet after:ℤ ^ sorry", ["before"])
           ]
       ]
  where
    complete = "let before:ℤ ^ sorry\nyield sorry"
    broken = "# 😀\nlet before:ℤ ^ sorry\nlet broken ^ )\nlet after:ℤ ^ sorry\nyield sorry"
    names declarations = [declarationName | (_, Declaration {declarationName}) <- declarations]
    summary source =
      let (declarations, yielded, failures) = recoverSnapshot (sourceSnapshot source)
       in (names declarations, sketch <$> yielded, length failures)

-- every source's tree joineth to its text; each top-level child is one parsed
-- declaration, and a bracket with marked children holdeth nothing else but
-- separators.
treeCorpus :: Test
treeCorpus = do
  files <- concat <$> traverse (filesWithExtension ".tung") ["../library", "../byspel", "test/fixture"]
  problems <- concat <$> traverse check files
  pure (if null problems then Nothing else Just (unlines (take 8 problems)))
  where
    check file = do
      source <- readFile file
      let tree = sourceTree source
          children = case tree of
            TreeNode FileNode nodes -> nodes
            _ -> []
          declarations = length [() | TreeNode DeclarationNode _ <- children]
          expected = either (const (-1)) (\(found, yielded) -> length found + maybe 0 (const 1) yielded) (parseProgram source)
      pure $
        [file ++ ": the tree's text differeth from the source" | treeText tree /= source]
          ++ [file ++ ": " ++ show declarations ++ " declaration nodes for " ++ show expected ++ " declarations" | declarations /= expected]
          ++ [file ++ ": a top-level child is no declaration" | not (all topLevel children)]
          ++ [file ++ ": a bracket mixeth marked items with " ++ show (map treeText stray) | stray@(_ : _) <- map strayItems (brackets tree)]
    topLevel = \case
      TreeNode DeclarationNode _ -> True
      TreeLeaf Leaf {leafPiece = Nothing} -> True
      _ -> False
    brackets = \case
      node@(TreeNode BracketNode children) -> node : concatMap brackets children
      TreeNode _ children -> concatMap brackets children
      TreeLeaf _ -> []
    strayItems = \case
      TreeNode BracketNode children
        | inside@(_ : _) <- drop 1 (take (length children - 1) children),
          any marked inside ->
            [child | child <- inside, not (marked child), not (separator child)]
      _ -> []
    marked = \case
      TreeNode kind _ -> kind `elem` [DeclarationNode, ItemNode, RowNode]
      _ -> False
    separator = \case
      TreeLeaf Leaf {leafPiece = Just Piece {pieceKind = Lexeme token}} -> token `elem` [TComma, TSemicolon]
      _ -> False

brokenTree :: Test
brokenTree =
  expectEq
    "an unreadable region is one broken node between declarations"
    ([DeclarationNode, BrokenNode, DeclarationNode], source)
    ( case sourceTree source of
        tree@(TreeNode FileNode children) -> ([kind | TreeNode kind _ <- children], treeText tree)
        tree -> ([], treeText tree)
    )
  where
    source = "let a ^ 1\nlet b ^\nlet c ^ 2\n"

-- a line of an unreadable region endeth where it is written: neither its node
-- nor its binders' scope reacheth into the lines after it.
brokenLines :: Test
brokenLines =
  expectEq
    "each line of an unreadable region hath its own node and scopes"
    (["let b ^ {x ^ x}", "let c ^ 2"], ["x ^ x"])
    ( [text | TreeNode FileNode children <- [sourceTree source], TreeNode BrokenNode region <- children, node@(TreeNode DeclarationNode _) <- region, text <- [dropWhile (== '\n') (treeText node)]],
      [take (end - start) (drop start source) | (_, _, start, end) <- syntaxScopes (sourceSyntaxSummary source)]
    )
  where
    source = "let a ^ (\nlet b ^ {x ^ x}\nlet c ^ 2"

-- each local binder is seen from itself to the end of what bindeth it: a
-- slot by the later slots and the body, a block's let by the rest of the
-- block, a row's pattern by its row, and a class's parameter by its members.
localScopes :: Test
localScopes =
  expectEq
    "the parser scopeth each local binder"
    [ ("n", "n: ℕ; x: n fan; ℕ] ^ (let k ^ n yield {0 ^ k, m next ^ m} x)"),
      ("x", "x: n fan; ℕ] ^ (let k ^ n yield {0 ^ k, m next ^ m} x)"),
      ("k", "k ^ n yield {0 ^ k, m next ^ m} x)"),
      ("m", "m next ^ m"),
      ("next", "next ^ m"),
      ("A", "A: *; *] { get: A }"),
      ("p", "p: [y: ℕ; ({z: ℕ ^ z} y) = y]; ℕ] ^ {@c ^ c}"),
      ("y", "y: ℕ; ({z: ℕ ^ z} y) = y]"),
      ("z", "z: ℕ ^ z"),
      ("c", "c ^ c")
    ]
    [(slice binder, slice scope) | (binderStart, binderEnd, scopeStart, scopeEnd) <- sortOn (\(start, _, _, _) -> start) (syntaxScopes (sourceSyntaxSummary source)), let binder = (binderStart, binderEnd), let scope = (scopeStart, scopeEnd)]
  where
    -- an inner bracket or lambda of a header keepeth its own scope, and a
    -- typed or implicit binder is scoped like a bare one.
    source = "let f: [n: ℕ; x: n fan; ℕ] ^ (let k ^ n yield {0 ^ k, m next ^ m} x)\nclass got: [A: *; *] { get: A }\nlet g: [p: [y: ℕ; ({z: ℕ ^ z} y) = y]; ℕ] ^ {@c ^ c}\n"
    slice (start, end) = take (end - start) (drop start source)
