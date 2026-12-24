-- | the source structure editors read, from one parse: token roles for
-- colouring, the tokens, declarations, and imports of the concrete tree, and
-- each local binder's scope, so no client relexeth or reparseth tung.
module Tung.Highlight
  ( SourceSyntax (..),
    DeclarationSummary (..),
    ImportSummary (..),
    sourceSyntaxSummary,
  )
where

import Data.Char (isSpace)
import Data.List (dropWhileEnd, intercalate, isPrefixOf)
import Data.Map.Strict qualified as Map
import Tung.Concrete (Leaf (..), NodeKind (..), Tree (..), treePieces, treeSpan)
import Tung.Source.Parse (SourceRole (..), sourceSyntax)
import Tung.Token

data SourceSyntax = SourceSyntax
  { syntaxRoles :: [(Int, Int, String, [String])],
    syntaxTokens :: [(Int, Int, String)],
    syntaxDeclarations :: [DeclarationSummary],
    syntaxImports :: [ImportSummary],
    -- each local binder and the span where it is seen.
    syntaxScopes :: [(Int, Int, Int, Int)]
  }

-- a `let`, `type`, `class`, `bizen`, or `axiom` from its keyword, or a member
-- from its start: a constructor, a field, a class's member, or a bizen's row.
-- the header endeth where the body beginneth: after `^`, at the brace of a
-- type, class, or bizen, or at a row's `^`; one without a body is all header.
data DeclarationSummary = DeclarationSummary
  { declarationKind :: String,
    declarationStart :: Int,
    declarationEnd :: Int,
    declarationHeaderEnd :: Int,
    declarationShown :: Bool,
    declarationDoc :: Maybe String
  }

data ImportSummary = ImportSummary
  { importPath :: String,
    importAlias :: Maybe String,
    importStart :: Int,
    importEnd :: Int
  }

sourceSyntaxSummary :: String -> SourceSyntax
sourceSyntaxSummary source =
  SourceSyntax
    { syntaxRoles = [(start, end, role, modifiers) | (start, (end, role, modifiers)) <- Map.toAscList (Map.fromList [(spanStart span, (spanEnd span, role, modifiers)) | SourceRole span role modifiers <- roles])],
      syntaxTokens = [(spanStart pieceSpan, spanEnd pieceSpan, kind token) | Piece {pieceSpan, pieceKind = Lexeme token} <- treePieces tree],
      syntaxDeclarations = [summary | TreeNode DeclarationNode children <- nodes, Just summary <- declaration children : map memberRow (instanceRows children)],
      syntaxImports = [summary | TreeNode DeclarationNode children <- nodes, Just summary <- [bring children]],
      syntaxScopes = [(spanStart binder, spanEnd binder, spanStart scope, spanEnd scope) | (binder, scope) <- scopes]
    }
  where
    (tree, roles, scopes) = sourceSyntax source
    nodes = universe tree
    kind = \case
      TIdent name | name `elem` keywordNames -> "keyword"
      TIdent _ -> "name"
      TText _ -> "string"
      TUnicode _ -> "character"
      TNatural _ -> "number"
      TInteger _ -> "number"
      TFloat _ -> "number"
      token | isKeywordToken token -> "keyword"
      _ -> "punctuation"

universe :: Tree -> [Tree]
universe tree =
  tree : case tree of
    TreeNode _ children -> concatMap universe children
    TreeLeaf _ -> []

-- the rows in a bizen's own brace.
instanceRows :: [Tree] -> [[Tree]]
instanceRows children =
  [ row
  | TreeLeaf Leaf {leafPiece = Just keyword} : _ <- [children],
    pieceToken keyword == Just TInstance,
    TreeNode BracketNode inside <- children,
    TreeNode RowNode row <- inside
  ]

memberRow :: [Tree] -> Maybe DeclarationSummary
memberRow children = do
  SourceSpan start end <- treeSpan (TreeNode RowNode children)
  let headerEnd = minimum (end : [spanStart (pieceSpan caret) | TreeLeaf Leaf {leafPiece = Just caret} <- children, pieceToken caret == Just TMapsTo])
  Just (DeclarationSummary "member" start end headerEnd False (documentation children))

declaration :: [Tree] -> Maybe DeclarationSummary
declaration children = do
  let pieces = concatMap treePieces children
  (shown, keyword) <- case pieces of
    first : second : _ | pieceToken first == Just TExport -> Just (True, second)
    first : _ -> Just (False, first)
    [] -> Nothing
  token <- pieceToken keyword
  -- a constructor, a field, or a class's member beginneth with its name.
  let member = case (token, pieces) of
        (TIdent _, _ : colon : _) -> pieceToken colon == Just TColon
        _ -> False
  SourceSpan _ end <- treeSpan (TreeNode DeclarationNode children)
  let headerEnd
        | token `elem` [TType, TRecord, TClass, TInstance] = last (end : [spanStart (pieceSpan open) | TreeNode BracketNode (TreeLeaf Leaf {leafPiece = Just open} : _) <- children, pieceToken open == Just TLBrace])
        | otherwise = case dropWhile (not . isSign) children of
            _ : next : _ | Just (SourceSpan start _) <- treeSpan next -> start
            _ -> end
  if member || token `elem` [TLet, TFix, TType, TRecord, TClass, TInstance, TAxiom]
    then Just (DeclarationSummary (if member then "member" else pieceText keyword) (spanStart (pieceSpan keyword)) end headerEnd shown (documentation children))
    else Nothing
  where
    isSign = \case
      TreeLeaf Leaf {leafPiece = Just piece} -> pieceToken piece == Just TMapsTo
      _ -> False

-- the last doc comment before a declaration: `##` lines, or `/** … */`.
documentation :: [Tree] -> Maybe String
documentation children = case children of
  TreeLeaf Leaf {leafLeading} : _ -> case reverse (groups leafLeading) of
    group : _ | let doc = cleaned group, not (null doc) -> Just doc
    _ -> Nothing
  TreeNode _ inner : _ -> documentation inner
  [] -> Nothing
  where
    -- consecutive `##` lines form one group; a block doc is its own.
    groups = go []
      where
        go current = \case
          [] -> [reverse current | not (null current)]
          Piece {pieceKind = Comment _, pieceText} : rest
            | "##" `isPrefixOf` pieceText -> go (pieceText : current) rest
            | "/**" `isPrefixOf` pieceText -> [reverse current | not (null current)] ++ [[pieceText]] ++ go [] rest
          Piece {pieceKind = Space, pieceText} : rest | length (filter (== '\n') pieceText) <= 1 -> go current rest
          _ : rest -> [reverse current | not (null current)] ++ go [] rest
    cleaned = \case
      [block] | "/**" `isPrefixOf` block -> clean [dropWhile (`elem` " \t") (stripStar line) | line <- lines (dropEnd 2 (drop 3 block))]
      group -> clean [dropWhile (`elem` " \t") (drop 2 line) | line <- group]
    stripStar line = case dropWhile isSpace line of
      '*' : rest -> rest
      _ -> line
    dropEnd count = reverse . drop count . reverse
    clean = intercalate "\n" . dropWhileEnd null . dropWhile null . map trim
    trim = dropWhile isSpace . dropWhileEnd isSpace

bring :: [Tree] -> Maybe ImportSummary
bring children = case concatMap treePieces children of
  keyword : rest | pieceToken keyword == Just TImport -> do
    let (path, alias) = segments rest
    first : _ <- Just path
    pure (ImportSummary (concatMap pieceText path) (pieceText <$> alias) (spanStart (pieceSpan first)) (spanEnd (pieceSpan (last path))))
  _ -> Nothing
  where
    segments = \case
      name : dot : more | isName name, pieceToken dot == Just TDot -> let (path, alias) = segments more in (name : dot : path, alias)
      [name, alias] | isName name, isName alias -> ([name], Just alias)
      name : _ | isName name -> ([name], Nothing)
      _ -> ([], Nothing)
    isName piece = case pieceToken piece of
      Just (TIdent _) -> True
      _ -> False
