-- | the canonical two-space tidier for the cli and editor. it parseth the source
-- first and refuseth what doth not parse, reporting the error and changing
-- nothing. `Shorten` rewriteth the tokens, this module buildeth a document
-- from the concrete tree, and `Layout` layeth it out. layout followeth only
-- the tokens, their brackets, and the comments between them: other whitespace
-- in the source never changeth the output, so each concrete syntax tree hath
-- one tidy form, and tidying is idempotent. a final check refuseth output whose tokens
-- or comments
-- differ from the shortened source's. range tidying is not offered, since a
-- canonical form keepeth no source lines.
--
-- - the document walketh the concrete tree: declarations and a bracket's items
--   are the nodes the parser marked, each with its separator; an unmarked
--   inside is one item, and a row's `;` endeth each alternative.
-- - one blank line parteth top-level declarations; consecutive `bring`s stay
--   together, sorted by path, and a block's lets stand on consecutive lines.
-- - a comment keepeth the lexer's attachment, a leading one at its item's
--   indentation, and blank lines written between two comments become one. this
--   is the only layout read from the source; no other blank line surviveth.
-- - a bracket fitteth its line or breaketh. a broken brace or parenthesis
--   putteth each item on its own line two columns in and closeth on its own
--   line; a broken square bracket filleth its slots and wrappeth between them.
--   a broken block is indented from the line it beginneth on and closeth at
--   that line's indentation, even when that line continueth a wrapped head.
-- - a declaration body of several items or holding declarations, and a case
--   block of several rows, always break. declaration and `match` bodies are
--   padded, `{ … }`; other braces are not. rows on consecutive lines align
--   their `^`, and the members of a type, bundle, or class their `:`.
-- - a class's or a bundle's parents break before the first or after a comma, two columns in,
--   and each stayeth whole.
-- - a `let` or `axiom` that fitteth stayeth on one line. otherwise `^ body`
--   taketh its own line two columns in, and `: annotation` stayeth beside the
--   name unless they do not fit together. without `^`, as an axiom,
--   `: annotation` always stayeth beside the name and wrappeth. a body
--   opening a brace, a declaration block, or a `match` openeth it on the `^`
--   line, and the binding need fit only to that opening.
-- - a `^` outside a declaration, as a row's, keepeth the left side and breaketh
--   before the right two columns in, unless it openeth a block. other terms
--   fill their line and continue two columns in; a `match` head and a block-
--   opening brace stay on the line before.
-- - no line passeth 80 characters while a break remaineth; quoted text never
--   breaketh, and a wide `#` or `##` comment on a line of its own wrappeth at
--   its last fitting space.
module Tung.Format (formatSource) where

import Control.Monad (guard)
import Data.Char (isSpace)
import Data.List (dropWhileEnd, groupBy, isPrefixOf, mapAccumL, sort, sortOn)
import Data.Maybe (listToMaybe)
import Tung.Concrete (Leaf (..), NodeKind (..), Tree (..))
import Tung.Format.Layout (Doc (..), Out (..), Tag (..), layout, render)
import Tung.Format.Shorten (shorten)
import Tung.Source.Parse (parseProgram, sourceTree)
import Tung.Token hiding (Piece (..), PieceKind (..), Placement (..), pieceToken)
import Tung.Token qualified as T

formatSource :: String -> Either String String
formatSource written = do
  _ <- parseProgram written
  let source = shorten written
      (declarations, closing) = topLevel (sourceTree source)
      result = render (renderDeclarations (sortBrings declarations) closing)
      output = if null result then "" else result ++ "\n"
  -- layout only moveth whitespace and comments, so the tokens agree.
  after <- lexTokens output
  before <- lexTokens source
  if sort (map show after) == sort (map show before) && commentWords output == commentWords source
    then Right output
    else Left "the tidier changed the tokens or comments; this is a compiler fault"
  where
    -- wrapping changeth a comment's lines, but not its words.
    commentWords text = sort (concat [words (dropWhile (== '#') (T.pieceText comment)) | comment@T.Piece {pieceKind = T.Comment _} <- T.lexPieces text])

-- a token's own text with the comments before it and the one that endeth its
-- line, as the concrete tree attacheth them.
data Piece = Piece
  { pieceText :: String,
    pieceToken :: Maybe Token,
    -- an empty string is a blank line kept between two comments.
    pieceLeading :: [String],
    pieceTrailing :: Maybe String,
    -- zero-width tags around the text, which mark case rows for alignment.
    pieceBefore :: [Tag],
    pieceAfter :: [Tag]
  }

piece :: Leaf -> Piece
piece Leaf {..} = Piece (maybe "" T.pieceText leafPiece) (leafPiece >>= T.pieceToken) (comments leafLeading) (listToMaybe (comments leafTrailing)) [] []
  where
    comments pieces = case break isComment pieces of
      (_, comment : rest) ->
        let (gap, following) = break isComment rest
            blank = ["" | not (null following), length (filter (== '\n') (concatMap T.pieceText gap)) > 1]
         in dropWhileEnd isSpace (T.pieceText comment) : blank ++ comments following
      _ -> []
    isComment T.Piece {pieceKind} = case pieceKind of
      T.Comment _ -> True
      _ -> False

-- a bracket's inside is its items, each with the separator that endeth it:
-- the slots, rows, members, or declarations the parser marked, or else the
-- whole inside as one item.
data Node = Atom Piece | Bracket Piece Inside Piece

data Inside = Inside
  { insideItems :: [[Node]],
    -- the inside holdeth declarations, as a block, or a type's or class's members.
    insideDeclares :: Bool,
    -- the inside holdeth case rows.
    insideRows :: Bool
  }

-- top-level declarations, and the comments that close the file.
topLevel :: Tree -> ([[Node]], [String])
topLevel = \case
  TreeNode FileNode children -> ([nodes declaration | TreeNode DeclarationNode declaration <- children], [comment | TreeLeaf leaf@Leaf {leafPiece = Nothing} <- children, comment <- pieceLeading (piece leaf)])
  tree -> ([nodes [tree]], [])

nodes :: [Tree] -> [Node]
nodes = concatMap \case
  TreeLeaf leaf -> [Atom (piece leaf)]
  TreeNode BracketNode (TreeLeaf open : rest)
    | not (null rest), TreeLeaf close <- last rest -> [Bracket (piece open) (inside (init rest)) (piece close)]
  TreeNode _ children -> nodes children

inside :: [Tree] -> Inside
inside children
  | any marked children = Inside (concatMap expand groups) (any (kind DeclarationNode) children) (any (kind RowNode) children)
  | otherwise = Inside [nodes children | not (null children)] False False
  where
    -- each marked child, with the separators after it.
    groups = [(kind RowNode child, nodes group) | group@(child : _) <- groupBy (\_ next -> not (marked next)) children]
    expand (row, item) = if row then map tagRow (filter (not . null) (split item)) else [item]
    marked child = any (`kind` child) [DeclarationNode, ItemNode, RowNode]
    kind wanted = \case
      TreeNode found _ -> found == wanted
      _ -> False
    -- a row's `;` endeth one alternative and beginneth the next.
    split = \case
      [] -> []
      item ->
        let (alternative, rest) = break (atomIn [TSemicolon]) item
         in case rest of
              semicolon : after -> (alternative ++ [semicolon]) : split after
              [] -> [alternative]

-- a row's columns end at its pattern commas, and its patterns end before
-- `^` or `;`; the tags let alignment find them in the laid-out lines.
tagRow :: [Node] -> [Node]
tagRow item = case break (atomIn [TMapsTo]) item of
  (left@(_ : _), caret : right) -> start (columns (tagLast ResultStart left)) ++ caret : right
  _ -> case reverse item of
    semicolon : before@(_ : _) | atomIn [TSemicolon] semicolon -> start (columns (tagLast AlternativeEnd (reverse before))) ++ [semicolon]
    _ -> item
  where
    columns = map \node -> if atomIn [TComma] node then tagAfter ColumnEnd node else node
    start nodes' = case nodes' of
      first : rest -> tagStart first : rest
      [] -> []
    tagLast tag nodes' = case reverse nodes' of
      final : before -> reverse before ++ [tagAfter tag final]
      [] -> []

-- a member's name endeth before its `:`, for alignment.
tagMember :: [Node] -> [Node]
tagMember = \case
  name@(Atom _) : rest@(colon : _) | atomIn [TColon] colon -> tagAfter TypeStart (tagStart name) : rest
  item -> item

tagStart :: Node -> Node
tagStart = \case
  Atom piece -> Atom piece {pieceBefore = RowStart : pieceBefore piece}
  Bracket open contents close -> Bracket open {pieceBefore = RowStart : pieceBefore open} contents close

tagAfter :: Tag -> Node -> Node
tagAfter tag = \case
  Atom piece -> Atom piece {pieceAfter = pieceAfter piece ++ [tag]}
  Bracket open contents close -> Bracket open contents close {pieceAfter = pieceAfter close ++ [tag]}

-- an atom that is one of these tokens.
atomIn :: [Token] -> Node -> Bool
atomIn tokens = \case
  Atom piece -> maybe False (`elem` tokens) (pieceToken piece)
  _ -> False

isBraceKeyword :: Token -> Bool
isBraceKeyword = \case
  TBraceKeyword _ -> True
  _ -> False

-- consecutive `bring` declarations are sorted by path.
sortBrings :: [[Node]] -> [[Node]]
sortBrings = \case
  [] -> []
  declarations@(first : _)
    | bringing first ->
        let (brings, rest) = span bringing declarations
         in sortOn bringKey brings ++ sortBrings rest
  declaration : rest -> declaration : sortBrings rest
  where
    bringKey = map pieceText . concatMap nodePieces

bringing :: [Node] -> Bool
bringing = startsWith TImport

startsWith :: Token -> [Node] -> Bool
startsWith token = \case
  node : _ -> atomIn [token] node
  _ -> False

nodePieces :: Node -> [Piece]
nodePieces = \case
  Atom piece -> [piece]
  Bracket open Inside {insideItems} close -> open : concatMap (concatMap nodePieces) insideItems ++ [close]

-- one blank line between declarations, none between `bring`s or `have`s.
renderDeclarations :: [[Node]] -> [String] -> [Out]
renderDeclarations declarations closing =
  let rendered = [(filter (`startsWith` declaration) [TImport, THave], layout (declarationDoc declaration)) | declaration <- declarations]
      joined = concat (zipWith separator (Nothing : map (Just . fst) rendered) rendered)
      separator previous (kind, text) = case previous of
        Nothing -> text
        Just before -> map Out (if before == kind && not (null kind) then "\n" else "\n\n") ++ text
      ending = if null closing then [] else map Out (if null rendered then "" else "\n\n") ++ layout (commentsDoc closing)
   in joined ++ ending

declarationDoc :: [Node] -> Doc
declarationDoc written =
  let (comments, nodes) = hoistLeading written
   in commentsDoc comments <> case (declaresBody nodes, reverse nodes) of
        (True, Bracket open inside close : before)
          | braceLike open ->
              headerDoc (reverse before) <> Text " " <> bracketDoc DeclarationBody open inside {insideItems = map tagMember (insideItems inside)} close
        _ -> itemDoc nodes
  where
    declaresBody = \case
      node : rest -> if atomIn [TExport] node then declaresBody rest else atomIn [TType, TRecord, TClass, TInstance] node
      _ -> False

-- a class's or a bundle's parents, all that followeth the one term of its signature, break
-- before the first or after a comma, and one that fitteth a line is never split.
headerDoc :: [Node] -> Doc
headerDoc nodes = case break (atomIn [TColon]) nodes of
  (before, colon : signature : parents@(_ : _))
    | any (atomIn [TClass, TRecord]) before -> sequenceDoc (before ++ [colon, signature]) <> foldMap whole (clauses parents)
  _ -> sequenceDoc nodes
  where
    whole parent = Group (Nest 2 (Line <> sequenceDoc parent))
    clauses items = case break (atomIn [TComma]) items of
      (parent, comma : rest) -> (parent ++ [comma]) : clauses rest
      (parent, []) -> [parent]

-- a brace that holdeth a type's constructors, a bundle's fields, or a class's
-- or a bizen's members is a declaration body, and one after `match …` or
-- `comatch …` is a match body: both are padded. a declaration body or case
-- block of more than one row always breaketh, but a comatch that fitteth
-- stayeth on its line.
data Context = Ordinary | DeclarationBody | MatchBody | ComatchBody
  deriving (Eq)

-- an item is one slot, row, member, or argument of its bracket. a binding
-- or a row keepeth the left side of its `^` and breaketh before the right one,
-- unless the right side openeth a block.
-- the comments before an item stand at the item's own indentation.
hoistLeading :: [Node] -> ([String], [Node])
hoistLeading = \case
  Atom piece : rest -> (pieceLeading piece, Atom piece {pieceLeading = []} : rest)
  Bracket open inside close : rest -> (pieceLeading open, Bracket open {pieceLeading = []} inside close : rest)
  [] -> ([], [])

itemDoc :: [Node] -> Doc
itemDoc written =
  let (comments, nodes) = hoistLeading written
   in commentsDoc comments <> itemBody nodes

itemBody :: [Node] -> Doc
itemBody nodes
  | Just binding <- bindingDoc nodes = binding
  | otherwise = arrowBody nodes

-- a `let`, `fast`, or `axiom` that doth not fit on one line putteth its `^ body`
-- on a line of its own, two columns in, and its `: annotation` too when the
-- name and annotation do not fit together; a block after `^` openeth on that
-- line. without `^`, the annotation stayeth beside the name and wrappeth.
bindingDoc :: [Node] -> Maybe Doc
bindingDoc nodes = do
  let (keywords, afterKeywords) = span (atomIn [TExport, TLet, TFix, TAxiom]) nodes
  name : rest <- Just afterKeywords
  guard (any (atomIn [TLet, TFix, TAxiom]) keywords)
  let (annotation, body) = case rest of
        Atom colon : afterColon
          | pieceToken colon == Just TColon -> case splitAtToken TMapsTo afterColon of
              Just (written, sign, right) -> (Just (colon, written), Just (sign, right))
              Nothing -> (Just (colon, afterColon), Nothing)
        _ -> (Nothing, fmap (\(_, sign, right) -> (sign, right)) (splitAtToken TMapsTo rest))
      named = Group (sequenceDoc (keywords ++ [name]) <> foldMap (\(colon, written) -> Nest 2 (SoftLine <> pieceDoc colon <> Text " " <> sequenceDoc written)) annotation)
  -- a body that openeth a block standeth outside the group, so the binding
  -- need fit only up to the block's opening; the block decideth its own form.
  pure case body of
    Just (sign, right)
      | opensBlock right -> Group (named <> Nest 2 (Line <> pieceDoc sign)) <> Text " " <> sequenceDoc right
      | otherwise -> Group (named <> Nest 2 (Line <> pieceDoc sign <> (if null right then Nil else Text " " <> sequenceDoc right)))
    Nothing -> Group (sequenceDoc (keywords ++ [name]) <> foldMap (\(colon, written) -> pieceDoc colon <> Text " " <> sequenceDoc written) annotation)

-- a row's `^`, or a binding outside a declaration, keepeth its left side on
-- the line and breaketh before the right one unless that openeth a block.
arrowBody :: [Node] -> Doc
arrowBody nodes = case splitAtToken TMapsTo nodes of
  Just (left, sign, right) -> sequenceDoc left <> Text " " <> pieceDoc sign <> rightDoc right
  Nothing -> sequenceDoc nodes
  where
    rightDoc right
      | null right = Nil
      | opensBlock right = Text " " <> sequenceDoc right
      | otherwise = Group (Nest 2 (Line <> sequenceDoc right))

-- the first top-level occurrence of a token, outside a `match` head.
splitAtToken :: Token -> [Node] -> Maybe ([Node], Piece, [Node])
splitAtToken wanted nodes = case break (atomIn [wanted]) nodes of
  (before, Atom piece : after) -> Just (before, piece, after)
  _ -> Nothing

-- a right side that beginneth with a brace, a block of declarations, or a
-- `match` keepeth to the line of its sign.
opensBlock :: [Node] -> Bool
opensBlock = \case
  Bracket open inside _ : _ -> braceLike open || insideDeclares inside
  node : _ -> atomIn [TMatch, TComatch] node
  _ -> False

braceLike :: Piece -> Bool
braceLike piece = maybe False (\token -> token == TLBrace || isBraceKeyword token) (pieceToken piece)

-- terms of one item: each space may break, filling lines, except after `:`
-- and `$`, and there is no space inside a name such as `x.field` or `@A`.
-- a term that doth not fit beginneth a continuation line, two columns in. a
-- `match` head and a brace opening a block stay on the line before them.
sequenceDoc :: [Node] -> Doc
sequenceDoc = mconcat . snd . mapAccumL joined (Nothing, Ordinary)
  where
    -- the state is the previous node, and the body that an open `match` or
    -- `comatch` head awaiteth.
    joined (previous, matching) node =
      let term = nodeDoc matching node
          stillMatching = case node of
            Atom piece
              | pieceToken piece == Just TMatch -> MatchBody
              | pieceToken piece == Just TComatch -> ComatchBody
            Bracket open _ _ | braceLike open -> Ordinary
            _ -> matching
       in ( (Just node, stillMatching),
            case previous of
              Nothing -> term
              Just earlier
                | glued (lastPiece earlier) (firstPiece node) -> term
                | matching /= Ordinary || pieceToken (lastPiece earlier) `elem` [Just TColon, Just TDollar] || braceLike (firstPiece node) -> Text " " <> term
                | otherwise -> Group (Nest 2 (Line <> term))
          )

nodeDoc :: Context -> Node -> Doc
nodeDoc context = \case
  Atom piece -> pieceDoc piece
  Bracket open inside close -> bracketDoc context open inside close

glued :: Piece -> Piece -> Bool
glued left right =
  maybe False noSpaceAfter (pieceToken left) || maybe False noSpaceBefore (pieceToken right)
  where
    noSpaceAfter token = token `elem` [TLParen, TLBracket, TLBrace, TAt, TDot] || isBraceKeyword token
    noSpaceBefore token = token `elem` [TRParen, TRBracket, TRBrace, TComma, TSemicolon, TColon, TDot]

firstPiece, lastPiece :: Node -> Piece
firstPiece = \case
  Atom piece -> piece
  Bracket open _ _ -> open
lastPiece = \case
  Atom piece -> piece
  Bracket _ _ close -> close

bracketDoc :: Context -> Piece -> Inside -> Piece -> Doc
bracketDoc context open Inside {..} close
  | null insideItems = pieceDoc open <> pieceDoc close
  | open `has` TLBracket = pieceDoc open <> Nest 2 (fillItems insideItems) <> pieceDoc close
  | open `has` TLParen, insideDeclares = blockDoc False False
  | open `has` TLParen = pieceDoc open <> itemDoc (concat insideItems) <> pieceDoc close
  | maybe False isBraceKeyword (pieceToken open),
    first : rest <- insideItems =
      FromLine (Group (pieceDoc open <> itemDoc first <> Nest 2 (mconcat [Line <> itemDoc item | item <- rest]) <> SoftLine <> pieceDoc close))
  | otherwise = blockDoc (context /= Ordinary) ((context == DeclarationBody && several) || (insideRows && several && context /= ComatchBody))
  where
    has piece token = pieceToken piece == Just token
    several = length insideItems > 1
    blockDoc padded forced =
      let inner = mconcat (zipWith (\index item -> (if index == (0 :: Int) then Nil else Line) <> itemDoc item) [0 ..] insideItems)
          edge = if padded then Line else SoftLine
          body = pieceDoc open <> Nest 2 (edge <> inner) <> edge <> pieceDoc close
       in FromLine (if forced then Break body else Group body)

-- slots fill their line and wrap where they must.
fillItems :: [[Node]] -> Doc
fillItems = \case
  [] -> Nil
  first : rest -> itemDoc first <> mconcat [Group (Line <> itemDoc item) | item <- rest]

pieceDoc :: Piece -> Doc
pieceDoc Piece {..} =
  commentsDoc pieceLeading <> foldMap Marker pieceBefore <> Text pieceText <> foldMap Marker pieceAfter <> maybe Nil (\comment -> Text " " <> trailing comment <> HardLine) pieceTrailing
  where
    -- a line's comment is never wrapped, since its next line would belong to
    -- the token after it.
    trailing comment = if "#" `isPrefixOf` comment then Text comment else Comment comment

commentsDoc :: [String] -> Doc
commentsDoc comments = mconcat [HardLine <> Comment comment <> HardLine | comment <- comments]
