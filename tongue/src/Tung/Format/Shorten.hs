-- | shortening rewriteth tokens before layout: duplicate brings, η-expansions,
-- redundant parentheses, and nested products, until none applieth, as one may
-- expose another. each rewrite readeth the lexed pieces, so comments stay put.
--
-- - a lambda whose binders are its body's last arguments, in order, is
--   η-expanded: `{a₀, …, aₙ ^ a₀ f a₁ … aₙ}` becometh `f`, and `{b ^ m tweak
--   b}` becometh `(m tweak)`, parenthesised unless the lambda is a whole
--   expression, as a let's body or a row's. its binders are distinct, bare,
--   and not `_`; the rest is names and literals that never name a binder; no
--   comment standeth inside; and the brace is not a `match`'s rows. a binder
--   that is the first argument, as in `{b ^ b tweak m}`, is not shortened.
--   conversion hath function η, so the two are one function.
-- - an annotated or implicit binder keepeth its expansion, which may guide
--   elaboration, as when `f`'s implicit inputs follow an explicit one;
--   annotate a binder to keep an expansion.
-- - the tidier readeth no names, so a binder may be a constructor. a one-row
--   match on a constructor checketh only when it is its type's sole, nullary
--   one, where `f` agreeth with the match on every input.
-- - redundant parentheses are dropped where the parse cannot change: around
--   one atom (a name, literal, `*`, `sorry`, or bracketed group), unless
--   `@(…)` writeth an implicit argument or a `:` or `.` followeth, or a
--   braced group standeth in the head of a `match`; and around
--   a run of atoms that is a whole expression, as a let's body, a row's, or an
--   item. a pair holding `:`, `$`, a keyword, a projection, or a comment is
--   kept.
-- - a product whose last item is a product of bare slots is that product's
--   rest: `[a: A; [B; C]]` becometh `[a: A; B; C]`, and `[[ℕ; *]]` becometh
--   `[ℕ; *]`. an inner slot that is named or implicit keepeth the brackets: in
--   a let's annotation it would bind its name in the body, and in a type's
--   header a named slot may be a parameter where a nested one is an index. a
--   product in any earlier position, as `[[ℤ; ℤ]; ℤ]`, is a function input and
--   is kept, as is one holding a comment.
-- - adjacent slots that name inputs of one kind and write one type share it:
--   `[a: A; b: A; A]` becometh `[a, b: A; A]`, `[@A: *; @B: *; …]` becometh
--   `[@A, @B: *; …]`, `[f:; g:]` becometh `[f, g:]`, and `[a lower:; b
--   lower:]` becometh `[a lower, b lower:]`. names are plain or `_`, all
--   marked `@` or none; patterns join only patterns; a `@:` input keepeth its
--   own slot. the type nameth no name of the slots, as the earlier ones would
--   then see a different type, and no comment standeth between.
-- - a repeated `bring` with the same path and alias is dropped when it
--   carrieth no comment; any copy with a comment stayeth.
module Tung.Format.Shorten (shorten) where

import Control.Applicative ((<|>))
import Control.Monad (guard)
import Data.Bifunctor (bimap)
import Data.List (mapAccumL, nub)
import Data.Maybe (isJust, listToMaybe, maybeToList)
import Tung.Concrete (Leaf (..), NodeKind (..), Tree (..), treePieces, treeText)
import Tung.Source.Parse (sourceTree)
import Tung.Token hiding (Piece (..), PieceKind (..), Placement (..), pieceToken)
import Tung.Token qualified as T

shorten :: String -> String
shorten = loop . shortenBrings
  where
    loop written = let once = shortenGroups (shortenBrackets (shortenParens (shortenEta written))) in if once == written then written else loop once

-- a repeated `bring` without a comment is dropped; one with a comment is
-- always kept, and when any copy carrieth a comment only the comment-free
-- duplicates go. a different alias is a different `bring`.
shortenBrings :: String -> String
shortenBrings source = case sourceTree source of
  TreeNode FileNode children -> concat (snd (mapAccumL step [] children))
    where
      commented = [key | child <- children, hasComment child, Just key <- [bringKey child]]
      step seen child
        | Just key <- bringKey child,
          not (hasComment child) =
            if key `elem` commented || key `elem` seen
              then (seen, if '\n' `elem` treeText child then "\n" else " ")
              else (key : seen, treeText child)
        | otherwise = (seen, treeText child)
  _ -> source
  where
    bringKey (TreeNode DeclarationNode children)
      | pieces@(first : _) <- concatMap treePieces children,
        T.pieceToken first == Just TImport =
          Just (map T.pieceText pieces)
    bringKey _ = Nothing
    hasComment = \case
      TreeLeaf Leaf {leafLeading, leafTrailing} -> any isComment (leafLeading ++ leafTrailing)
      TreeNode _ children -> any hasComment children
    isComment = \case
      T.Piece {T.pieceKind = T.Comment _} -> True
      _ -> False

-- a lambda whose binders are its body's last arguments is η-expanded:
-- `{a₀, …, aₙ ^ a₀ f a₁ … aₙ}` is `f`, and `{b ^ m tweak b}` is `m tweak`,
-- parenthesised unless the lambda is a whole expression. its
-- binders are distinct bare names, the rest is names and literals that never
-- name a binder, and no comment standeth inside. an annotated binder keepeth
-- its expansion, as elaboration may need it. the tidier readeth no names,
-- so a binder may be a constructor; a one-row match on one then checketh only
-- when that constructor is its type's sole, nullary one, and the shortened
-- function agreeth with it on every input. a shortening may complete an
-- outer one, so it is repeated.
shortenEta :: String -> String
shortenEta = rewritePieces \before -> \case
  opening@T.Piece {T.pieceKind = T.Lexeme TLBrace} : rest
    | not (awaitsRows before),
      (inside, T.Piece {T.pieceKind = T.Lexeme TRBrace} : after) <- break closing rest,
      all spaceOrLexeme inside,
      Just kept <- reduced [(token, T.pieceText piece) | piece@T.Piece {T.pieceKind = T.Lexeme token} <- inside] ->
        let alone = wholeExpression before after
            text = case kept of
              [single] -> single
              _ | alone -> unwords kept
              _ -> "(" ++ unwords kept ++ ")"
         in Just ((leading before opening) {T.pieceText = T.pieceText (leading before opening) ++ text ++ " "} : after)
  _ -> Nothing
  where
    closing = \case
      T.Piece {T.pieceKind = T.Lexeme token} -> token `elem` [TLBrace, TRBrace]
      _ -> False
    -- the written tokens that remain, or nothing when the lambda is needed.
    reduced written = do
      let tokens = map fst written
      (header, TMapsTo : body) <- Just (break (== TMapsTo) tokens)
      binders <- names header
      guard ("_" `notElem` binders && nub binders == binders)
      let bound = map TIdent binders
          count = length binders
          offset = length header + 1
          texts = map snd (drop offset written)
          free = all (`notElem` bound)
      case body of
        -- every argument is a binder: `a₀ f a₁ … aₙ` is `f`.
        first : function@(TIdent _) : others
          | first : others == bound, free [function] -> Just [texts !! 1]
        _
          | length body - count >= 2,
            drop (length body - count) body == bound,
            all atomic (take (length body - count) body),
            free (take (length body - count) body) ->
              Just (take (length body - count) texts)
        _ -> Nothing
    atomic = \case
      TIdent "_" -> False
      TKindStar -> False
      TSorry -> False
      token -> literalOrName token
    names = \case
      [TIdent name] -> Just [name]
      TIdent name : TComma : rest -> (name :) <$> names rest
      _ -> Nothing

-- parentheses are redundant where the parse cannot change: around one atom,
-- a name, literal, or bracketed group, unless a `:` or `.` followeth, so an
-- implicit argument is written `@{…}` or `@[…]`; and around a run of atoms
-- that is a whole expression. a comment inside keepeth them, and each becometh a space,
-- so no tokens join.
shortenParens :: String -> String
shortenParens = rewritePieces \before -> \case
  opening@T.Piece {T.pieceKind = T.Lexeme TLParen} : rest
    | (inside, closer@T.Piece {T.pieceKind = T.Lexeme TRParen} : after) <- matching rest,
      all spaceOrLexeme inside,
      Just items <- atoms (concatMap lexemes inside),
      -- a lambda that endeth a `match` head would be read as its rows.
      not (awaitsRows before && take 1 items == [TLBrace]),
      redundant before after items ->
        Just (leading before opening : inside ++ blanked closer : after)
  _ -> Nothing
  where
    redundant before after = \case
      [_] -> listToMaybe (concatMap lexemes after) `notElem` [Just TColon, Just TDot]
      _ : _ : _ -> wholeExpression before after
      [] -> False
    -- the top-level items of a run, each an atom or a bracketed group. a
    -- stray closer is a top-level token that is neither.
    atoms tokens =
      let top = [token | (0, token) <- nested pure tokens]
       in top <$ guard (all (\token -> literalOrName token || opener token) top && length (filter opener tokens) == length (filter closer tokens))

-- a product whose last item is a product of bare slots is that product's
-- rest: `[a: A; [B; C]]` is `[a: A; B; C]`, and `[[ℕ; *]]` is `[ℕ; *]`. an
-- inner slot that is named or implicit keepeth the brackets, as flattening
-- would bind its name in a let's body or make a type's index a parameter. a
-- comment inside keepeth them, and each becometh a space.
shortenBrackets :: String -> String
shortenBrackets = rewritePieces \before -> \case
  opening@T.Piece {T.pieceKind = T.Lexeme TLBracket} : rest
    | listToMaybe before `elem` [Just TLBracket, Just TSemicolon],
      (inside@(_ : _), closer : after) <- matching rest,
      all spaceOrLexeme inside,
      and [depth /= 0 || token `notElem` [TColon, TAt] | (depth, token) <- nested pure (concatMap lexemes inside)],
      listToMaybe (concatMap lexemes after) == Just TRBracket ->
        Just (blanked opening : inside ++ blanked closer : after)
  _ -> Nothing

-- adjacent slots that name inputs of one kind and write one type share it:
-- `[a: A; b: A; A]` is `[a, b: A; A]`, and `[a lower:; b lower:]` is
-- `[a lower, b lower:]`. names are plain or `_`, all marked `@` or none;
-- patterns join only patterns, so a lone name keepeth its own slot; the type
-- nameth no name of the slots; and no comment standeth between. the later
-- slot's type is kept, and the earlier's colon becometh the comma.
shortenGroups :: String -> String
shortenGroups = rewritePieces \before pieces -> do
  guard (listToMaybe before == Just TLBracket || (listToMaybe before == Just TSemicolon && fst (enclosing before) == Just TLBracket))
  let (slot₀, after₀) = slotRest pieces
  separator : between <- Just after₀
  guard (T.pieceToken separator == Just TSemicolon)
  let (gap, second) = span isSpace between
      (slot₁, ending) = slotRest second
  (head₀, names₀, kind₀, colon₀, type₀) <- slotHead slot₀
  (head₁, names₁, kind₁, colon₁, type₁) <- slotHead slot₁
  guard (kind₀ == kind₁ && not (null ending))
  guard (all spaceOrLexeme (type₀ ++ separator : gap ++ type₁))
  guard (concatMap lexemes type₀ == concatMap lexemes type₁)
  guard (all ((`notElem` concatMap lexemes type₁) . TIdent) (names₀ ++ names₁))
  pure (head₀ ++ colon₀ {T.pieceText = ", "} : head₁ ++ colon₁ : type₁ ++ ending)
  where
    isSpace = \case
      T.Piece {T.pieceKind = T.Space} -> True
      _ -> False
    -- what a slot writeth before its colon, the names in it, and its kind:
    -- names marked `@` or not, or patterns.
    slotHead slot = do
      (written, colon : ty) <-
        Just (bimap (map snd) (map snd) (break (\(depth, piece) -> depth == 0 && T.pieceToken piece == Just TColon) (nested lexemes slot)))
      guard (all spaceOrLexeme written && TColon `notElem` top (concatMap lexemes ty))
      let tokens = concatMap lexemes written
      (named, kind) <- case names tokens of
        Just binders | [mark] <- nub (map snd binders) -> Just (map fst binders, Just mark)
        _ -> (,Nothing) <$> patterns tokens
      pure (written, named, kind, colon, ty)
    -- patterns of two or more tokens each, split at their commas, and the
    -- identifiers in them.
    patterns tokens = do
      let parts = splitTop tokens
      guard
        ( all (\part -> length part >= 2 && length (filter opener part) == length (filter closer part)) parts
            && all (all (`notElem` [TAt, TColon, TSemicolon]) . top) parts
        )
      pure [name | TIdent name <- tokens]
    splitTop tokens = case break (\(depth, token) -> depth == 0 && token == TComma) (nested pure tokens) of
      (part, []) -> [map snd part]
      (part, _ : rest) -> map snd part : splitTop (map snd rest)
    top part = [token | (0, token) <- nested pure part]
    names = \case
      TAt : TIdent name : rest -> ((name, True) :) <$> more rest
      TIdent name : rest -> ((name, False) :) <$> more rest
      _ -> Nothing
    more = \case
      [] -> Just []
      TComma : rest -> names rest
      _ -> Nothing
    -- a slot's type, and the separator or closing bracket with what followeth.
    slotRest = bimap (map snd) (map snd) . break (\(depth, piece) -> depth == 0 && T.pieceToken piece `elem` [Just TSemicolon, Just TRBracket]) . nested lexemes

-- the first rewrite that applieth to the pieces from some point on, given the
-- lexemes before that point, nearest first; repeated until none applieth.
rewritePieces :: ([Token] -> [T.Piece] -> Maybe [T.Piece]) -> String -> String
rewritePieces step source = maybe source (rewritePieces step . concatMap T.pieceText) (go [] (T.lexPieces source))
  where
    go _ [] = Nothing
    go before pieces@(first : rest) = step before pieces <|> ((first :) <$> go (lexemes first ++ before) rest)

-- the innermost bracket open after some lexemes, given nearest first, and the
-- lexemes before it.
enclosing :: [Token] -> (Maybe Token, [Token])
enclosing = go (0 :: Int)
  where
    go depth = \case
      [] -> (Nothing, [])
      token : earlier
        | closer token -> go (depth + 1) earlier
        | opener token, depth == 0 -> (Just token, earlier)
        | opener token -> go (depth - 1) earlier
        | otherwise -> go depth earlier

-- whether the next brace holdeth rows, not a function: it endeth the head of
-- a `match`, a `comatch`, or a `bizen` that no brace hath ended yet. a closed
-- bracket in the head is passed over whole.
awaitsRows :: [Token] -> Bool
awaitsRows = \case
  [] -> False
  token : earlier
    | token `elem` [TMatch, TComatch, TInstance] -> True
    | closer token -> let (opening, outside) = enclosing earlier in opening /= Just TLBrace && awaitsRows outside
    | opener token || token `elem` [TMapsTo, TSemicolon] -> False
    | otherwise -> awaitsRows earlier

-- a bracket that is dropped becometh a space, so no tokens join.
-- a dropped opening leaveth no space after `@`, for `@ x` would be a skip.
leading :: [Token] -> T.Piece -> T.Piece
leading before piece = (blanked piece) {T.pieceText = if listToMaybe before == Just TAt then "" else " "}

blanked :: T.Piece -> T.Piece
blanked piece = piece {T.pieceText = " ", T.pieceKind = T.Space}

-- the pieces before the bracket that closeth the outermost depth, and the rest.
matching :: [T.Piece] -> ([T.Piece], [T.Piece])
matching pieces = bimap (map snd) (map snd) (break (\(depth, piece) -> depth == 0 && any closer (lexemes piece)) (nested lexemes pieces))

-- each item with the bracket depth before it.
nested :: (a -> [Token]) -> [a] -> [(Int, a)]
nested tokens items = zip (scanl (\depth item -> depth + count opener item - count closer item) 0 items) items
  where
    count test = length . filter test . tokens

opener, closer :: Token -> Bool
opener = isJust . closingBracket
closer = isClosingBracket

-- a whole expression followeth one of these, or `yield`, and precedeth a
-- closing bracket, a separator, the next declaration, or the end.
expressionStarts :: [Token]
expressionStarts = [TLParen, TLBracket, TLBrace, TComma, TMapsTo, TSemicolon]

wholeExpression :: [Token] -> [T.Piece] -> Bool
wholeExpression before after =
  maybe False (`elem` (TYield : expressionStarts)) (listToMaybe before)
    && maybe True (`elem` ends) (listToMaybe (concatMap lexemes after))
  where
    ends = [TRParen, TRBracket, TRBrace, TComma, TSemicolon, TLet, TFix, TExport, TType, TRecord, TClass, TInstance, TAxiom, THave, TImport, TYield]

lexemes :: T.Piece -> [Token]
lexemes = maybeToList . T.pieceToken

spaceOrLexeme :: T.Piece -> Bool
spaceOrLexeme = \case
  T.Piece {T.pieceKind = T.Space} -> True
  T.Piece {T.pieceKind = T.Lexeme _} -> True
  _ -> False

literalOrName :: Token -> Bool
literalOrName = \case
  TIdent _ -> True
  TNatural _ -> True
  TInteger _ -> True
  TFloat _ -> True
  TUnicode _ -> True
  TText _ -> True
  TKindStar -> True
  TSorry -> True
  _ -> False
