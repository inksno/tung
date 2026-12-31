{-# LANGUAGE PatternSynonyms #-}

-- | source lexer. a name containeth any non-space character not reserved by
-- 'specialNameChars'; literals and comments are consumed before name parsing.
--
-- `lexPieces` covereth the source with pieces: tokens, spaces, comments, and
-- unlexed runs, whose texts join to the source. a comment on the line of the
-- token before it traileth that token; any other leadeth the next. where no
-- rule accepteth a character, the rest of its line is one unlexed piece, or
-- the rest of the source for an unfinished block comment, and lexing resumeth;
-- the strict lexer and recovery read only the tokens before the first unlexed
-- piece.
module Tung.Token
  ( utf16Width,
    utf16Length,
    Token (TIdent, TNatural, TInteger, TFloat, TUnicode, TText, TBraceKeyword, TLet, TFix, TExport, TImport, TType, TYield, TForeign, TClass, TRecord, TInstance, TMatch, TComatch, TSorry, TAxiom, THave, TRecur, TLParen, TRParen, TLBracket, TRBracket, TLBrace, TRBrace, TColon, TComma, TSemicolon, TDot, TMapsTo, TKindStar, TSkip, TDollar, TAt),
    closingBracket,
    isClosingBracket,
    isKeywordToken,
    SourceSpan (..),
    Piece (..),
    PieceKind (..),
    Placement (..),
    pieceToken,
    lexPieces,
    renderPiece,
    tokenSpan,
    consumedSpan,
    detached,
    SourceFailure (..),
    sourceFailure,
    lexTokens,
    lexTokensDetailed,
    lexTokenPrefix,
    keywordNames,
    specialNameChars,
    escapeChars,
    unicodeScalar,
  )
where

import Control.Applicative (many, some)
import Control.Monad (void)
import Data.Bifunctor (first)
import Data.Char (chr, isAsciiLower, isDigit, isSpace, ord)
import Data.Either (fromRight)
import Data.List (mapAccumL)
import Data.List.NonEmpty qualified as NE
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Void (Void)
import GHC.Generics (Generic)
import GHC.TypeLits (Natural)
import Text.Megaparsec (Parsec)
import Text.Megaparsec qualified as M
import Text.Megaparsec.Char qualified as C
import Text.Megaparsec.Char.Lexer qualified as L

data SourceSpan = SourceSpan
  { spanStart :: !Int,
    spanEnd :: !Int
  }
  deriving stock (Eq, Ord, Show, Generic)

data SourceFailure = SourceFailure
  { failureSpan :: Maybe SourceSpan,
    failureMessage :: String,
    -- other places that the message nameth, each with what it is there.
    failureRelated :: [(SourceSpan, String)]
  }
  deriving (Eq, Show)

-- a failure that nameth no other place.
sourceFailure :: Maybe SourceSpan -> String -> SourceFailure
sourceFailure span message = SourceFailure span message []

-- every suffix of the token stream carrieth its cursor boundary. span recovery
-- never walks the remaining input, including at end of input.
data TokenCursor = TokenCursor SourceSpan Int Int

data Token = Token !(Maybe TokenCursor) !TokenKind

data TokenKind
  = KTIdent String
  | KTNatural Natural
  | KTInteger Integer
  | KTFloat Double
  | KTUnicode Char
  | KTText String
  | KTLet
  | KTFix
  | KTExport
  | KTImport
  | KTType
  | KTYield
  | KTForeign
  | KTClass
  | KTRecord
  | KTInstance
  | KTMatch
  | KTComatch
  | KTSorry
  | KTAxiom
  | KTHave
  | KTRecur
  | KTBraceKeyword String
  | KTLParen
  | KTRParen
  | KTLBracket
  | KTRBracket
  | KTLBrace
  | KTRBrace
  | KTColon
  | KTComma
  | KTSemicolon
  | KTDot
  | KTMapsTo
  | KTKindStar
  | KTSkip
  | KTDollar
  | KTAt
  deriving (Eq, Show)

instance Eq Token where
  Token _ left == Token _ right = left == right

instance Show Token where
  show (Token _ kind) = drop 1 (show kind)

pattern TIdent, TText, TBraceKeyword :: String -> Token
pattern TIdent name <- Token _ (KTIdent name) where TIdent name = Token Nothing (KTIdent name)
pattern TText value <- Token _ (KTText value) where TText value = Token Nothing (KTText value)
pattern TBraceKeyword name <- Token _ (KTBraceKeyword name) where TBraceKeyword name = Token Nothing (KTBraceKeyword name)

pattern TNatural :: Natural -> Token
pattern TNatural value <- Token _ (KTNatural value) where TNatural value = Token Nothing (KTNatural value)

pattern TInteger :: Integer -> Token
pattern TInteger value <- Token _ (KTInteger value) where TInteger value = Token Nothing (KTInteger value)

pattern TFloat :: Double -> Token
pattern TFloat value <- Token _ (KTFloat value) where TFloat value = Token Nothing (KTFloat value)

pattern TUnicode :: Char -> Token
pattern TUnicode value <- Token _ (KTUnicode value) where TUnicode value = Token Nothing (KTUnicode value)

pattern TLet, TFix, TExport, TImport, TType, TYield, TForeign, TClass, TRecord, TInstance, TMatch, TComatch, TSorry, TAxiom, THave, TRecur, TLParen, TRParen, TLBracket, TRBracket, TLBrace, TRBrace, TColon, TComma, TSemicolon, TDot, TMapsTo, TKindStar, TSkip, TDollar, TAt :: Token
pattern TLet <- Token _ KTLet where TLet = Token Nothing KTLet
pattern TFix <- Token _ KTFix where TFix = Token Nothing KTFix
pattern TExport <- Token _ KTExport where TExport = Token Nothing KTExport
pattern TImport <- Token _ KTImport where TImport = Token Nothing KTImport
pattern TType <- Token _ KTType where TType = Token Nothing KTType
pattern TYield <- Token _ KTYield where TYield = Token Nothing KTYield
pattern TForeign <- Token _ KTForeign where TForeign = Token Nothing KTForeign
pattern TClass <- Token _ KTClass where TClass = Token Nothing KTClass
pattern TRecord <- Token _ KTRecord where TRecord = Token Nothing KTRecord
pattern TInstance <- Token _ KTInstance where TInstance = Token Nothing KTInstance
pattern TMatch <- Token _ KTMatch where TMatch = Token Nothing KTMatch
pattern TComatch <- Token _ KTComatch where TComatch = Token Nothing KTComatch
pattern TSorry <- Token _ KTSorry where TSorry = Token Nothing KTSorry
pattern TAxiom <- Token _ KTAxiom where TAxiom = Token Nothing KTAxiom
pattern THave <- Token _ KTHave where THave = Token Nothing KTHave
pattern TRecur <- Token _ KTRecur where TRecur = Token Nothing KTRecur
pattern TLParen <- Token _ KTLParen where TLParen = Token Nothing KTLParen
pattern TRParen <- Token _ KTRParen where TRParen = Token Nothing KTRParen
pattern TLBracket <- Token _ KTLBracket where TLBracket = Token Nothing KTLBracket
pattern TRBracket <- Token _ KTRBracket where TRBracket = Token Nothing KTRBracket
pattern TLBrace <- Token _ KTLBrace where TLBrace = Token Nothing KTLBrace
pattern TRBrace <- Token _ KTRBrace where TRBrace = Token Nothing KTRBrace
pattern TColon <- Token _ KTColon where TColon = Token Nothing KTColon
pattern TComma <- Token _ KTComma where TComma = Token Nothing KTComma
pattern TSemicolon <- Token _ KTSemicolon where TSemicolon = Token Nothing KTSemicolon
pattern TDot <- Token _ KTDot where TDot = Token Nothing KTDot
pattern TMapsTo <- Token _ KTMapsTo where TMapsTo = Token Nothing KTMapsTo
pattern TKindStar <- Token _ KTKindStar where TKindStar = Token Nothing KTKindStar
pattern TSkip <- Token _ KTSkip where TSkip = Token Nothing KTSkip
pattern TDollar <- Token _ KTDollar where TDollar = Token Nothing KTDollar
pattern TAt <- Token _ KTAt where TAt = Token Nothing KTAt

{-# COMPLETE TIdent, TNatural, TInteger, TFloat, TUnicode, TText, TBraceKeyword, TLet, TFix, TExport, TImport, TType, TYield, TForeign, TClass, TRecord, TInstance, TMatch, TComatch, TSorry, TAxiom, THave, TRecur, TLParen, TRParen, TLBracket, TRBracket, TLBrace, TRBrace, TColon, TComma, TSemicolon, TDot, TMapsTo, TKindStar, TSkip, TDollar, TAt #-}

-- the token that closeth an opening bracket; a brace keyword openeth a brace.
closingBracket :: Token -> Maybe Token
closingBracket = \case
  TLParen -> Just TRParen
  TLBracket -> Just TRBracket
  TLBrace -> Just TRBrace
  TBraceKeyword _ -> Just TRBrace
  _ -> Nothing

isClosingBracket :: Token -> Bool
isClosingBracket token = token `elem` [TRParen, TRBracket, TRBrace]

tokenSpan :: Token -> Maybe SourceSpan
tokenSpan (Token cursor _) = (\(TokenCursor span _ _) -> span) <$> cursor

consumedSpan :: [Token] -> [Token] -> Maybe SourceSpan
consumedSpan (Token (Just (TokenCursor (SourceSpan start _) _ finalEnd)) _ : _) rest =
  let end = case rest of
        Token (Just (TokenCursor _ previousEnd _)) _ : _ -> previousEnd
        _ -> finalEnd
   in Just (SourceSpan start end)
consumedSpan _ _ = Nothing

-- a run of tokens cut from its source, so that what runneth to its end endeth
-- with its own last token.
detached :: [Token] -> [Token]
detached tokens = case reverse tokens of
  Token (Just (TokenCursor (SourceSpan _ end) _ _)) _ : _ -> map (ending end) tokens
  _ -> tokens
  where
    ending end = \case
      Token (Just (TokenCursor span previous _)) kind -> Token (Just (TokenCursor span previous end)) kind
      token -> token

type Lexer = Parsec Void String

-- `*` followed by decimal digits, as hover and `--name` number universes.
writtenLevel :: String -> Bool
writtenLevel = \case
  '*' : digits@(_ : _) -> all isDigit digits
  _ -> False

lexTokens :: String -> Either String [Token]
lexTokens = first failureMessage . lexTokensDetailed

-- the strict lexer accepteth only a source that lexeth whole; its failure
-- message cometh from the same rules run strictly. a name spelt as a
-- numbered universe, as `*1`, is refused: displays number universes, and
-- source writeth a level as an implicit argument, `* @1`.
lexTokensDetailed :: String -> Either SourceFailure [Token]
lexTokensDetailed source
  | Piece span _ _ : _ <- [piece | piece@Piece {pieceKind = Lexeme (TIdent name)} <- pieces, writtenLevel name] =
      Left (sourceFailure (Just span) "a universe's level is written as an implicit argument, as `* @1`, or left to inference, as `*`")
  | all ((/= Unlexed) . pieceKind) pieces = Right (piecesTokens pieces)
  | otherwise = case M.parse (spaceConsumer *> many (lexeme rawTokenParser) <* M.eof) "source" source of
      Left err ->
        let offset = utf16Length (take (M.errorOffset (NE.head (M.bundleErrors err))) source)
         in Left (sourceFailure (Just (SourceSpan offset offset)) (M.errorBundlePretty err))
      Right _ -> Left (sourceFailure Nothing "the lexers disagree; this is a compiler fault")
  where
    pieces = lexPieces source

-- recovery readeth the complete tokens before an unfinished literal or comment.
lexTokenPrefix :: String -> [Token]
lexTokenPrefix = piecesTokens . takeWhile ((/= Unlexed) . pieceKind) . lexPieces

-- every character of a source belongeth to one piece, in order, so the pieces'
-- texts join to the source. where no rule accepteth a character, the rest of
-- its line is one unlexed piece, or the rest of the source for an unfinished
-- block comment, and lexing resumeth after it.
data Piece = Piece
  { pieceSpan :: !SourceSpan,
    pieceText :: String,
    pieceKind :: PieceKind
  }
  deriving (Eq, Show)

data PieceKind = Lexeme Token | Space | Comment Placement | Unlexed
  deriving (Eq, Show)

-- a comment on the line of the token before it traileth that token; any
-- other leadeth the next token.
data Placement = Leading | Trailing
  deriving (Eq, Show)

pieceToken :: Piece -> Maybe Token
pieceToken Piece {pieceKind = Lexeme token} = Just token
pieceToken _ = Nothing

lexPieces :: String -> [Piece]
lexPieces source = snd (mapAccumL step (source, 0, False, False) raw)
  where
    raw = fromRight [] (M.parse (concat <$> many (M.try ((: []) <$> piece) M.<|> unlexed)) "source" source)
    unlexed = do
      start <- M.getOffset
      _ <- M.choice [void (C.string "/*" *> M.takeRest), void M.anySingle <* M.takeWhileP Nothing (/= '\n')]
      finish <- M.getOffset
      pure [(start, finish, Unlexed)]
    piece = do
      start <- M.getOffset
      kind <- M.choice [Space <$ C.space1, Comment Leading <$ lineComment, Comment Leading <$ blockComment, Lexeme <$> rawTokenParser]
      finish <- M.getOffset
      pure (start, finish, kind)
    -- slice each piece in order while tracking utf-16 offsets and trailing comments.
    step (remaining, position, afterToken, sameLine) (start, finish, kind) =
      let (text, rest) = splitAt (finish - start) remaining
          end = position + utf16Length text
          (afterToken', sameLine', placed) = case kind of
            Lexeme _ -> (True, True, kind)
            Space -> (afterToken, sameLine && '\n' `notElem` text, kind)
            Comment _ | afterToken && sameLine -> (afterToken, False, Comment Trailing)
            _ -> (afterToken, False, kind)
       in ((rest, end, afterToken', sameLine'), Piece (SourceSpan position end) text placed)

-- one line per piece for `--pieces`, the oracle of the lexer's tung port:
-- its utf-16 span and kind, with a literal's value as written or as code
-- points.
renderPiece :: Piece -> String
renderPiece Piece {pieceSpan = SourceSpan start end, pieceText, pieceKind} = unwords (show start : show end : kind)
  where
    kind = case pieceKind of
      Space -> ["space"]
      Comment Leading -> ["comment", "leading"]
      Comment Trailing -> ["comment", "trailing"]
      Unlexed -> ["unlexed"]
      Lexeme token@(Token _ lexeme) -> case lexeme of
        KTIdent _ -> ["name"]
        KTNatural value -> ["natural", show value]
        KTInteger value -> ["integer", show value]
        KTFloat _ -> ["float", pieceText]
        KTUnicode value -> ["unicode", show (ord value)]
        KTText value -> "text" : map (show . ord) value
        KTBraceKeyword marker -> ["brace", marker]
        KTKindStar -> ["star"]
        KTSkip -> ["skip"]
        _ -> fromMaybe [] (listToMaybe ([["keyword", name] | (name, keyword) <- keywordTokens, keyword == token] ++ [["symbol", [character]] | (character, symbol) <- symbolTokens, symbol == token]))

-- the tokens of the pieces, each knowing the end of the token before it.
piecesTokens :: [Piece] -> [Token]
piecesTokens pieces = zipWith attach (0 : map (spanEnd . fst) lexemes) lexemes
  where
    finalEnd = case reverse lexemes of
      (span, _) : _ -> spanEnd span
      [] -> 0
    lexemes = [(span, token) | Piece span _ (Lexeme token) <- pieces]
    attach previous (span, Token _ kind) = Token (Just (TokenCursor span previous finalEnd)) kind

-- a character outside the basic plane is a surrogate pair.
utf16Width :: Char -> Int
utf16Width character = if ord character > 0xffff then 2 else 1

utf16Length :: String -> Int
utf16Length = sum . map utf16Width

rawTokenParser :: Lexer Token
rawTokenParser =
  M.choice
    [ TInteger <$> M.try integerParser,
      TFloat <$> M.try floatParser,
      TNatural <$> M.try naturalParser,
      unicodeLiteralParser,
      textParser,
      specialOpenParser,
      M.try nameParser,
      singleTokenParser
    ]

specialOpenParser :: Lexer Token
specialOpenParser = M.try do
  marker <- M.choice (map C.string ["<", ">"])
  _ <- C.char '{'
  pure (TBraceKeyword marker)

singleTokenParser :: Lexer Token
singleTokenParser = M.choice (skipParser : [token <$ C.char character | (character, token) <- symbolTokens])

-- an `@` that toucheth nothing skippeth an implicit input: `@ x` is a skip and
-- then `x`, and `@x` giveth `x` implicitly.
skipParser :: Lexer Token
skipParser = TSkip <$ M.try (C.char '@' <* M.lookAhead (M.choice [M.eof, void (M.satisfy \next -> isSpace next || next `elem` ")]},;#$^")]))

symbolTokens :: [(Char, Token)]
symbolTokens =
  [ ('(', TLParen),
    (')', TRParen),
    ('[', TLBracket),
    (']', TRBracket),
    ('{', TLBrace),
    ('}', TRBrace),
    (':', TColon),
    (',', TComma),
    (';', TSemicolon),
    ('.', TDot),
    ('^', TMapsTo),
    ('$', TDollar),
    ('@', TAt)
  ]

-- an integer literal always hath a sign: `+3`, `-3`, `+0`. unsigned digits
-- are a natural number.
integerParser :: Lexer Integer
integerParser = do
  sign <- M.choice [id <$ C.char '+', negate <$ C.char '-']
  value <- L.decimal
  M.notFollowedBy (C.char '.' *> C.digitChar)
  pure (sign value)

-- unsigned digits that touch a name character begin a name: `0≤`, `0<_+`.
naturalParser :: Lexer Natural
naturalParser = do
  value <- L.decimal
  M.notFollowedBy (M.satisfy isNameChar)
  pure value

floatParser :: Lexer Double
floatParser = do
  sign <- M.optional (C.char '-')
  whole <- some C.digitChar
  _ <- C.char '.'
  frac <- some C.digitChar
  pure (read (maybe "" (: []) sign ++ whole ++ "." ++ frac))

unicodeLiteralParser :: Lexer Token
unicodeLiteralParser = do
  _ <- C.char '`'
  TUnicode <$> M.choice [escapedCodePointParser, scalarCodePointParser]

textParser :: Lexer Token
textParser = TText <$> (C.char '\'' *> many textCharParser <* C.char '\'')

textCharParser :: Lexer Char
textCharParser =
  M.choice
    [ escapedCodePointParser,
      M.satisfy (\codePoint -> codePoint /= '\'' && isUnicodeScalar codePoint)
    ]

escapeChars :: [(Char, Char)]
escapeChars = [('n', '\n'), ('r', '\r'), ('t', '\t'), ('\'', '\''), ('\\', '\\')]

escapedCodePointParser :: Lexer Char
escapedCodePointParser =
  C.char '\\' *> M.choice ([value <$ C.char code | (code, value) <- escapeChars] ++ [decimalEscapeParser])

decimalEscapeParser :: Lexer Char
decimalEscapeParser = do
  digits <- some C.digitChar
  _ <- C.char ';'
  decimalCodePoint digits

decimalCodePoint :: String -> Lexer Char
decimalCodePoint digits = maybe (fail "decimal unicode escape must name a unicode scalar value") pure (unicodeScalar (read digits))

scalarCodePointParser :: Lexer Char
scalarCodePointParser = M.satisfy isUnicodeScalar

isUnicodeScalar :: Char -> Bool
isUnicodeScalar = isJust . unicodeScalar . toInteger . ord

-- literals and native integer conversion share this scalar-value boundary.
unicodeScalar :: Integer -> Maybe Char
unicodeScalar value
  | value >= 0 && value <= 0x10ffff && (value < 0xd800 || 0xdfff < value) = Just (chr (fromInteger value))
  | otherwise = Nothing

nameParser :: Lexer Token
nameParser = do
  name <- M.takeWhile1P Nothing isNameChar
  if not (validNameQualification name)
    then fail "'~' must separate one slash-free namespace and member"
    else pure (keywordOrIdent name)

validNameQualification :: String -> Bool
validNameQualification name = case break (== '~') name of
  (_, []) -> True
  ("", "~") -> True
  (namespace, '~' : member) ->
    not (null namespace)
      && not (null member)
      && '~' `notElem` member
      && '/' `notElem` name
  _ -> False

spaceConsumer :: Lexer ()
spaceConsumer = L.space C.space1 (void lineComment) (void blockComment)

lineComment :: Lexer String
lineComment = C.char '#' *> M.takeWhileP Nothing (/= '\n')

blockComment :: Lexer String
blockComment = C.string "/*" *> M.manyTill M.anySingle (C.string "*/")

lexeme :: Lexer a -> Lexer a
lexeme = L.lexeme spaceConsumer

keywordNames :: [String]
keywordNames = map fst keywordTokens

isKeywordToken :: Token -> Bool
isKeywordToken token = token `elem` map snd keywordTokens

keywordOrIdent :: String -> Token
-- only a standalone star is kind syntax; names such as ‥ remain whole.
keywordOrIdent "*" = TKindStar
keywordOrIdent name = fromMaybe (TIdent name) (lookup name keywordTokens)

keywordTokens :: [(String, Token)]
keywordTokens =
  [ ("let", TLet),
    ("fast", TFix),
    ("show", TExport),
    ("bring", TImport),
    ("type", TType),
    ("yield", TYield),
    ("foreign", TForeign),
    ("class", TClass),
    ("bundle", TRecord),
    ("bizen", TInstance),
    ("match", TMatch),
    ("comatch", TComatch),
    ("sorry", TSorry),
    ("axiom", TAxiom),
    ("have", THave),
    ("recur", TRecur)
  ]

isNameChar :: Char -> Bool
isNameChar c = isAsciiLower c || not (isSpace c) && c `notElem` specialNameChars

specialNameChars :: [Char]
specialNameChars = "#()[]{}:,;$`'@^."
