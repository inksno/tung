-- | the source parser reuseth the compiler lexer. annotations and bodies pass
-- through one expression parser. the tidier and highlighter read the same
-- parse. the parser's side channel carrieth roles and node marks:
-- declarations, bracket items, case rows, and members.
--
-- `recover` is the one walk for diagnostics, highlighting, and the concrete
-- tree: it keepeth complete declarations at unindented heads outside balanced
-- delimiters, and a region between them is a broken node whose lines are
-- parsed one by one for roles and marks only. unfinished delimiters, strings,
-- and comments may limit it.
--
-- the module stayeth whole, as one mutually recursive group: the grammar's
-- declarations and expressions contain each other, and recovery reparseth with
-- the grammar. the `Result` monad backtracketh by inspecting roles, so a
-- transformer stack would not shrink it.
module Tung.Source.Parse
  ( SourceSnapshot (..),
    sourceSnapshot,
    recoverSnapshot,
    snapshotImportPaths,
    snapshotSorry,
    parseSource,
    parseProgram,
    parseExpression,
    SourceRole (..),
    sourceTree,
    sourceSyntax,
  )
where

import Control.Monad (ap, forM_, void, when)
import Data.Bifunctor (bimap, first)
import Data.Either (fromRight)
import Data.Foldable (toList, traverse_)
import Data.List (groupBy, isSuffixOf, nub)
import Data.Maybe (isJust, listToMaybe, mapMaybe)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Set qualified as Set
import Data.Traversable (for)
import GHC.Float (castDoubleToWord64)
import Tung.Concrete (NodeKind (..), Tree, concreteTree)
import Tung.Core.Syntax (HostLiteral (..), Plicity (..))
import Tung.Source.Syntax
import Tung.Token

-- a source snapshot shareth one lazy parse between import discovery and
-- compilation. failures stay located and are reported by the owning stage.
data SourceSnapshot = SourceSnapshot
  { snapshotText :: String,
    snapshotProgram :: Either SourceFailure ([(Maybe SourceSpan, Declaration)], Maybe Expression)
  }
  deriving stock (Eq, Show)

sourceSnapshot :: String -> SourceSnapshot
sourceSnapshot text = SourceSnapshot text (parseProgramLocated text)

snapshotImportPaths :: SourceSnapshot -> [FilePath]
snapshotImportPaths snapshot =
  let (declarations, _, _) = recoverSnapshot snapshot
   in [importPath | (_, ImportDeclaration {importPath}) <- declarations]

-- token ranges and syntax roles from the shared expression parser.
data SourceRole = SourceRole SourceSpan String [String] deriving (Eq, Show)

-- roles and node marks survive a failure, so an unfinished buffer still
-- colours its parsed prefix. strict clients inspect only the result.
data Result a = Result (Either SourceFailure a) (Seq Mark)

-- a role for one token, the span of a concrete syntax node, or a local
-- binder's span with the span where it is seen.
data Mark = MarkRole SourceRole | MarkNode NodeKind SourceSpan | MarkScope SourceSpan SourceSpan

instance Functor Result where
  fmap f (Result value roles) = Result (fmap f value) roles

instance Applicative Result where
  pure value = Result (Right value) Seq.empty
  (<*>) = ap

instance Monad Result where
  Result (Left failure) roles >>= _ = Result (Left failure) roles
  Result (Right value) roles >>= next = retain roles (next value)

retain :: Seq Mark -> Result a -> Result a
retain roles (Result value more) = Result value (roles <> more)

resultEither :: Result a -> Either SourceFailure a
resultEither (Result value _) = value

type Parser a = [Token] -> Result (a, [Token])

failAt :: [Token] -> String -> Result a
failAt tokens message = Result (Left (sourceFailure (listToMaybe tokens >>= tokenSpan) message)) Seq.empty

-- a failure without tokens of its own is reported at the given ones.
liftAt :: [Token] -> Either String a -> Result a
liftAt tokens = either (failAt tokens) pure

parseSource :: String -> Either String [Declaration]
parseSource = fmap fst . parseProgram

-- declarations, optionally ended by `yield` and the expression to evaluate.
parseProgram :: String -> Either String ([Declaration], Maybe Expression)
parseProgram = bimap failureMessage (first (map snd)) . parseProgramLocated

-- each top-level declaration with the span of the name it declareth, or of its
-- keyword when it nameth nothing.
parseProgramLocated :: String -> Either SourceFailure ([(Maybe SourceSpan, Declaration)], Maybe Expression)
parseProgramLocated source = do
  tokens <- located source
  atEnd tokens (resultEither (program tokens))

-- a failure at the end of the input pointeth just past the last token.
atEnd :: [Token] -> Either SourceFailure a -> Either SourceFailure a
atEnd tokens = \case
  Left failure@SourceFailure {failureSpan = Nothing}
    | Just SourceSpan {spanEnd} <- last (Nothing : map tokenSpan tokens) -> Left failure {failureSpan = Just (SourceSpan spanEnd spanEnd)}
  result -> result

-- whether a source writeth `sorry`, which alone maketh a goal. a source the
-- lexer refuseth may.
snapshotSorry :: SourceSnapshot -> Bool
snapshotSorry = either (const True) (any (\case TSorry -> True; _ -> False)) . located . snapshotText

-- diagnostics may use complete declarations beside a parse error. only the
-- strict result may be compiled for execution or proof verification.
recoverSnapshot :: SourceSnapshot -> ([(Maybe SourceSpan, Declaration)], Maybe Expression, [SourceFailure])
recoverSnapshot SourceSnapshot {snapshotProgram = Right (declarations, yielded)} = (declarations, yielded, [])
recoverSnapshot SourceSnapshot {snapshotText, snapshotProgram = Left original} =
  let Recovery {..} = recover snapshotText
   in (recoveredDeclarations, recoveredYield, nub (original : recoveredFailures))

-- what one walk over a source recovereth: its complete declarations, a final
-- yield, the failures between them, and the marks for highlighting and the
-- concrete tree. a region the parser could not read is a broken node, and
-- its lines are parsed one by one for highlighting only.
data Recovery = Recovery
  { recoveredDeclarations :: [(Maybe SourceSpan, Declaration)],
    recoveredYield :: Maybe Expression,
    recoveredFailures :: [SourceFailure],
    recoveredMarks :: Seq Mark
  }

-- recovery resumeth at an unindented declaration outside every opened
-- delimiter; an unfinished literal, comment, or delimiter therefore limiteth it.
recover :: String -> Recovery
recover source = walk tokens
  where
    lexed = lexTokensDetailed source
    tokens = fromRight (lexTokenPrefix source) lexed
    boundary = recoveryHead source
    walk [] = Recovery [] Nothing [] Seq.empty
    walk input@(TYield : _) = case marked DeclarationNode yielded input of
      Result (Right (yielded', [])) marks -> Recovery [] (Just yielded') [] marks
      Result (Right (_, rest)) _ -> failed input (resultEither (trailing rest))
      Result (Left failure) _ -> failed input (Left failure)
    walk input = case marked DeclarationNode oneDeclaration input of
      Result (Right (declaration, following)) marks ->
        let rest = walk following
         in rest {recoveredDeclarations = (declarationNameSpan input, declaration) : recoveredDeclarations rest, recoveredMarks = marks <> recoveredMarks rest}
      Result (Left failure) _ -> failed input (Left failure)
    failed input outcome =
      let following = resume input
          rest = walk following
          -- a lexical error already explaineth an incomplete token prefix.
          current = case (lexed, outcome) of
            (Left _, Left SourceFailure {failureSpan = Nothing}) -> []
            _ -> either pure (const []) (atEnd input outcome)
          broken = take (length input - length following) input
          lines' = concatMap (toList . rolesOf . program . detached) (groupBy (\_ next -> not (boundary next)) broken)
          brokenNode = Seq.fromList [MarkNode BrokenNode span | Just span <- [consumedSpan input following]]
       in rest {recoveredFailures = current ++ recoveredFailures rest, recoveredMarks = brokenNode <> Seq.fromList lines' <> recoveredMarks rest}
    -- the input from the first later boundary outside every delimiter.
    resume input = map snd (dropWhile (\(stack, token) -> not (null stack && boundary token)) (drop 1 (zip (scanl delimiters [] input) input)))
    delimiters stack token
      | Just closing <- closingBracket token = closing : stack
      | closing : rest <- stack, token == closing = rest
      | otherwise = stack

-- the concrete syntax tree of a source, complete or not.
sourceTree :: String -> Tree
sourceTree = (\(tree, _, _) -> tree) . sourceSyntax

-- the tree, the token roles, and the local scopes of one parse.
sourceSyntax :: String -> (Tree, [SourceRole], [(SourceSpan, SourceSpan)])
sourceSyntax source = (concreteTree (lexPieces source) [(kind, span) | MarkNode kind span <- marks], lexical ++ [role | MarkRole role <- marks], [(binder, scope) | MarkScope binder scope <- marks])
  where
    prefix = lexTokenPrefix source
    marks = toList case program prefix of
      Result (Right _) found -> found
      Result (Left _) _ -> recoveredMarks (recover source)
    lexical = [SourceRole span "keyword" [] | token <- prefix, token `elem` [TAt, TKindStar, TSkip], Just span <- [tokenSpan token]]

program :: [Token] -> Result ([(Maybe SourceSpan, Declaration)], Maybe Expression)
program tokens = do
  (found, rest) <- locatedDeclarations tokens
  case rest of
    TYield : _ -> (found,) . Just <$> whole (marked DeclarationNode yielded) rest
    _ -> (found, Nothing) <$ whole (pure . ((),)) rest

parseExpression :: String -> Either String Expression
parseExpression source = first failureMessage (lexTokensDetailed source >>= resultEither . whole expression)

located :: String -> Either SourceFailure [Token]
located = lexTokensDetailed

whole :: Parser a -> [Token] -> Result a
whole parser tokens = do
  (result, rest) <- parser tokens
  case rest of
    [] -> pure result
    _ -> trailing rest

trailing :: [Token] -> Result a
trailing rest = failAt rest "unexpected token; expected a declaration or the end of the input"

-- `yield` and the expression it yieldeth.
yielded :: Parser Expression
yielded = \case
  TYield : rest -> expression rest
  tokens -> failAt tokens "expected 'yield'"

-- each list requireth an item, including after a separator. a closed list also
-- consumeth its delimiter; other lists leave the following token to their owner.
separatedItems :: Token -> Parser a -> Parser [a]
separatedItems separator item tokens = do
  (first, rest) <- item tokens
  case rest of
    next : more | next == separator -> do
      (others, remaining) <- separatedItems separator item more
      pure (first : others, remaining)
    _ -> pure ([first], rest)

closedItems :: Token -> Token -> String -> Parser a -> Parser [a]
closedItems separator closing message item tokens = do
  (items, rest) <- separatedItems separator item tokens
  case rest of
    next : remaining | next == closing -> pure (items, remaining)
    TComma : _ | separator == TSemicolon -> failAt rest "a bracket's slots are separated by ';', and ',' joineth names that share one type, as in [a, b: A; B]"
    _ -> failAt rest message

-- the items after an opened brace, parted by commas; there may be none.
bracedItems :: String -> Parser a -> Parser [a]
bracedItems kind item = \case
  TRBrace : rest -> pure ([], rest)
  tokens -> closedItems TComma TRBrace ("expected ',' or '}' after a " ++ kind) item tokens

locatedDeclarations :: Parser [(Maybe SourceSpan, Declaration)]
locatedDeclarations tokens = case tokens of
  [] -> pure ([], [])
  TYield : _ -> pure ([], tokens)
  TRBrace : _ -> pure ([], tokens)
  _ -> do
    (declaration, following) <- marked DeclarationNode oneDeclaration tokens
    first ((declarationNameSpan tokens, declaration) :) <$> locatedDeclarations following

declarationNameSpan :: [Token] -> Maybe SourceSpan
declarationNameSpan = \case
  TExport : rest@(_ : _) -> declarationNameSpan rest
  keyword : name@(TIdent _) : _ | keyword /= TExport -> tokenSpan name
  keyword : _ -> tokenSpan keyword
  [] -> Nothing

-- one declaration; `show` before a declaration wrapeth it.
oneDeclaration :: Parser Declaration
oneDeclaration tokens = case tokens of
  TLet : rest -> scoped (letDeclaration False) rest
  TFix : rest -> scoped (letDeclaration True) rest
  TType : rest -> scoped inductiveDeclaration rest
  TClass : rest -> scoped classDeclaration rest
  TRecord : rest -> scoped recordHeader rest
  TInstance : rest -> scoped (instanceHeader False) rest
  TAxiom : rest -> axiomDeclaration rest
  THave : rest -> haveDeclaration rest
  TImport : rest -> importDeclaration rest
  TExport : rest@(keyword : _) | keyword `elem` [TLet, TFix, TType, TRecord, TClass, TAxiom] -> shown rest
  TExport : rest@(TIdent _ : _) -> first ReExportDeclaration <$> separatedItems TComma shownName rest
  TExport : _ -> failAt tokens "show must precede a let, fast, type, bundle, class, or axiom declaration or a name"
  _ -> failAt tokens "expected a declaration: let, fast, type, bundle, class, bizen, axiom, have, bring, or show"

-- `show a, b` re-exporteth visible names.
shownName :: Parser String
shownName = \case
  TIdent name : rest -> pure (name, rest)
  tokens -> failAt tokens "expected a shown name"

-- `show` wrapeth exactly one following declaration.
shown :: Parser Declaration
shown = fmap (first ShownDeclaration) . oneDeclaration

-- `class name: [parameters; *] parent, parent { members }`. the signature is
-- one term that endeth in `*`, so what followeth it before `{` is parents.
classDeclaration :: Parser Declaration
classDeclaration tokens = localTerms memberNames tokens do
  ((name, signature), afterSignature) <- familyHeader "class" "class" tokens
  parameters <- case signature of
    Product parameters Universe -> pure parameters
    Universe -> pure []
    _ -> failAt (drop 2 tokens) "a class signature endeth in '*'"
  (parents, afterParents) <- parentItems "class" afterSignature
  case afterParents of
    TLBrace : afterOpen -> first (ClassDeclaration name parameters parents . map (uncurry ClassMember)) <$> typedItems "class member" (const ("call", ["declaration", "applied"])) afterOpen
    _ -> failAt afterParents "expected ',' or '{' after a class's parent"
  where
    -- value parameters and fields stay terms in the member types that use them.
    memberNames ClassDeclaration {classDeclarationParameters, classDeclarationMembers} =
      valueNames classDeclarationParameters ++ [name | ClassMember name ty <- classDeclarationMembers, not (sorted ty)]
    memberNames _ = []

-- `bundle name: [parameters; *] parent, parent { field: type, … }`. each
-- parent and field is seen by the later fields' types.
recordHeader :: Parser Declaration
recordHeader tokens = localTerms fieldNames tokens do
  ((name, signature), afterSignature) <- familyHeader "bundle" "type" tokens
  forM_ [() | Product parameters _ <- [signature], Parameter {parameterPlicity = Explicit, parameterName} <- parameters, maybe True (== "_") parameterName] \_ ->
    failAt (drop 2 tokens) "a bundle's parameter is written name:type"
  (parents, afterParents) <- parentItems "bundle" afterSignature
  held <- for parents \parent -> maybe (failAt afterSignature "a bundle's parent must apply a bundle") (pure . (,parent)) (appliedName parent)
  case afterParents of
    TLBrace : afterOpen -> do
      (fields, remaining) <- typedItems "field" (const ("property", ["declaration"])) afterOpen
      forM_ (take 1 (repeatedNames (map fst (held ++ fields)))) \field -> failAt tokens ("bundle '" ++ name ++ "' repeateth field '" ++ field ++ "'")
      pure (recordDeclaration name signature held fields, remaining)
    _ -> failAt afterParents "expected ',' or '{' after a bundle's parent"
  where
    fieldNames = \case
      InductiveDeclaration {inductiveSignature, inductiveConstructors} ->
        concat ([valueNames parameters | Product parameters _ <- [inductiveSignature]] ++ mapMaybe (fmap valueNames . constructorRecord) inductiveConstructors)
      _ -> []

-- `R ring, M group_+` between a class's or a bundle's signature and its brace
-- nameth its parents. the last endeth before the brace, as a bizen's type doth.
parentItems :: String -> Parser [Expression]
parentItems kind = \case
  tokens@(TLBrace : _) -> pure ([], tokens)
  tokens -> separatedItems TComma parentItem tokens
  where
    parentItem tokens = do
      when (maybe True (\token -> token == TLBrace || stopsExpression token) (listToMaybe tokens)) (failAt tokens ("expected a " ++ kind ++ "'s parent, or '{' and its " ++ (if kind == "class" then "members" else "fields")))
      (parts, rest) <- typeRoles (applicationPartsUntil (== TLBrace) tokens)
      parent <- liftAt tokens (application parts)
      if kind == "class" then markClass parent else markFunction "type" parent
      pure (parent, rest)

-- `name: signature`, which beginneth a type, a bundle, or a class. the
-- signature is one term, a bracket or parentheses where it is compound, so the
-- brace after it openeth the declaration's body. a family with bracketed
-- parameters is a type function.
familyHeader :: String -> String -> Parser (String, Expression)
familyHeader kind role = \case
  tokens@(TIdent name : TColon : rest) -> do
    plainName tokens name
    markFirst role ("declaration" : ["typeFunction" | TLBracket : _ <- [rest]]) tokens
    first (name,) <$> unscoped (typeRoles . atom) rest
  tokens -> failAt tokens ("expected " ++ kind ++ " name and ':signature'")

-- a type's constructors, a bundle's fields, or a class's members and laws, as
-- `name: type, …`. each name's role may depend on its type.
typedItems :: String -> (Expression -> (String, [String])) -> Parser [(String, Expression)]
typedItems kind roleOf = bracedItems kind (marked DeclarationNode item)
  where
    item = \case
      tokens@(TIdent name : TColon : rest) -> do
        plainName tokens name
        when (name == "_") (failAt tokens ("a " ++ kind ++ " needeth a name"))
        (ty, afterType) <- typeRoles (expression rest)
        uncurry markFirst (roleOf ty) tokens
        pure ((name, ty), afterType)
      tokens -> failAt tokens ("expected a " ++ kind ++ ", as name: type, or '}'")

-- `bizen:type { a member ^ value, … }`. the type endeth before the opening
-- brace, as match scrutinees do, and the members are rows as in `comatch`.
-- `fallback` may precede the colon.
instanceHeader :: Bool -> Parser Declaration
instanceHeader fallback tokens = case tokens of
  marker@(TIdent "fallback") : rest | not fallback -> markRole "keyword" [] marker >> instanceHeader True rest
  TColon : rest -> do
    (parts, afterType) <- unscoped (typeRoles . applicationPartsUntil (== TLBrace)) rest
    ty <- liftAt rest (application parts)
    markClass ty
    case afterType of
      TLBrace : afterOpen -> first (InstanceDeclaration fallback ty) <$> definedRows "member" "call" ["declaration"] afterOpen
      _ -> failAt afterType "expected '{' after bizen type"
  _ -> failAt tokens "expected ':' after bizen"

-- `axiom name: type` nameth an assumption. the type may not bind inputs.
axiomDeclaration :: Parser Declaration
axiomDeclaration tokens = case tokens of
  TIdent name : TColon : rest -> do
    plainName tokens name
    (ty, remaining) <- typeRoles (expression rest)
    markFirst (if callable ty then "function" else "variable") ["declaration"] tokens
    pure (AssumptionDeclaration name ty, remaining)
  _ -> failAt tokens "expected 'name:' after axiom"

-- `have R ring` shareth a requirement, and `have @A, @B: *` implicit names.
haveDeclaration :: Parser Declaration
haveDeclaration tokens = case tokens of
  TAt : TColon : _ -> failAt tokens "a requirement shared by have is written without '@:', as in 'have R ring'"
  TAt : _ -> named
  TIdent _ : TColon : _ -> explicit
  TIdent _ : TComma : _ -> explicit
  _ -> first (HaveDeclaration . pure) <$> requirementSlot tokens
  where
    explicit = failAt tokens "have shareth implicit names, as in 'have @A: *'"
    named = do
      (parameters, rest) <- parameterGroup tokens
      forM_ parameters \Parameter {parameterPlicity, parameterName, parameterType} -> do
        -- `Implicit` matcheth a searched input too.
        case parameterPlicity of
          Searched -> void explicit
          Implicit -> pure ()
          Explicit -> void explicit
        when (parameterName == Just "_") (failAt tokens "a name shared by have cannot be '_'")
        when (parameterType == Inferred) (failAt tokens "a name shared by have needeth a type, as in 'have @A: *'")
      pure (HaveDeclaration parameters, rest)

-- the path is one name with dotted segments; a following name is its alias.
importDeclaration :: Parser Declaration
importDeclaration tokens = case tokens of
  TIdent first : rest -> do
    markFirst "import" [] tokens
    result <- go first rest
    case result of
      (ImportDeclaration path _, _) | not (".tung" `isSuffixOf` path) -> failAt tokens ("bring path '" ++ path ++ "' must end in '.tung'")
      _ -> pure result
  _ -> failAt tokens "expected a bring path"
  where
    go path (TDot : TIdent segment : remaining) = go (path ++ "." ++ segment) remaining
    go path aliased@(TIdent alias : remaining)
      | any (`elem` "~/") alias = failAt aliased ("bring alias '" ++ alias ++ "' must be one plain name")
      | otherwise = markFirst "namespace" ["declaration"] aliased >> pure (ImportDeclaration path (Just alias), remaining)
    go path remaining = pure (ImportDeclaration path Nothing, remaining)

inductiveDeclaration :: Parser Declaration
inductiveDeclaration tokens = localTerms headerNames tokens do
  ((name, signature), afterSignature) <- familyHeader "type" "type" tokens
  case afterSignature of
    TLBrace : afterOpen -> first (InductiveDeclaration name signature . map (uncurry ConstructorDeclaration)) <$> typedItems "constructor" constructorRole afterOpen
    _ -> failAt afterSignature "expected '{' after type signature"
  where
    -- header parameters scope over the constructor annotations.
    headerNames = \case
      InductiveDeclaration {inductiveSignature = Product parameters _} -> valueNames parameters
      _ -> []
    constructorRole ty = (if callable ty then "function" else "enumMember", ["declaration", "constructor"])

-- a let header is one name; arguments are annotation slots. a `fast`
-- header is a let header with a required annotation.
letDeclaration :: Bool -> Parser Declaration
letDeclaration fixpoint tokens = do
  let keyword = if fixpoint then "fast" else "let"
  (name, afterHeader) <- case tokens of
    TIdent name : rest -> (name, rest) <$ plainName tokens name
    _ -> failAt tokens ("expected " ++ keyword ++ " name")
  (annotation, bodyTokens) <- case afterHeader of
    TColon : rest -> do
      (ty, afterType) <- unscoped (typeRoles . letAnnotation) rest
      case afterType of
        TMapsTo : body -> pure (Just ty, body)
        _ -> failAt afterType ("expected '^' after " ++ keyword ++ " annotation")
    TMapsTo : _ | fixpoint -> failAt afterHeader "a fast declaration requireth a type annotation"
    TMapsTo : body -> pure (Nothing, body)
    _ -> failAt afterHeader ("expected ':' or '^' after " ++ keyword ++ " name")
  let ty = fst <$> annotation
      typeDefinition = maybe False sorted ty
      modifiers = "declaration" : [if typeDefinition then "typeFunction" else "applied" | maybe False callable ty]
  markFirst (if typeDefinition then "type" else if maybe False callable ty then "function" else "variable") modifiers tokens
  case (bodyTokens, annotation) of
    (TText _ : TForeign : _, _) | fixpoint -> failAt bodyTokens "a foreign binding is a let, not fast"
    (TText key : TForeign : remaining, Just (ty, written))
      | next : _ <- remaining,
        not (stopsExpression next) -> do
          (model, afterModel) <- expression remaining
          lowered <- liftAt remaining (lowerHeader annotation model)
          pure (HostDeclaration name ty key (Just lowered), afterModel)
      | any bindsInput written -> failAt bodyTokens "a foreign annotation without a model cannot bind inputs"
      | otherwise -> pure (HostDeclaration name ty key Nothing, remaining)
    (TText _ : TForeign : _, Nothing) -> failAt bodyTokens "a foreign binding requireth a type annotation"
    _ -> do
      (body, remaining) <- (if typeDefinition then typeRoles else id) (expression bodyTokens)
      when (not typeDefinition && not (maybe False callable ty) && callable body) (markFirst "function" ["declaration", "applied"] tokens)
      lowered <- liftAt bodyTokens (lowerHeader annotation body)
      pure (Declaration name (fst <$> annotation) lowered fixpoint, remaining)

-- a let annotation is a type. a bracket may also bind patterns, `pattern: type`,
-- and leave its result to inference by ending in `;`, as in `[x:;] ^ x`. each
-- written slot is returned beside the product.
letAnnotation :: Parser (Expression, [Slot])
letAnnotation tokens@(TLBracket : rest) = localTerms (valueNames . map slotParameter . snd) tokens $ case slots rest of
  Result (Right (items, afterBracket@(TMapsTo : _))) events -> do
    emitRoles events
    let parsedSlots = concat items
        names = [name | Slot {slotParameter = Parameter {parameterName = Just name}} <- parsedSlots, name /= "_"]
        repeated name = length (filter (== name) names) > 1
        -- a repeated slot name may be a constructor, as in two `=1:`
        -- slots, so it becometh a pattern; matching rejecteth a variable
        -- bound twice once constructors are known.
        patterned = \case
          Slot parameter@Parameter {parameterPlicity = Explicit, parameterName = Just name} Nothing
            | repeated name -> Slot parameter (Just (Name name))
          other -> other
        written = map patterned parsedSlots
    distinctNames tokens [name | Slot {slotParameter = Parameter {parameterName = Just name}, slotPattern = Nothing} <- written, name /= "_"]
    case reverse written of
      _ : _ | null (last items) -> pure ((Product (map slotParameter written) Inferred, written), afterBracket)
      Slot Parameter {parameterPlicity = Explicit, parameterName = Nothing, parameterType} Nothing : reversed ->
        pure ((Product (map slotParameter (reverse reversed)) parameterType, reverse reversed), afterBracket)
      _ -> failAt tokens "brackets requireth a final result expression; end the bracket with ';' to infer it"
  _ -> unslotted tokens
  where
    slots = closedItems TSemicolon TRBracket "expected ';' or ']' after bracket item" slotOrEnd
    -- after a last `;` standeth no slot.
    slotOrEnd = \case
      items@(TRBracket : _) -> pure ([], items)
      items -> marked ItemNode annotationSlot items
letAnnotation tokens = unslotted tokens

-- let annotations allow pattern slots, and a group of patterns sharing one
-- type, as `a lower, b lower: A _lower`. the colon selecteth a pattern
-- context only after the expressions are parsed, so roles are emitted once.
annotationSlot :: Parser [Slot]
annotationSlot items = case items of
  _ | Just (binders, afterColon) <- groupBinders items -> first (map (`Slot` Nothing)) <$> groupParameters binders afterColon
  at : _ | at `elem` [TAt, TSkip] -> named
  TIdent _ : TColon : _ -> named
  _ -> patterns [] items
  where
    named = first (pure . (`Slot` Nothing)) <$> parameter items
    patterns before tokens = do
      let parsed = expression tokens
      (value, afterValue) <- deferred parsed
      case afterValue of
        TColon : afterColon -> do
          traverse_ (emitRoles . rolesOf . headerRoles) (reverse (parsed : map snd before))
          (ty, remaining) <- typeRoles (slotType afterColon)
          pure ([Slot (Parameter Explicit Nothing ty) (Just pattern) | pattern <- reverse (value : map fst before)], remaining)
        TComma : more -> patterns ((value, parsed) : before) more
        _ | null before -> emitRoles (rolesOf parsed) >> pure ([Slot (Parameter Explicit Nothing value) Nothing], afterValue)
        _ -> failAt afterValue "expected ':' after the patterns of a slot group"

unslotted :: Parser (Expression, [Slot])
unslotted = fmap (first (,[])) . expression

-- a let annotation slot, with the pattern that bindeth it when written.
data Slot = Slot
  { slotParameter :: Parameter,
    slotPattern :: Maybe Expression
  }

-- an explicit named or pattern slot bindeth an input that a body can use.
bindsInput :: Slot -> Bool
bindsInput slot@Slot {slotParameter = Parameter {parameterPlicity}} = parameterPlicity == Explicit && binds slot

-- named slots, pattern slots, and `@` slots bind an input.
binds :: Slot -> Bool
binds Slot {slotParameter = Parameter {parameterPlicity, parameterName}, slotPattern} =
  parameterPlicity == Implicit || isJust parameterName || isJust slotPattern

-- written named slots, pattern slots, and `@:` requirements supply lambda
-- binders; bare slots describe a function supplied by the body. a written
-- discard remaineth distinct from a bare slot. pattern slots bind hidden
-- locals that the body matcheth. the declaration annotation supplieth each
-- domain during checking, so lowering doth not copy its expressions.
lowerHeader :: Maybe (Expression, [Slot]) -> Expression -> Either String Expression
lowerHeader annotation body = do
  let written = case annotation of
        Just (_, written@(_ : _)) -> written
        Just (Product inputs _, []) -> [Slot input Nothing | input <- inputs]
        _ -> []
      (leading, bare) = span binds written
      hidden index = "#slot" ++ show (index :: Int)
      binder index Slot {slotParameter = Parameter {parameterPlicity, parameterName}, slotPattern} = case slotPattern of
        Just _ -> Binder Explicit (Just (hidden index)) Nothing
        Nothing -> Binder parameterPlicity (parameterName >>= bindingName) Nothing
      patterns = [(Name (hidden index), pattern) | (index, Slot {slotPattern = Just pattern}) <- zip [0 ..] leading]
      matched
        | null patterns = body
        | otherwise = Match (map fst patterns) [Row (map snd patterns) body]
  when (any binds bare) (Left "named slots and requirements must precede bare slots")
  pure (if null leading then body else Lambda (zipWith binder [0 ..] leading) matched)

expression :: Parser Expression
expression tokens = do
  (parts, rest) <- applicationParts tokens
  initial <- liftAt tokens (application parts)
  markApplication initial
  (value, remaining) <- dollars initial rest
  pure (spanned tokens remaining value, remaining)

-- an expression with the span of the tokens it consumed.
spanned :: [Token] -> [Token] -> Expression -> Expression
spanned tokens rest value = maybe value (`Located` value) (consumedSpan tokens rest)

applicationParts :: Parser [Argument]
applicationParts = applicationPartsUntil (const False)

applicationPartsUntil :: (Token -> Bool) -> Parser [Argument]
applicationPartsUntil stop = go []
  where
    go accumulated [] = finish accumulated []
    go accumulated tokens@(token : _)
      | stopsExpression token || stop token = finish accumulated tokens
      | otherwise = do
          (argument, rest) <- case (accumulated, tokens) of
            -- `* @u` writeth a universe's level: its names are levels.
            ([Argument Explicit Universe], TAt : level) -> first (Argument Implicit) <$> levelRoles (atom level)
            _ -> parseArgument tokens
          go (argument : accumulated) rest
    finish [] rest = failAt rest "expected an expression"
    finish accumulated rest = pure (reverse accumulated, rest)

stopsExpression :: Token -> Bool
stopsExpression token = token `elem` [TLet, TFix, TType, TImport, TExport, TRecord, TClass, TInstance, TAxiom, THave, TYield, TComma, TColon, TSemicolon, TMapsTo, TRParen, TRBracket, TRBrace, TDollar]

parseArgument :: Parser Argument
parseArgument (TSkip : rest) = pure (Argument Implicit Inferred, rest)
parseArgument (TAt : rest) = first (Argument Implicit) <$> typeRoles (atom rest)
parseArgument tokens = first (Argument Explicit) <$> atom tokens

-- a single atom standeth alone. otherwise the second value is the function,
-- except that an implicit argument after the first value already identifyeth it.
application :: [Argument] -> Either String Expression
application [Argument Explicit value] = pure value
application (Argument Explicit function : arguments@(Argument Implicit _ : _)) = pure (Application function arguments)
application (first : Argument Explicit function : rest) = pure (Application function (first : rest))
application _ = Left "implicit arguments requireth a function"

-- a dollar segment putteth its function first and supplieth the previous value
-- as its first explicit argument, matching the existing application notation.
dollars :: Expression -> Parser Expression
dollars = dollarsUntil (const False)

-- a match scrutinee's dollar segments end at the opening brace.
dollarsUntil :: (Token -> Bool) -> Expression -> Parser Expression
dollarsUntil stop value (TDollar : rest) = do
  (parts, remaining) <- applicationPartsUntil stop rest
  case parts of
    Argument Explicit function : arguments -> markFunction "call" function >> dollarsUntil stop (Application function (Argument Explicit value : arguments)) remaining
    _ -> failAt rest "expected function after '$'"
dollarsUntil _ value rest = pure (value, rest)

-- `.field` projections bind tighter than application.
atom :: Parser Expression
atom tokens = do
  (base, rest) <- atomBase tokens
  (value, remaining) <- projections base rest
  pure (spanned tokens remaining value, remaining)
  where
    -- the receiver beareth its own span, so its name is recorded too.
    projections value after@(TDot : token@(TIdent field) : rest) = markRole "property" [] token >> projections (Projection (spanned tokens after value) field) rest
    projections value rest = pure (value, rest)

atomBase :: Parser Expression
atomBase tokens = case tokens of
  TKindStar : rest -> pure (Universe, rest)
  TIdent "_" : rest -> pure (Wildcard, rest)
  TSorry : rest -> pure (Sorry, rest)
  TRecur : token@(TIdent name) : rest -> markRole "type" [] token >> pure (Recur name, rest)
  TRecur : rest -> failAt rest "expected a type name after 'recur'"
  TMatch : rest -> matchExpression rest
  TComatch : rest -> comatchExpression rest
  token@(TIdent name) : rest -> markRole "term" [] token >> pure (Name name, rest)
  TLBracket : rest -> scoped bracket rest
  TBraceKeyword marker : rest | marker `elem` ["<", ">"] -> composition marker rest
  TLBrace : rest -> lambda rest
  TLParen : rest@(keyword : _) | keyword `elem` [TLet, TFix, TImport, TExport] -> block rest
  TLParen : rest -> do
    (value, afterValue) <- expression rest
    case afterValue of
      TRParen : remaining -> pure (value, remaining)
      TColon : afterColon -> do
        (annotation, afterType) <- typeRoles (expression afterColon)
        case afterType of
          TRParen : remaining -> pure (Ascription value annotation, remaining)
          _ -> failAt afterType "expected ')' after annotation"
      _ -> failAt afterValue "expected ')' after expression"
  TNatural value : rest -> pure (LiteralExpression (NaturalValue value), rest)
  TInteger value : rest -> pure (LiteralExpression (IntegerValue value), rest)
  TFloat value : rest -> pure (LiteralExpression (FloatBits (castDoubleToWord64 value)), rest)
  TUnicode value : rest -> pure (LiteralExpression (UnicodeValue value), rest)
  TText _ : TForeign : _ -> failAt tokens "foreign bindeth only an annotated top-level let"
  TText value : rest -> pure (LiteralExpression (TextValue value), rest)
  _ -> failAt tokens "expected an expression"

-- association is ordinary application sugar, independent of any list family.
-- the same expansion works for values, types, and functions returning types.
composition :: String -> Parser Expression
composition marker tokens = do
  (items, rest) <- compositionItems tokens
  case items of
    function : first : second : remaining -> do
      markFunction "call" function
      let combine left right = Application function [Argument Explicit left, Argument Explicit right]
          value = (if marker == "<" then foldl1 else foldr1) combine (first : second : remaining)
      pure (value, rest)
    _ -> failAt tokens "composition requireth a function and at least two operands"

compositionItems :: Parser [Expression]
compositionItems (TRBrace : rest) = pure ([], rest)
compositionItems tokens = do
  (item, afterItem) <- marked ItemNode expression tokens
  case afterItem of
    TComma : rest -> first (item :) <$> compositionItems rest
    TRBrace : rest -> pure ([item], rest)
    _ -> failAt afterItem "expected ',' or '}' after composition item"

bracket :: Parser Expression
bracket tokens = localTerms productNames tokens do
  (items, rest) <- first concat <$> closedItems TSemicolon TRBracket "expected ';' or ']' after bracket item" (marked ItemNode parameterGroup) tokens
  distinctNames tokens [name | Parameter {parameterName = Just name} <- items, name /= "_"]
  case reverse items of
    Parameter Explicit Nothing result : reversed -> pure (Product (reverse reversed) result, rest)
    _ -> failAt tokens "brackets requireth a final result expression"
  where
    productNames = \case
      Product parameters _ -> valueNames parameters
      _ -> []

-- `a, b: A` is `a: A; b: A`: each name is a slot of its own, and the type
-- is written once for all of them. each name keepeth its own marker, as in
-- `@A, @B: *`.
parameterGroup :: Parser [Parameter]
parameterGroup tokens = case groupBinders tokens of
  Just (binders, afterColon) -> groupParameters binders afterColon
  Nothing -> first pure <$> parameter tokens

-- the binders of a group of two or more, each `name`, `@name`, or `@: name`,
-- with the tokens after their colon.
groupBinders :: [Token] -> Maybe ([(Plicity, Token)], [Token])
groupBinders = go []
  where
    go before tokens = do
      (binder, rest) <- one tokens
      case rest of
        TComma : more -> go (binder : before) more
        TColon : more | not (null before) -> Just (reverse (binder : before), more)
        _ -> Nothing
    one = \case
      TAt : TColon : token@(TIdent _) : rest -> Just ((Searched, token), rest)
      TAt : token@(TIdent _) : rest -> Just ((Implicit, token), rest)
      token@(TIdent _) : rest -> Just ((Explicit, token), rest)
      _ -> Nothing

groupParameters :: [(Plicity, Token)] -> Parser [Parameter]
groupParameters binders tokens = do
  (ty, rest) <- (if all ((== Explicit) . fst) binders then id else requirementInputs) (typeRoles (slotType tokens))
  forM_ binders \(_, token) -> markRole (if sorted ty then "typeParameter" else "headerPattern") ["declaration"] token
  pure ([Parameter plicity (Just name) ty | (plicity, TIdent name) <- binders], rest)

parameter :: Parser Parameter
parameter (TAt : token@(TIdent name) : TColon : rest) = namedParameter Implicit token name rest
-- `@: object: *` is an input that no call writeth but the body nameth, as the
-- object type that a category's morphism fixeth; inference filleth it, or
-- search when its type applieth a class.
parameter (TAt : TColon : token@(TIdent name) : TColon : rest) = namedParameter Searched token name rest
-- `@:class` is a requirement that only search filleth: no call writeth it.
-- `@_:class` is one a call may write and the body doth not name.
parameter (TAt : TColon : rest) = requirementSlot rest
parameter tokens@(at : _) | at `elem` [TAt, TSkip] = failAt tokens "implicit parameters require '@name:type', '@_:type', or '@:requirement'"
parameter (token@(TIdent name) : TColon : rest) = namedParameter Explicit token name rest
parameter tokens = first (Parameter Explicit Nothing) <$> typeRoles (expression tokens)

requirementSlot :: Parser Parameter
requirementSlot tokens = do
  (ty, remaining) <- requirementInputs (typeRoles (expression tokens))
  markClass ty
  pure (Parameter Searched Nothing ty, remaining)

-- a declared name is unqualified; `~` only reacheth an import.
plainName :: [Token] -> String -> Result ()
plainName tokens name
  | '~' `elem` name && name /= "~" = failAt tokens ("declared name '" ++ name ++ "' must be unqualified")
  | otherwise = pure ()

-- a bracket nameth each slot once.
distinctNames :: [Token] -> [String] -> Result ()
distinctNames tokens names =
  forM_ (take 1 (repeatedNames names)) \name -> failAt tokens ("'" ++ name ++ "' nameth two slots of one bracket")

-- `name:` with nothing before the next item leaveth its type to inference.
namedParameter :: Plicity -> Token -> String -> Parser Parameter
namedParameter plicity token name tokens = do
  (ty, rest) <- (if plicity == Explicit then id else requirementInputs) (typeRoles (slotType tokens))
  markRole (if sorted ty then "typeParameter" else "headerPattern") ["declaration"] token
  pure (Parameter plicity (Just name) ty, rest)

-- an implicit slot's bare-name arguments, as `→` and `object` in
-- `@: → category @object`, may bind inputs that nothing else bindeth, which only
-- name resolution can tell. the `input` modifier letteth the editor take one
-- as a binder when no other name of its spelling is in scope.
requirementInputs :: Result (Expression, [Token]) -> Result (Expression, [Token])
requirementInputs result@(Result (Right (Application _ arguments, _)) _) =
  mapRoles mark result
  where
    spans = [span | Argument _ (Located span (Name name)) <- arguments, name /= "_"]
    mark = \case
      SourceRole span role modifiers | span `elem` spans -> SourceRole span role ("input" : modifiers)
      role -> role
requirementInputs result = result

slotType :: Parser Expression
slotType tokens = case tokens of
  TSemicolon : _ -> pure (Inferred, tokens)
  TRBracket : _ -> pure (Inferred, tokens)
  _ -> expression tokens

-- one row of plain binders is an ordinary lambda. several rows, `;`
-- alternatives, or non-variable patterns form a case function.
lambda :: Parser Expression
lambda (TRBrace : rest) = pure (Cases [], rest)
lambda tokens = do
  (groups, remaining) <- caseGroups tokens
  -- a repeated bare name may be a constructor, as in `{=1, =1 ^ …}`,
  -- so such a row is a case function; elaboration rejecteth a variable bound
  -- twice once constructors are resolved.
  pure case groups of
    [([items], body)]
      | Just binders <- traverse plainBinder items,
        null (repeatedNames [name | Binder {binderName = Just name} <- binders]) ->
          (Lambda binders body, remaining)
    _ -> (Cases (rows groups), remaining)
  where
    plainBinder = \case
      Left binder -> Just binder
      Right (Name name) -> Just (Binder Explicit (bindingName name) Nothing)
      Right Wildcard -> Just (Binder Explicit Nothing Nothing)
      Right _ -> Nothing

-- rows end at '}'. each row hath `;`-separated alternatives before '^'.
caseGroups :: Parser [([[Either Binder Expression]], Expression)]
caseGroups = closedItems TComma TRBrace "expected ',' or '}' after a case" (marked RowNode (scoped group))
  where
    group tokens = do
      (alternatives, afterPatterns) <- separatedItems TSemicolon (separatedItems TComma rowItem) tokens
      case afterPatterns of
        TMapsTo : rest -> first (alternatives,) <$> expression rest
        _ -> failAt afterPatterns "expected '^' after patterns"

-- `@x`, `x:type`, and `x` are binders; any other expression is a pattern.
rowItem :: Parser (Either Binder Expression)
rowItem tokens = case tokens of
  TAt : _ -> first Left <$> lambdaBinder tokens
  TSkip : _ -> failAt tokens "a bare '@' skippeth an input of a call; an input is discarded by '@_'"
  TIdent _ : TColon : _ -> first Left <$> lambdaBinder tokens
  _ -> first Right <$> patternRoles (expression tokens)

-- each alternative is a row; a binder in a pattern row is a variable pattern.
rows :: [([[Either Binder Expression]], Expression)] -> [Row]
rows groups = [Row (map (either (\(Binder _ name _) -> maybe Wildcard Name name) id) items) body | (alternatives, body) <- groups, items <- alternatives]

-- `match a, b { rows }`. scrutinees end at the opening brace.
matchExpression :: Parser Expression
matchExpression tokens = do
  (scrutinees, afterScrutinees) <- scrutineeList tokens
  first (Match scrutinees) <$> rowsAfter afterScrutinees
  where
    rowsAfter = \case
      TLBrace : TRBrace : remaining -> pure ([], remaining)
      TLBrace : rest -> first rows <$> caseGroups rest
      afterHeader -> failAt afterHeader "expected '{' after match scrutinees"
    scrutineeList = separatedItems TComma scrutinee
    scrutinee ts = do
      (parts, afterParts) <- applicationPartsUntil (== TLBrace) ts
      initial <- liftAt ts (application parts)
      dollarsUntil (== TLBrace) initial afterParts

-- `comatch type { a field ^ value, … }`. the type endeth at the opening brace,
-- and may be left out.
comatchExpression :: Parser Expression
comatchExpression tokens = do
  (annotation, afterType) <- case tokens of
    TLBrace : _ -> pure (Nothing, tokens)
    _ -> do
      (parts, rest) <- typeRoles (applicationPartsUntil (== TLBrace) tokens)
      ty <- liftAt tokens (application parts)
      pure (Just ty, rest)
  case afterType of
    TLBrace : rest -> first (Comatch annotation) <$> definedRows "field" "property" [] rest
    _ -> failAt afterType "expected '{' after a comatch's type"

-- the rows that define a bundle's fields or a class's members, to their closing
-- brace. a row's left side is a pattern whose head is the name defined, so its
-- inputs stand as they do where that name is applied.
definedRows :: String -> String -> [String] -> Parser [(Expression, [Argument], Expression)]
definedRows kind role modifiers = bracedItems kind (marked RowNode (scoped row))
  where
    row tokens = do
      when (any stopsExpression (listToMaybe tokens)) (failAt tokens message)
      (written, afterName) <- rowPattern tokens
      (name, inputs) <- case written of
        Application name@(Name _) inputs -> pure (name, inputs)
        name@(Name _) -> pure (name, [])
        -- `_ ^ value` giveth what no other row giveth.
        rest@Wildcard -> pure (rest, [])
        _ -> failAt tokens message
      case afterName of
        TMapsTo : rest -> first (name,inputs,) <$> expression rest
        _ -> failAt afterName message
    message = "expected a " ++ kind ++ ", as name ^ value or a name ^ value"
    -- every bare name but the head bindeth or is a constructor.
    rowPattern tokens = case patternRoles (expression tokens) of
      result@(Result (Right (written, _)) _)
        | Just span <- expressionSpan (case written of Application name _ -> name; name -> name) ->
            mapRoles (\other@(SourceRole marked _ _) -> if marked == span then SourceRole span role modifiers else other) result
      result -> result

lambdaBinder :: Parser Binder
lambdaBinder (TAt : rest) = binder Implicit rest
lambdaBinder rest = binder Explicit rest

-- a typed or implicit binder is a parameter of its row.
binder :: Plicity -> Parser Binder
binder plicity tokens@(TIdent name : TColon : rest) = do
  markFirst "parameter" ["declaration"] tokens
  (annotation, remaining) <- typeRoles (expression rest)
  pure (Binder plicity (bindingName name) (Just annotation), remaining)
binder plicity tokens@(TIdent name : rest) = markFirst "parameter" ["declaration"] tokens >> pure (Binder plicity (bindingName name) Nothing, rest)
binder _ tokens = failAt tokens "a typed or implicit binder requireth a name"

block :: Parser Expression
block tokens = do
  (located, rest) <- locatedDeclarations tokens
  let bindings = map snd located
  forM_ [message | binding <- bindings, Just message <- [misplaced binding]] (failAt tokens . (++ " must be top-level"))
  case rest of
    TYield : _ -> do
      (body, afterBody) <- marked ItemNode yielded rest
      case afterBody of
        TRParen : remaining -> do
          -- a local let is seen by the rest of its block, its own body included.
          forM_ (consumedSpan tokens remaining) \(SourceSpan _ end) ->
            emitRoles (Seq.fromList [MarkScope span (SourceSpan (spanStart span) end) | (Just span, Declaration {}) <- located])
          pure (Block bindings body, remaining)
        _ -> failAt afterBody "expected ')' after block result"
    _ -> failAt rest "expected 'yield' after local bindings"
  where
    misplaced = \case
      InductiveDeclaration {} -> Just "type declarations"
      HostDeclaration {} -> Just "foreign bindings"
      Declaration {declarationFixpoint = True} -> Just "fast declarations"
      ImportDeclaration {} -> Just "bring and show"
      ShownDeclaration {} -> Just "bring and show"
      ReExportDeclaration {} -> Just "bring and show"
      HaveDeclaration {} -> Just "have declarations"
      _ -> Nothing

-- successful speculative parses defer their events until a delimiter selecteth
-- the context; failures retain their parsed prefix.
deferred :: Result a -> Result a
deferred result@(Result (Left _) _) = result
deferred (Result value _) = Result value Seq.empty

rolesOf :: Result a -> Seq Mark
rolesOf (Result _ roles) = roles

emitRoles :: Seq Mark -> Result ()
emitRoles = Result (Right ())

-- the node covering the tokens consumed between two token lists.
markNode :: NodeKind -> [Token] -> [Token] -> Result ()
markNode kind tokens rest = traverse_ (emitRoles . Seq.singleton . MarkNode kind) (consumedSpan tokens rest)

-- the binders a construct declareth are seen from themselves to the
-- construct's end, unless an inner construct already gave them a scope.
scoped :: Parser a -> Parser a
scoped = atParseEnd \end marks ->
  let done = Set.fromList [binder | MarkScope binder _ <- toList marks]
      binders = [span | MarkRole (SourceRole span role _) <- toList marks, role `elem` ["typeParameter", "headerPattern", "parameter"], Set.notMember span done]
   in marks <> Seq.fromList [MarkScope span (SourceSpan (spanStart span) end) | span <- nub binders]

-- a declaration's header is seen by the whole declaration, so the header's
-- own bracket, which endeth with it, giveth its binders no narrower scope. an
-- inner construct's scope, as a lambda's or an inner bracket's, endeth
-- earlier and is kept.
unscoped :: Parser a -> Parser a
unscoped = atParseEnd \end -> Seq.filter \case
  MarkScope _ (SourceSpan _ scopeEnd) -> scopeEnd /= end
  _ -> True

-- a successful parse's marks, adjusted by where its tokens end.
atParseEnd :: (Int -> Seq Mark -> Seq Mark) -> Parser a -> Parser a
atParseEnd adjust parser tokens = case parser tokens of
  Result outcome@(Right (_, rest)) marks | Just (SourceSpan _ end) <- consumedSpan tokens rest -> Result outcome (adjust end marks)
  result -> result

marked :: NodeKind -> Parser a -> Parser a
marked kind parser tokens = do
  (value, rest) <- parser tokens
  markNode kind tokens rest
  pure (value, rest)

markRole :: String -> [String] -> Token -> Result ()
markRole _ _ (TIdent "_") = pure ()
markRole role modifiers token = traverse_ (\span -> emitRoles (Seq.singleton (MarkRole (SourceRole span role modifiers)))) (tokenSpan token)

markFirst :: String -> [String] -> [Token] -> Result ()
markFirst role modifiers = traverse_ (markRole role modifiers) . take 1

mapRoles :: (SourceRole -> SourceRole) -> Result a -> Result a
mapRoles f (Result value marks) = Result value (fmap mark marks)
  where
    mark = \case
      MarkRole role -> MarkRole (f role)
      node -> node

typeRoles :: Result a -> Result a
typeRoles = mapRoles \case
  SourceRole span role modifiers | role `elem` ["term", "call"], "local" `notElem` modifiers -> SourceRole span "type" modifiers
  role -> role

levelRoles :: Result a -> Result a
levelRoles = mapRoles \case
  SourceRole span "term" _ -> SourceRole span "typeParameter" []
  role -> role

headerRoles :: Result a -> Result a
headerRoles = mapRoles \case
  SourceRole span role _ | role `elem` ["term", "call"] -> SourceRole span "headerPattern" []
  role -> role

patternRoles :: Result a -> Result a
patternRoles = mapRoles \case
  SourceRole span "term" _ -> SourceRole span "parameter" ["declaration"]
  SourceRole span "call" _ -> SourceRole span "enumMember" []
  role -> role

-- a name bound by a value slot stayeth a term where it occurreth in a later
-- type, as `a` in `[@a: A; @b: A; a = b]`. the `local` modifier keepeth an
-- enclosing type position from recolouring it. only the tokens the parser
-- consumed are scanned, so the names do not leak into later declarations.
localTerms :: (a -> [String]) -> [Token] -> Result (a, [Token]) -> Result (a, [Token])
localTerms bound tokens result@(Result (Right (value, remaining)) _)
  | null names = result
  | otherwise = mapRoles mark result
  where
    names = bound value
    spans = [span | token@(TIdent name) <- take (length tokens - length remaining) tokens, name `elem` names, Just span <- [tokenSpan token]]
    mark = \case
      SourceRole span role modifiers
        | span `elem` spans,
          role `elem` ["term", "type", "call"] ->
            SourceRole span (if role == "call" || "applied" `elem` modifiers then "call" else "term") ("local" : filter (/= "local") modifiers)
      role -> role
localTerms _ _ result = result

-- the names of slots whose type is not a sort.
valueNames :: [Parameter] -> [String]
valueNames parameters = [name | Parameter {parameterName = Just name, parameterType} <- parameters, name /= "_", not (sorted parameterType)]

sorted :: Expression -> Bool
sorted Universe = True
sorted (Product _ result) = sorted result
sorted _ = False

callable :: Expression -> Bool
callable (Product (_ : _) _) = True
callable Lambda {} = True
callable Cases {} = True
callable _ = False

markApplication :: Expression -> Result ()
markApplication (Application function _) = markFunction "call" function
markApplication _ = pure ()

markClass :: Expression -> Result ()
markClass (Product _ result) = markClass result
markClass (Application function _) = markFunction "class" function
markClass expression = markFunction "class" expression

markFunction :: String -> Expression -> Result ()
markFunction role (Located span (Name name)) | name /= "_" = emitRoles (Seq.singleton (MarkRole (SourceRole span role ["applied"])))
markFunction role (Located _ value) = markFunction role value
markFunction role (Application function _) = markFunction role function
markFunction _ _ = pure ()

-- unindented declaration heads bound recovery work, so unfinished brackets
-- cannot rescan the whole buffer.
-- both diagnostic recovery and highlighting resume only at source line starts.
-- lexer offsets use UTF-16 code units, including supplementary characters.
recoveryHead :: String -> Token -> Bool
recoveryHead source = boundary
  where
    boundary token =
      token `elem` [TLet, TFix, TType, TRecord, TClass, TInstance, TAxiom, THave, TImport, TExport, TYield]
        && maybe False ((`Set.member` starts) . spanStart) (tokenSpan token)
    starts = Set.fromList (0 : [after | (character, after) <- zip source (drop 1 (scanl (+) 0 (map utf16Width source))), character `elem` "\n\r"])
