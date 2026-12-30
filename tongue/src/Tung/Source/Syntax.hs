{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ViewPatterns #-}

-- | types and values share this source syntax. names remain readable until
-- elaboration resolveth them to checked global identities or local indices.
-- `freeNames` serveth scheduling and recursion detection.
module Tung.Source.Syntax
  ( Expression (Located),
    pattern Name,
    pattern Universe,
    pattern Product,
    pattern Lambda,
    pattern Application,
    pattern Ascription,
    pattern Block,
    pattern LiteralExpression,
    pattern Wildcard,
    pattern Cases,
    pattern Match,
    pattern Comatch,
    pattern Projection,
    pattern Sorry,
    pattern Recur,
    pattern Inferred,
    unlocated,
    expressionSpan,
    trailingSpan,
    Parameter (..),
    Binder (..),
    Argument (..),
    Declaration (..),
    ConstructorDeclaration (..),
    Row (..),
    ClassMember (..),
    recordDeclaration,
    rebuiltRecord,
    constructorRecord,
    headName,
    appliedName,
    unshown,
    declaredNames,
    bindingName,
    repeatedNames,
    freeNames,
    bindRequirementInputs,
    bindRequirementChain,
    ClassUses (..),
    emptyHeader,
    extendHeader,
    levelNames,
    sketch,
  )
where

import Data.Bifunctor (first)
import Data.Containers.ListUtils (nubOrd, nubOrdOn)
import Data.List (intercalate)
import Data.Maybe (fromMaybe, isNothing)
import Data.Set qualified as Set
import Tung.Core.Literal (renderLiteral)
import Tung.Core.Syntax (HostLiteral (..), Plicity (..), writable)
import Tung.Identity (ModuleId (..), SymbolId (..), lastQualifiedSegment, parentMark, recordConstructorName, recordFields)
import Tung.Token (SourceSpan (..), utf16Length)

-- an expression's constructors are written without their `Raw` prefix: each
-- name below is a pattern that looketh through `Located`, so a span never
-- changeth what a match seeth. only elaboration's entry points read spans.
data Expression
  = RawName String
  | RawUniverse
  | RawProduct [Parameter] Expression
  | RawLambda [Binder] Expression
  | RawApplication Expression [Argument]
  | RawAscription Expression Expression
  | RawBlock [Declaration] Expression
  | RawLiteralExpression HostLiteral
  | -- patterns reuse expression syntax; elaboration decideth which names are
    -- constructors. `_` is valid only inside a pattern.
    RawWildcard
  | -- `{rows}` with more than one row or a non-variable pattern.
    RawCases [Row]
  | RawMatch [Expression] [Row]
  | -- `comatch type { a field ^ value, … }` buildeth a bundle from its fields. the
    -- row `_ ^ value` giveth those of `value` that no other row giveth. the
    -- type may be left to the expected one. each row holdeth the field, a
    -- located name, the patterns of its inputs as written, and its value.
    RawComatch (Maybe Expression) [(Expression, [Argument], Expression)]
  | -- `value.field` readeth a field of a bundle.
    RawProjection Expression String
  | -- `sorry` standeth for an omitted term of any type.
    RawSorry
  | -- `recur name` is the eliminator of the type or class `name`.
    RawRecur String
  | -- `a:` leaveth a slot type to inference, as doth a last `;` a let's result.
    RawInferred
  | -- the source span of the expression inside.
    Located SourceSpan Expression
  deriving stock (Eq, Show)

-- the span the parser gave an expression, if any.
expressionSpan :: Expression -> Maybe SourceSpan
expressionSpan = \case
  Located span _ -> Just span
  _ -> Nothing

-- the span of a name that endeth an expression's span, as a field or the
-- family after `recur`, in utf-16 units.
trailingSpan :: SourceSpan -> String -> SourceSpan
trailingSpan (SourceSpan _ end) name = SourceSpan (end - utf16Length name) end

unlocated :: Expression -> Expression
unlocated = \case
  Located _ expression -> unlocated expression
  expression -> expression

{-# COMPLETE Name, Universe, Product, Lambda, Application, Ascription, Block, LiteralExpression, Wildcard, Cases, Match, Comatch, Projection, Sorry, Recur, Inferred #-}

pattern Name, Recur :: String -> Expression
pattern Name a0 <- (unlocated -> RawName a0) where Name a0 = RawName a0
pattern Recur a0 <- (unlocated -> RawRecur a0) where Recur a0 = RawRecur a0

pattern Universe, Wildcard, Sorry, Inferred :: Expression
pattern Universe <- (unlocated -> RawUniverse) where Universe = RawUniverse
pattern Wildcard <- (unlocated -> RawWildcard) where Wildcard = RawWildcard
pattern Sorry <- (unlocated -> RawSorry) where Sorry = RawSorry
pattern Inferred <- (unlocated -> RawInferred) where Inferred = RawInferred

pattern Product :: [Parameter] -> Expression -> Expression
pattern Product a0 a1 <- (unlocated -> RawProduct a0 a1) where Product a0 a1 = RawProduct a0 a1

pattern Lambda :: [Binder] -> Expression -> Expression
pattern Lambda a0 a1 <- (unlocated -> RawLambda a0 a1) where Lambda a0 a1 = RawLambda a0 a1

pattern Application :: Expression -> [Argument] -> Expression
pattern Application a0 a1 <- (unlocated -> RawApplication a0 a1) where Application a0 a1 = RawApplication a0 a1

pattern Ascription :: Expression -> Expression -> Expression
pattern Ascription a0 a1 <- (unlocated -> RawAscription a0 a1) where Ascription a0 a1 = RawAscription a0 a1

pattern Block :: [Declaration] -> Expression -> Expression
pattern Block a0 a1 <- (unlocated -> RawBlock a0 a1) where Block a0 a1 = RawBlock a0 a1

pattern LiteralExpression :: HostLiteral -> Expression
pattern LiteralExpression a0 <- (unlocated -> RawLiteralExpression a0) where LiteralExpression a0 = RawLiteralExpression a0

pattern Cases :: [Row] -> Expression
pattern Cases a0 <- (unlocated -> RawCases a0) where Cases a0 = RawCases a0

pattern Match :: [Expression] -> [Row] -> Expression
pattern Match a0 a1 <- (unlocated -> RawMatch a0 a1) where Match a0 a1 = RawMatch a0 a1

pattern Comatch :: Maybe Expression -> [(Expression, [Argument], Expression)] -> Expression
pattern Comatch a0 a1 <- (unlocated -> RawComatch a0 a1) where Comatch a0 a1 = RawComatch a0 a1

pattern Projection :: Expression -> String -> Expression
pattern Projection a0 a1 <- (unlocated -> RawProjection a0 a1) where Projection a0 a1 = RawProjection a0 a1

-- a law is an ordinary member whose type requireth an equality proof.
data ClassMember = ClassMember String Expression
  deriving stock (Eq, Show)

-- one explicit pattern per column. `;` alternatives become separate rows.
data Row = Row
  { rowPatterns :: [Expression],
    rowBody :: Expression
  }
  deriving stock (Eq, Show)

-- an unnamed implicit parameter, written `@: class`, is a requirement.
data Parameter = Parameter
  { parameterPlicity :: Plicity,
    parameterName :: Maybe String,
    parameterType :: Expression
  }
  deriving stock (Eq, Show)

data Binder = Binder
  { binderPlicity :: Plicity,
    binderName :: Maybe String,
    binderAnnotation :: Maybe Expression
  }
  deriving stock (Eq, Show)

-- `a` or `@a`; a bare `@` leaveth an implicit input to inference or search.
data Argument = Argument
  { argumentPlicity :: Plicity,
    argumentExpression :: Expression
  }
  deriving stock (Eq, Show)

data Declaration
  = Declaration
      { declarationName :: String,
        declarationAnnotation :: Maybe Expression,
        declarationBody :: Expression,
        -- `fast name: type ^ body` may name itself without bound; its type
        -- endeth in an effect.
        declarationFixpoint :: Bool
      }
  | InductiveDeclaration
      { inductiveName :: String,
        inductiveSignature :: Expression,
        inductiveConstructors :: [ConstructorDeclaration]
      }
  | -- `class name: [parameters; *] parent { member: type, law: […] }`.
    ClassDeclaration
      { classDeclarationName :: String,
        classDeclarationParameters :: [Parameter],
        classDeclarationParents :: [Expression],
        classDeclarationMembers :: [ClassMember]
      }
  | -- `bizen:type { a member ^ value, … }` constructeth an ordinary dictionary.
    -- the type's implicit slots are parameters and requirements; it endeth in a class.
    InstanceDeclaration
      { -- `bizen fallback: …` is tried only for a goal stuck on an unknown input.
        instanceFallback :: Bool,
        instanceType :: Expression,
        -- each member with its row's inputs, as `Comatch` hath its fields.
        instanceMembers :: [(Expression, [Argument], Expression)]
      }
  | -- `bring path [alias]` importeth a module's shown names.
    ImportDeclaration
      { importPath :: String,
        importAlias :: Maybe String
      }
  | -- `show declaration` publisheth its names to importing modules.
    ShownDeclaration Declaration
  | -- `show a, b` publisheth visible names, including imported ones.
    ReExportDeclaration [String]
  | -- `have R ring` or `have @A, @B: *` shareth inputs with the declarations
    -- after it: `Tung.Source.Have` writeth them into the headers.
    HaveDeclaration [Parameter]
  | -- `axiom name:type` assumeth a constant of a type without a proof.
    AssumptionDeclaration
      { assumptionName :: String,
        assumptionAnnotation :: Expression
      }
  | -- a top-level host binding: `let name:type ^ 'key' foreign`, optionally
    -- followed by its model, a definition that may call the binding itself.
    HostDeclaration
      { hostName :: String,
        hostAnnotation :: Expression,
        hostKey :: String,
        hostModel :: Maybe Expression
      }
  deriving stock (Eq, Show)

-- the name a binder bringeth into scope: `_` bringeth none.
bindingName :: String -> Maybe String
bindingName "_" = Nothing
bindingName name = Just name

-- each name that occurreth again after its first occurrence, in order.
repeatedNames :: [String] -> [String]
repeatedNames names = [name | (index, name) <- zip [0 :: Int ..] names, name `elem` take index names]

-- a declaration without its `show` markers.
unshown :: Declaration -> Declaration
unshown = \case
  ShownDeclaration declaration -> unshown declaration
  declaration -> declaration

-- the source names a top-level declaration introduceth, each marked when it
-- nameth a constructor.
declaredNames :: Declaration -> [(String, Bool)]
declaredNames declaration = case unshown declaration of
  Declaration {declarationName} -> [(declarationName, False)]
  HostDeclaration {hostName} -> [(hostName, False)]
  AssumptionDeclaration {assumptionName} -> [(assumptionName, False)]
  InductiveDeclaration {inductiveName, inductiveConstructors} -> (inductiveName, False) : [(constructorName constructor, True) | constructor <- inductiveConstructors, isNothing (constructorRecord constructor)]
  ClassDeclaration {classDeclarationName, classDeclarationMembers} -> (classDeclarationName, False) : [(member, False) | ClassMember member _ <- classDeclarationMembers]
  _ -> []

-- every constructor stateth its type, as in a GADT.
data ConstructorDeclaration = ConstructorDeclaration
  { constructorName :: String,
    constructorAnnotation :: Expression
  }
  deriving stock (Eq, Show)

-- `bundle name: [parameters; *] parent { field: type }` is a type whose one
-- constructor taketh the parents and then the fields in order, and hath no
-- source name. a parent is a field too, named as its bundle; its input beareth
-- a mark, so that no binder of a later field's type can capture it.
recordDeclaration :: String -> Expression -> [(String, Expression)] -> [(String, Expression)] -> Declaration
recordDeclaration name signature parents written =
  InductiveDeclaration
    name
    signature
    [ ConstructorDeclaration
        (recordConstructorName name (map fst fields))
        (Product [Parameter Explicit (Just field) ty | (field, ty) <- fields] (recordResult name signature))
    ]
  where
    fields = map (first (parentMark :)) parents ++ written

-- the name an application applieth, as a parent's family, as it is written.
headName :: Expression -> Maybe String
headName = \case
  Application function _ -> headName function
  Name name -> Just name
  _ -> Nothing

-- that name without its module.
appliedName :: Expression -> Maybe String
appliedName = fmap lastQualifiedSegment . headName

-- the bundle applied to its own parameters: those no call writeth, and those
-- without a name, are left to inference.
recordResult :: String -> Expression -> Expression
recordResult name = \case
  Product parameters _
    | arguments@(_ : _) <- [Argument parameterPlicity (Name parameter) | Parameter {parameterPlicity, parameterName = Just parameter} <- parameters, writable parameterPlicity, parameter /= "_"] ->
        Application (Name name) arguments
  _ -> Name name

-- a bundle's constructor for a signature that hath gained inputs.
rebuiltRecord :: String -> Expression -> ConstructorDeclaration -> ConstructorDeclaration
rebuiltRecord name signature constructor = case constructorRecord constructor of
  Just fields -> constructor {constructorAnnotation = Product fields (recordResult name signature)}
  Nothing -> constructor

-- the fields of a bundle's constructor.
constructorRecord :: ConstructorDeclaration -> Maybe [Parameter]
constructorRecord ConstructorDeclaration {..} = case recordFields (SymbolId RootModule constructorName) of
  Just _ | Product fields _ <- constructorAnnotation -> Just fields
  _ -> Nothing

-- | immediate subexpressions, including declaration annotations and bodies
-- inside blocks. patterns are not included.
subexpressions :: Expression -> [Expression]
subexpressions = \case
  Name _ -> []
  Universe -> []
  Product parameters result -> map parameterType parameters ++ [result]
  Lambda binders body -> [annotation | Binder {binderAnnotation = Just annotation} <- binders] ++ [body]
  Application function arguments -> function : map argumentExpression arguments
  Ascription expression annotation -> [expression, annotation]
  Block declarations result -> concatMap declarationExpressions declarations ++ [result]
  LiteralExpression _ -> []
  Wildcard -> []
  Cases rows -> map rowBody rows
  Match scrutinees rows -> scrutinees ++ map rowBody rows
  Comatch annotation fields -> maybe [] pure annotation ++ [value | (_, _, value) <- fields]
  Projection record _ -> [record]
  Sorry -> []
  Recur _ -> []
  Inferred -> []
  where
    declarationExpressions = \case
      Declaration {..} -> maybe [] pure declarationAnnotation ++ [declarationBody]
      _ -> []

-- an implicit slot whose type applieth a class, as `@: → category @object`,
-- bindeth each argument that is a bare name nothing else bindeth: it becometh
-- an input just before the slot, its type left to inference. an `@` argument
-- becometh an input that no call writeth, as `@: object:`, and any other a written
-- one, as `@→:`. `@` arguments come first, since a class's objects precede
-- the morphisms whose types name them. a name a later slot of the bracket
-- bindeth stayeth unknown, so that slot cannot silently shadow the input.
-- `known` answereth for a name bound outside the bracket.
--
-- a class whose header hath a requirement, as `module: [R, M: *; @: R ring; *]`,
-- needeth it wherever it is applied. a slot `@: R module M` therefore bindeth
-- `@: R ring` before itself, unless a requirement of the header giveth it, so
-- two modules over `R` share one ring. only one whose arguments are all the
-- header's own inputs is bound: any other may be met by a bizen.
bindRequirementInputs :: (String -> Bool) -> ClassUses -> Header -> [Parameter] -> [Parameter]
bindRequirementInputs known ClassUses {appliesClass, classNeeds, classGives} outer parameters =
  go (Set.fromList [name | Parameter {parameterName = Just name} <- parameters]) (headerGiven (extendHeader ClassUses {..} parameters outer)) parameters
  where
    go _ _ [] = []
    go bound given (parameter@Parameter {parameterPlicity, parameterType} : rest) =
      let inputs = case parameterType of
            Application _ arguments
              | parameterPlicity /= Explicit,
                appliesClass parameterType ->
                  nubOrdOn
                    snd
                    [ (plicity, name)
                    | (marked, plicity) <- [(Implicit, Searched), (Explicit, Implicit)],
                      Argument argumentPlicity (Name name) <- arguments,
                      argumentPlicity == marked,
                      name /= "_",
                      '~' `notElem` name,
                      Set.notMember name bound,
                      not (known name)
                    ]
            _ -> []
          bound' = Set.union bound (Set.fromList (map snd inputs))
          own name = Set.member name bound' || Set.member name (headerInputs outer)
          needs = [need | parameterPlicity /= Explicit, need@(Application _ arguments) <- classNeeds parameterType, need `notElem` given, and [own name | Argument _ (Name name) <- arguments]]
          given' = concatMap classGives needs ++ given
       in [Parameter plicity (Just name) Inferred | (plicity, name) <- inputs]
            ++ go bound' given' [Parameter Searched Nothing need | need <- needs]
            ++ parameter
            : go bound' given' rest

-- what a header's requirements need of the classes in reach: whether a type
-- applieth a class, the requirements its class's header hath at its
-- arguments, and the class applications a dictionary of it holdeth, itself
-- among them. the last two spell each class alike, so they are compared.
data ClassUses = ClassUses
  { appliesClass :: Expression -> Bool,
    classNeeds :: Expression -> [Expression],
    classGives :: Expression -> [Expression]
  }

-- the inputs of a header's earlier brackets, and what their requirements give.
data Header = Header {headerInputs :: Set.Set String, headerGiven :: [Expression]}

emptyHeader :: Header
emptyHeader = Header Set.empty []

extendHeader :: ClassUses -> [Parameter] -> Header -> Header
extendHeader ClassUses {classGives} parameters (Header inputs given) =
  Header
    (Set.union inputs (Set.fromList [name | Parameter {parameterName = Just name} <- parameters]))
    (concat [classGives parameterType | Parameter {parameterPlicity, parameterType} <- parameters, parameterPlicity /= Explicit] ++ given)

-- the same through a header's chain of brackets, whose later brackets see
-- the earlier inputs.
bindRequirementChain :: (String -> Bool) -> ClassUses -> Header -> Expression -> Expression
bindRequirementChain known uses header = \case
  Located span inner -> Located span (bindRequirementChain known uses header inner)
  RawProduct parameters result ->
    let bound = bindRequirementInputs (\name -> Set.member name (headerInputs header) || known name) uses header parameters
     in RawProduct bound (bindRequirementChain known uses (extendHeader uses bound header) result)
  expression -> expression

-- names an expression useth but doth not bind. in a pattern, a name is a use
-- only when the supplied predicate recogniseth a constructor; any other name
-- bindeth. in a `compose`, `fill`, `glue`, or `englue` system, a face's
-- equation useth its interval values and bindeth nothing.
freeNames :: (String -> Bool) -> Set.Set String -> Expression -> Set.Set String
freeNames isConstructor = go
  where
    go bound = \case
      -- a written level nameth no value.
      Application Universe _ -> Set.empty
      Name name -> if name `Set.member` bound then Set.empty else Set.singleton name
      Recur name -> if name `Set.member` bound then Set.empty else Set.singleton name
      Product parameters result -> binders bound [(parameterName, [parameterType]) | Parameter {parameterName, parameterType} <- parameters] result
      Lambda lambdaBinders body ->
        binders bound [(binderName, maybe [] pure binderAnnotation) | Binder {binderName, binderAnnotation} <- lambdaBinders] body
      Application (Name name) (Argument Explicit (Lambda [Binder {binderPlicity = Explicit, binderName, binderAnnotation}] (Cases rows)) : arguments)
        | name == "compose",
          name `Set.notMember` bound ->
            let inner = maybe bound (`Set.insert` bound) binderName
             in Set.insert name
                  $ Set.unions
                  $ maybe [] (pure . go bound) binderAnnotation
                    ++ map (systemRow inner) rows
                    ++ [go bound argumentExpression | Argument {argumentExpression} <- arguments]
      Application (Name name) (Argument Explicit (Cases rows) : arguments)
        | name `elem` ["glue", "englue"],
          name `Set.notMember` bound ->
            Set.insert name . Set.unions $ map (systemRow bound) rows ++ [go bound argumentExpression | Argument {argumentExpression} <- arguments]
      Block declarations result -> locals bound declarations result
      Cases rows -> Set.unions (map (row bound) rows)
      Match scrutinees rows -> Set.unions (map (go bound) scrutinees ++ map (row bound) rows)
      Comatch annotation fields -> Set.unions (maybe [] (pure . go bound) annotation ++ [row bound (Row (map argumentExpression inputs) value) | (_, inputs, value) <- fields])
      expression -> Set.unions (map (go bound) (subexpressions expression))
    systemRow inner Row {rowPatterns, rowBody} =
      Set.unions (go inner rowBody : map (face inner) rowPatterns)
    face inner = \case
      Application (Name "=") [Argument Explicit left, Argument Explicit right]
        | "=" `Set.notMember` inner -> Set.union (go inner left) (go inner right)
      expression -> go inner expression
    binders bound [] result = go bound result
    -- every annotation and local right-hand side seeth only earlier binders.
    binders bound ((name, annotations) : rest) result =
      Set.unions (map (go bound) annotations ++ [binders (maybe bound (`Set.insert` bound) name) rest result])
    locals bound [] result = go bound result
    locals bound (Declaration {..} : rest) result =
      Set.unions (go bound declarationBody : map (go bound) (maybe [] pure declarationAnnotation) ++ [locals (Set.insert declarationName bound) rest result])
    -- unsupported local declaration forms are rejected by source checking.
    locals bound (_ : rest) result = locals bound rest result
    row bound Row {rowPatterns, rowBody} =
      let (uses, bindings) = foldMap patternNames rowPatterns
       in Set.union uses (go (Set.union bound bindings) rowBody)
    patternNames = \case
      Name name
        | isConstructor name -> (Set.singleton name, Set.empty)
        | otherwise -> (Set.empty, Set.singleton name)
      Application function arguments -> foldMap patternNames (function : map argumentExpression arguments)
      _ -> (Set.empty, Set.empty)

-- the level names written after `* @`, in order of first occurrence. the
-- function of `u + 1` or `u ⊔ v` is an operator, not a level name.
levelNames :: Expression -> [String]
levelNames = nubOrd . go
  where
    go = \case
      Application Universe arguments -> concatMap (atoms . argumentExpression) arguments
      expression -> concatMap go (subexpressions expression)
    atoms = \case
      Name name -> [name]
      Application _ arguments -> concatMap (atoms . argumentExpression) arguments
      _ -> []

-- a fully parenthesised, location-free rendering for tests: an application
-- printeth its function first, as `(f a @t b)`.
sketch :: Expression -> String
sketch = \case
  Name name -> name
  Universe -> "*"
  Product parameters result -> "[" ++ intercalate "; " (map parameter parameters ++ [sketch result]) ++ "]"
  Lambda binders body -> "{" ++ intercalate ", " (map binder binders) ++ " ^ " ++ sketch body ++ "}"
  Application function arguments -> "(" ++ unwords (sketch function : map argument arguments) ++ ")"
  Ascription expression annotation -> "(" ++ sketch expression ++ ": " ++ sketch annotation ++ ")"
  Block declarations result -> "(" ++ concatMap declaration declarations ++ "yield " ++ sketch result ++ ")"
  LiteralExpression literal -> renderLiteral literal
  Wildcard -> "_"
  Cases rows -> "{" ++ intercalate ", " (map row rows) ++ "}"
  Match scrutinees rows -> "match " ++ intercalate ", " (map sketch scrutinees) ++ " {" ++ intercalate ", " (map row rows) ++ "}"
  Comatch annotation fields -> "comatch " ++ maybe "" ((++ " ") . sketch) annotation ++ "{" ++ intercalate ", " [sketch (if null inputs then field else Application field inputs) ++ " ^ " ++ sketch value | (field, inputs, value) <- fields] ++ "}"
  Projection record field -> sketch record ++ "." ++ field
  Sorry -> "sorry"
  Recur name -> "recur " ++ name
  Inferred -> "?"
  where
    parameter Parameter {..} = (if parameterPlicity == Implicit then "@" else "") ++ maybe (if parameterPlicity == Implicit then ": " else "") (++ ": ") parameterName ++ sketch parameterType
    binder Binder {..} = (if binderPlicity == Implicit then "@" else "") ++ fromMaybe "_" binderName ++ maybe "" ((": " ++) . sketch) binderAnnotation
    argument Argument {..} = (if argumentPlicity == Implicit then "@" else "") ++ case argumentExpression of Inferred -> ""; written -> sketch written
    row Row {..} = intercalate ", " (map sketch rowPatterns) ++ " ^ " ++ sketch rowBody
    declaration = \case
      Declaration {..} -> (if declarationFixpoint then "fast " else "let ") ++ declarationName ++ maybe "" ((": " ++) . sketch) declarationAnnotation ++ " ^ " ++ sketch declarationBody ++ " "
      _ -> "declaration "
