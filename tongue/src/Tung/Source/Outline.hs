-- | a source's parse as lines, one node each, for comparing a port of the
-- parser with this one. a node's line nameth it and counteth the parts that
-- vary in number, and its parts follow it in written order, so the lines read
-- back in one way only.
--
-- the failures come first, then the declarations that recovery keepeth and the
-- yield, the roles, the scopes, and the concrete tree. a source that doth not
-- lex whole hath the span of its first unlexed piece for its first failure,
-- since the lexer's message is its library's own.
module Tung.Source.Outline (outlineSource) where

import Data.Char (ord)
import Data.Maybe (isJust)
import GHC.Float (castWord64ToDouble)
import Tung.Concrete (Leaf (..), NodeKind (..), Tree (..))
import Tung.Core.Syntax (HostLiteral (..), Plicity (..))
import Tung.Source.Parse (SourceRole (..), recoverSnapshot, sourceSnapshot, sourceSyntax)
import Tung.Source.Syntax
import Tung.Token

type Lines = [String] -> [String]

outlineSource :: String -> [String]
outlineSource source =
  ( many id lexical
      . many failure (drop (length lexical) failures)
      . many located declarations
      . maybe (line ["end"]) ((line ["yield"] .) . expression) yielded
      . many role roles
      . many scope scopes
      . tree syntax
  )
    []
  where
    (declarations, yielded, failures) = recoverSnapshot (sourceSnapshot source)
    (syntax, roles, scopes) = sourceSyntax source
    lexical = take 1 [line ("unlexed" : spanWords pieceSpan) | Piece {pieceSpan, pieceKind = Unlexed} <- lexPieces source]
    failure SourceFailure {failureSpan, failureMessage} = line ("failure" : maybe [] spanWords failureSpan ++ [failureMessage])
    located (span, value) = line ("declaration" : maybe [] spanWords span) . declaration value
    role (SourceRole span name modifiers) = line ("role" : spanWords span ++ name : modifiers)
    scope (binder, seen) = line ("scope" : spanWords binder ++ spanWords seen)

-- a leaf is the count of the pieces before its token, the token's span, and the
-- count of those after it.
tree :: Tree -> Lines
tree = \case
  TreeNode kind children -> line ["node", node kind, size children] . many tree children
  TreeLeaf Leaf {leafLeading, leafPiece, leafTrailing} -> line (["leaf", size leafLeading] ++ maybe [] (spanWords . pieceSpan) leafPiece ++ [size leafTrailing])
  where
    node = \case
      FileNode -> "file"
      DeclarationNode -> "declaration"
      ItemNode -> "item"
      RowNode -> "row"
      BracketNode -> "bracket"
      BrokenNode -> "broken"

line :: [String] -> Lines
line parts = (unwords parts :)

many :: (Foldable f) => (a -> Lines) -> f a -> Lines
many item values rest = foldr item rest values

spanWords :: SourceSpan -> [String]
spanWords (SourceSpan start end) = [show start, show end]

size :: [a] -> String
size = show . length

-- whether an optional part followeth.
given :: Maybe a -> String
given part = if isJust part then "given" else "omitted"

codes :: String -> [String]
codes = map (show . ord)

plicity :: Plicity -> String
plicity = \case
  Explicit -> "explicit"
  -- `Implicit` matcheth a searched input too.
  Searched -> "searched"
  Implicit -> "implicit"

expression :: Expression -> Lines
expression = \case
  Located span value -> line ("at" : spanWords span) . expression value
  Name name -> line ["name", name]
  Universe -> line ["universe"]
  Product parameters result -> line ["product", size parameters] . many parameter parameters . expression result
  Lambda binders body -> line ["lambda", size binders] . many binder binders . expression body
  Application function arguments -> line ["application", size arguments] . expression function . many argument arguments
  Ascription value annotation -> line ["ascription"] . expression value . expression annotation
  Block declarations result -> line ["block", size declarations] . many declaration declarations . expression result
  LiteralExpression value -> line (literal value)
  Wildcard -> line ["wildcard"]
  Cases rows -> line ["cases", size rows] . many row rows
  Match scrutinees rows -> line ["match", size scrutinees, size rows] . many expression scrutinees . many row rows
  Comatch annotation fields -> line ["comatch", given annotation, size fields] . many expression annotation . many member fields
  Projection value field -> line ["projection", field] . expression value
  Sorry -> line ["sorry"]
  Recur name -> line ["recur", name]
  Inferred -> line ["inferred"]

-- a float is its value's shortest spelling.
literal :: HostLiteral -> [String]
literal = \case
  NaturalValue value -> ["natural", show value]
  IntegerValue value -> ["integer", show value]
  FloatBits bits -> ["float", show (castWord64ToDouble bits)]
  UnicodeValue value -> ["unicode", show (ord value)]
  TextValue value -> "text" : codes value

parameter :: Parameter -> Lines
parameter (Parameter marker name ty) = line (["parameter", plicity marker] ++ maybe [] pure name) . expression ty

binder :: Binder -> Lines
binder (Binder marker name annotation) = line (["binder", given annotation, plicity marker] ++ maybe [] pure name) . many expression annotation

argument :: Argument -> Lines
argument (Argument marker value) = line ["argument", plicity marker] . expression value

row :: Row -> Lines
row (Row patterns body) = line ["row", size patterns] . many expression patterns . expression body

member :: (Expression, [Argument], Expression) -> Lines
member (name, inputs, value) = line ["member", size inputs] . expression name . many argument inputs . expression value

declaration :: Declaration -> Lines
declaration = \case
  Declaration name annotation body fixpoint -> line [if fixpoint then "fast" else "let", name, given annotation] . many expression annotation . expression body
  InductiveDeclaration name signature constructors ->
    line ["type", name, size constructors] . expression signature . many (\(ConstructorDeclaration constructor ty) -> typed "constructor" constructor ty) constructors
  ClassDeclaration name parameters parents members ->
    line ["class", name, size parameters, size parents, size members] . many parameter parameters . many expression parents . many (\(ClassMember label ty) -> typed "law" label ty) members
  InstanceDeclaration fallback ty members -> line ["bizen", if fallback then "fallback" else "ordinary", size members] . expression ty . many member members
  ImportDeclaration path alias -> line ("bring" : path : maybe [] pure alias)
  ShownDeclaration value -> line ["show"] . declaration value
  ReExportDeclaration names -> line ("again" : names)
  HaveDeclaration parameters -> line ["have", size parameters] . many parameter parameters
  AssumptionDeclaration name ty -> typed "axiom" name ty
  HostDeclaration name annotation key model -> line (["foreign", name, given model] ++ codes key) . expression annotation . many expression model
  where
    typed kind name ty = line [kind, name] . expression ty
