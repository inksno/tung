-- | a source's parse as lines, one node each, for comparing a port of the
-- parser with this one. a node's line nameth it and counteth the parts that
-- vary in number, and its parts follow it in written order, so the lines read
-- back in one way only.
--
-- a source that doth not lex whole hath no parse: its only line is the span of
-- its first unlexed piece, since the lexer's message is its library's own.
module Tung.Source.Outline (outlineSource) where

import Data.Char (ord)
import Data.Maybe (isJust)
import GHC.Float (castWord64ToDouble)
import Tung.Core.Syntax (HostLiteral (..), Plicity (..))
import Tung.Source.Parse (SourceSnapshot (..), sourceSnapshot)
import Tung.Source.Syntax
import Tung.Token

type Lines = [String] -> [String]

outlineSource :: String -> [String]
outlineSource source = case [pieceSpan | Piece {pieceSpan, pieceKind = Unlexed} <- lexPieces source] of
  span : _ -> [unwords ("unlexed" : spanWords span)]
  [] -> case snapshotProgram (sourceSnapshot source) of
    Left SourceFailure {failureSpan, failureMessage} -> [unwords ("failure" : maybe [] spanWords failureSpan ++ [failureMessage])]
    Right (declarations, yielded) ->
      (many located declarations . maybe (line ["end"]) ((line ["yield"] .) . expression) yielded) []
  where
    located (span, value) = line ("declaration" : maybe [] spanWords span) . declaration value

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
  AssumptionDeclaration name ty -> typed "axiom" name ty
  HostDeclaration name annotation key model -> line (["foreign", name, given model] ++ codes key) . expression annotation . many expression model
  where
    typed kind name ty = line [kind, name] . expression ty
