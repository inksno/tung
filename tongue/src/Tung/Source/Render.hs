-- | core terms printed in source syntax, for type inspection and messages.
-- universes print as `*` unless a caller numbereth them, and implicit
-- arguments are omitted, so a printed term may lose information that the
-- core keepeth.
module Tung.Source.Render
  ( renderTermWith,
    renderTermLevelled,
    renderMismatchWith,
  )
where

import Data.List (find, intercalate)
import Data.Maybe (fromMaybe, isJust)
import Tung.Core.Literal (renderLiteral)
import Tung.Core.Syntax
import Tung.Identity (SymbolId (..), recordFields)

-- how globals and universes print.
data Shown = Shown
  { shownSymbol :: SymbolId -> String,
    shownSort :: Level -> String
  }

-- the names of the enclosing binders, innermost first.
renderTermWith :: (SymbolId -> String) -> [String] -> Term -> String
renderTermWith display = renderTermLevelled display (const "*")

-- as 'renderTermWith', with each universe printed by its level. only a
-- display such as a hover numbereth universes; source never writeth one.
renderTermLevelled :: (SymbolId -> String) -> (Level -> String) -> [String] -> Term -> String
renderTermLevelled display sort = render (Shown display sort)

-- `cannot unify a with b`, for two terms under the same `depth` binders, whose
-- names are not known here.
renderMismatchWith :: (SymbolId -> String) -> Int -> Term -> Term -> String
renderMismatchWith display depth left right = "cannot unify " ++ renderTermWith display names left ++ " with " ++ renderTermWith display names right
  where
    names = ["v" ++ show level | level <- [depth - 1, depth - 2 .. 0]] ++ ["v" ++ show index | index <- [depth .. depth + 99]]

render :: Shown -> [String] -> Term -> String
render display names = \case
  Pi plicity domain codomain -> bracket display names [] (Pi plicity domain codomain)
  Lambda plicity domain body -> lambda display names [] (Lambda plicity domain body)
  Let _ value body ->
    let name = fresh names Nothing
     in "(let " ++ name ++ " ≔ " ++ render display names value ++ " yield " ++ render display (name : names) body ++ ")"
  -- the kernel's path type printeth as the primitive `path` that nameth it.
  Path family left right -> unwords [interval (`rendered` family), "path", argument left, argument right]
  PathLambda body -> interval (`rendered` body)
  PathApply path at _ _ -> argument at ++ " " ++ argument path
  -- coercion from zero to one printeth as the primitive `transport`, and
  -- any other as `coerce`.
  Coerce family from to value -> case (from, to) of
    (IntervalZero, IntervalOne) -> unwords [interval (`rendered` family), "transport", argument value]
    _ -> unwords (interval (`rendered` family) : "coerce" : map argument [from, to, value])
  -- a formal coercion hath no source form; it printeth as `carry`.
  Carry family from to value -> unwords (interval (`rendered` family) : "carry" : map argument [from, to, value])
  -- a composition and the glue forms print as their source forms, their
  -- cases as a system.
  Compose _ from to cases base -> unwords (interval (\inner -> system (rendered inner) cases) : "compose" : map argument [from, to, base])
  Glue base cases -> unwords [system (rendered names) [(equations, equivalence) | GlueCase equations _ equivalence <- cases], "glue", argument base]
  GlueIn _ cases value -> unwords [system (rendered names) [(caseFace glued, side) | (glued, side) <- cases], "englue", argument value]
  Unglue _ _ value -> argument value ++ " unglue"
  term@Apply {} -> case explicitSpine term of
    (Global symbol _, values)
      | Just fields <- recordFields symbol,
        length fields == length values ->
          "comatch {" ++ intercalate ", " [field ++ " ^ " ++ rendered names value | (field, value) <- zip fields values] ++ "}"
    (Global symbol _, value : rest)
      | Just field <- accessorField symbol ->
          application (argument value ++ "." ++ field) rest
    (function, arguments) -> application (argument function) arguments
  term -> atom display names term
  where
    argument = atom display names
    rendered = render display
    application function [] = function
    application function (first : rest) = unwords (argument first : function : map argument rest)
    -- a system's faces are outside any binder of its sides.
    equation (left, right) = argument left ++ " = " ++ argument right
    face equations = if null equations then "1 = 1" else intercalate ", " (map equation equations)
    system side cases = "{" ++ intercalate ", " [face equations ++ " ^ " ++ side value | (equations, value) <- cases] ++ "}"
    -- `{i ^ body}`, the body under a fresh interval variable.
    interval body = let name = fresh names Nothing in "{" ++ name ++ " ^ " ++ body (name : names) ++ "}"

-- a term that needeth no parentheses as an argument.
atom :: Shown -> [String] -> Term -> String
atom display names = \case
  Local index -> if index < length names then names !! index else "?"
  Global symbol _ -> shownSymbol display symbol
  Sort level -> shownSort display level
  Meta _ _ -> "?"
  Literal _ value -> renderLiteral value
  Field index value -> atom display names value ++ ".#" ++ show index
  Interval -> "𝕀"
  IntervalZero -> "0"
  IntervalOne -> "1"
  term@(PathLambda {}) -> render display names term
  term@(Pi {}) -> render display names term
  term@(Lambda {}) -> render display names term
  term@(Apply {})
    | (headTerm, arguments) <- explicitSpine term,
      null arguments || (case (headTerm, arguments) of (Global symbol _, [_]) -> isJust (accessorField symbol); _ -> False) ->
        render display names term
  term -> "(" ++ render display names term ++ ")"

-- source names contain no dot; `type.field` is a hidden generated accessor.
-- its receiver and field suffice even when the type hath an imported alias.
accessorField :: SymbolId -> Maybe String
accessorField symbol
  | isJust (recordFields symbol) = Nothing
  | otherwise = case break (== '.') (symbolName symbol) of
      (owner, '.' : field) | not (null owner), not (null field) -> Just field
      _ -> Nothing

-- explicit arguments only, in order.
explicitSpine :: Term -> (Term, [Term])
explicitSpine term =
  let (function, arguments) = termSpine term
   in (function, [argument | (Explicit, argument) <- arguments])

-- `[@A: *; x, y: A; A]`. a binder that nothing mentioneth printeth only its
-- type. adjacent named inputs of one plicity share their written type, as the
-- tidier writeth them, unless the later type mentioneth an earlier name.
bracket :: Shown -> [String] -> [Slot] -> Term -> String
bracket display names items = \case
  Pi plicity domain codomain ->
    let used = mentions 0 codomain
        name = fresh names (Just domain)
        written = render display names domain
        -- an implicit input that nothing mentioneth is `@_`, or `@:` when
        -- no call writeth it, named when a later type mentioneth it.
        item = case plicity of
          Searched | used -> Single ("@: " ++ name ++ ": " ++ written)
          Searched -> Single ("@: " ++ written)
          Implicit | not used && not (returnsSort domain) -> Single ("@_: " ++ written)
          Implicit -> Named "@" [name] written
          Explicit | used -> Named "" [name] written
          Explicit -> Single written
        joined = case (item, items) of
          (Named marker [single] ty, Named marker' others ty' : rest)
            | marker == marker',
              ty == ty',
              not (any (`mentions` domain) [0 .. length others - 1]) ->
                Named marker (single : others) ty : rest
          _ -> item : items
     in bracket display (name : names) joined codomain
  result -> "[" ++ intercalate "; " (reverse (render display names result : map slot items)) ++ "]"
  where
    slot = \case
      Single text -> text
      Named marker group ty -> intercalate ", " (map (marker ++) (reverse group)) ++ ": " ++ ty

-- a rendered bracket slot: one written as is, or named inputs sharing a type,
-- the latest name first.
data Slot = Single String | Named String [String] String

lambda :: Shown -> [String] -> [String] -> Term -> String
lambda display names binders = \case
  Lambda plicity domain body ->
    let name = fresh names (Just domain)
     in lambda display (name : names) (((if plicity == Implicit then "@" else "") ++ name) : binders) body
  body -> "{" ++ intercalate ", " (reverse binders) ++ " ^ " ++ render display names body ++ "}"

-- type binders take capital letters, others small ones; a name in scope is
-- never reused.
fresh :: [String] -> Maybe Term -> String
fresh names domain = fromMaybe "a" (find (`notElem` names) candidates)
  where
    candidates
      | maybe False returnsSort domain = capital ++ [letter ++ show index | index <- [1 :: Int ..], letter <- capital]
      | otherwise = small ++ [letter ++ show index | index <- [1 :: Int ..], letter <- small]
    capital = map pure ['A' .. 'Z']
    small = map pure "abcde"

mentions :: Int -> Term -> Bool
mentions index = \case
  Local other -> other == index
  term -> or [mentions (index + binders) child | (binders, child) <- children term]
