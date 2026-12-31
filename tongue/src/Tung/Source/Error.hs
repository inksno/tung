-- | source locations remain separate from diagnostic text. elaboration keepeth
-- the innermost failing expression's span, and declaration and import context
-- preserve it. kernel and NBE failures acquire a location only when they cross
-- the source boundary. string APIs render failures at exit; diagnostic APIs
-- keep kind, module path, span, and text.
module Tung.Source.Error
  ( CompileFailure (..),
    FailureKind (..),
    fromString,
    toString,
    failure,
    Verdict,
    inContext,
    atSpan,
    compilationFailure,
  )
where

import Control.Applicative ((<|>))
import Data.Bifunctor (first)
import Tung.Token qualified as Token

-- a failure names the module it arose in, by `bring` path, and the span of the
-- token or declaration at fault. its message includeth the chain of `bring`
-- paths that led to that module.
data CompileFailure = CompileFailure
  { failureKind :: FailureKind,
    failurePath :: Maybe String,
    failureSpan :: Maybe Token.SourceSpan,
    failureText :: String,
    failureRelated :: [(Token.SourceSpan, String)]
  }
  deriving stock (Eq, Show)

data FailureKind = ParseFailure | CheckFailure
  deriving stock (Eq, Show)

fromString :: Either String a -> Either Token.SourceFailure a
fromString = first (Token.sourceFailure Nothing)

toString :: Either Token.SourceFailure a -> Either String a
toString = first Token.failureMessage

failure :: String -> Either Token.SourceFailure a
failure = Left . Token.sourceFailure Nothing

-- the kernel's answer on one definition.
type Verdict = Either Token.SourceFailure ()

inContext :: String -> Either Token.SourceFailure a -> Either Token.SourceFailure a
inContext prefix = first (\failure -> failure {Token.failureMessage = prefix ++ Token.failureMessage failure})

-- an inner expression's location outranketh its surrounding expression or
-- declaration. adding context never changeth that location.
atSpan :: Token.SourceSpan -> Either Token.SourceFailure a -> Either Token.SourceFailure a
atSpan span = first (\failure -> failure {Token.failureSpan = Token.failureSpan failure <|> Just span})

compilationFailure :: FailureKind -> Either Token.SourceFailure a -> Either CompileFailure a
compilationFailure kind = first (\Token.SourceFailure {..} -> CompileFailure kind Nothing failureSpan failureMessage failureRelated)
