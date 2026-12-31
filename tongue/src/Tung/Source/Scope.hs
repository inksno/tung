-- | lexical scope and structural-recursion context shared by source checking.
-- names, values, and types have the same depth; anonymous binders still count.
-- only these transitions introduce ordinary local bindings.
module Tung.Source.Scope
  ( Scope (..),
    Role (..),
    IndexPattern (..),
    Recursion (..),
    Memo (..),
    Evidence (..),
    emptyScope,
    recursiveBinding,
    recursionFailure,
    extend,
    bindDomain,
    bindQuoted,
    applyInput,
    applyValue,
    applyParameter,
    define,
    depth,
    localTerm,
    mentionedLevels,
    mentionedAmong,
    quote,
    quoteFolded,
    eval,
    evalArgument,
    inferCore,
    typeCore,
    requireUniverse,
  )
where

import Data.List (find)
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (SymbolId)
import Tung.Source.Syntax (bindingName)
import Tung.Source.Unify qualified as E

type Elaboration = E.Elaboration

data Scope = Scope
  { scopeContext :: K.Context,
    scopeNames :: [Maybe String],
    -- innermost first; nested definitions retain enclosing induction evidence.
    scopeRecursions :: [Recursion]
  }

emptyScope :: Scope
emptyScope = Scope K.emptyContext [] []

recursiveBinding :: String -> Scope -> Maybe Recursion
recursiveBinding name = find ((== name) . recursionName) . scopeRecursions

-- each explicit input of a recursive definition is fixed outside the
-- eliminator, matched structurally, rebound by the motive, or an index leaf
-- identified by its original input level.
data Role = Fixed Int | Structural | Quantified | Index Int
  deriving stock (Eq)

-- an index in constructor form over variables, as `n s` or `a ‥ ∅`.
-- leaf levels identify the declaration's inputs, even after branch refinement.
data IndexPattern = IndexVariable Int | IndexConstructor SymbolId [IndexPattern]
  deriving stock (Eq)

data Recursion = Recursion
  { recursionName :: String,
    -- a mutual let's identity, which a call of it resolveth to.
    recursionSymbol :: Maybe SymbolId,
    recursionRoles :: [Role],
    -- each child must match this declared shape before its hypothesis is used.
    recursionIndices :: [IndexPattern],
    -- column positions and plicities rebound after each constructor's fields.
    recursionQuantified :: [(Int, Plicity)],
    -- direct children of the matched value and their induction hypotheses.
    recursionHypotheses :: [(Int, Int)],
    -- present when a call reacheth past a direct child.
    recursionMemo :: Maybe Memo,
    -- the result is an effect, so a refused call nameth `fast`.
    recursionLoops :: Bool
  }

-- a structural refusal. a let whose result is an effect may mean to loop without
-- bound, which a fast declaration doth.
recursionFailure :: Bool -> String -> Elaboration a
recursionFailure loops message = E.failure (message ++ if loops then "; an effect that loopeth without bound is a fast declaration" else "")

-- course-of-values recursion, as lean's `brecOn`: the motive paireth
-- `Below x` with `P x`, where `Below x` holdeth the tuples of every
-- recursive descendant. joint tuples also retain ordinary nested containers;
-- only the root's tuples may justify a call.
data Memo = Memo
  { memoRoot :: SymbolId,
    -- the definition that made the tuples. mutual functions share one's.
    memoOwner :: String,
    -- the field indices of this function's result among those `P` paireth.
    memoResultPath :: [Int],
    -- target indices precede the value in each joint tuple motive.
    memoTypes :: [(SymbolId, ([Plicity], N.Value))],
    memoEntries :: [(N.Value, Evidence)]
  }

-- where a known value's tuple is: its checked target, a local, and the
-- tuple's field indices in it. a function field's projection taketh the same
-- arguments as the field.
data Evidence = Evidence
  { evidenceTarget :: SymbolId,
    evidenceLevel :: Int,
    evidencePath :: [Int],
    -- a proper descendant hath its `P`; the matched input itself hath only
    -- its `Below`, and so justifieth no call.
    evidenceProper :: Bool
  }

extend :: Scope -> Maybe String -> N.Value -> Scope
extend Scope {..} name ty = Scope (K.bind scopeContext ty) ((name >>= bindingName) : scopeNames) scopeRecursions

-- the codomain and extended scope share the same fresh neutral input.
bindDomain :: Scope -> Maybe String -> N.Value -> N.Closure -> Elaboration (Scope, N.Value)
bindDomain scope name domain codomain =
  (extend scope name domain,) <$> E.instantiate codomain (N.VNeutral (N.NLocal (depth scope)))

-- as 'bindDomain', with the domain as a term of the outer scope. it is quoted
-- folded: a method's domain may be the whole goal, and a parameter `s: ℝ
-- quotient ≈`, normalised, unfoldeth `≈` into real equivalence.
bindQuoted :: Scope -> Maybe String -> N.Value -> N.Closure -> Elaboration (Term, Scope, N.Value)
bindQuoted scope name domain codomain = do
  domainTerm <- quoteFolded scope domain
  (inner, next) <- bindDomain scope name domain codomain
  pure (domainTerm, inner, next)

-- applieth a term to the explicit input that `build` maketh from the input's
-- type, and returneth the applied term with its type.
applyInput :: String -> Scope -> (Term, N.Value) -> (N.Value -> Elaboration (Term, a)) -> Elaboration ((Term, N.Value), a)
applyInput problem scope (term, ty) build =
  E.force ty >>= \case
    N.VPi Explicit domain codomain -> do
      (input, result) <- build domain
      next <- eval scope input >>= E.instantiate codomain
      pure ((Apply Explicit term input, next), result)
    _ -> E.failure problem

-- applieth a term to a known value, whose term is made only when the
-- function type taketh an input of that plicity.
applyValue :: String -> Plicity -> (Term, N.Value) -> Elaboration Term -> N.Value -> Elaboration (Term, N.Value)
applyValue problem plicity (term, ty) input value =
  E.force ty >>= \case
    N.VPi actual _ codomain | actual == plicity -> do
      inputTerm <- input
      (Apply plicity term inputTerm,) <$> E.instantiate codomain value
    _ -> E.failure problem

-- applieth a class's or bundle's constructor to a parameter of its family.
applyParameter :: Scope -> (Term, N.Value) -> (Plicity, N.Value) -> Elaboration (Term, N.Value)
applyParameter scope partial (_, value) = applyValue "a constructor taketh its family's parameters first" Implicit partial (quoteFolded scope value) value

depth :: Scope -> Int
depth = length . scopeNames

-- the local at a level, as a term of the scope.
localTerm :: Scope -> Int -> Term
localTerm scope level = Local (depth scope - level - 1)

-- the levels a term's free indices name in the scope.
mentionedLevels :: Scope -> Term -> [Int]
mentionedLevels scope = map (\index -> depth scope - index - 1) . freeIndices

-- the candidates among the locals a value's normal form nameth. its folded
-- form nameth each of them too, for a definition is closed, so the normal
-- form, which for a real number holdeth its whole regularity proof, is built
-- only when the folded form nameth a candidate.
mentionedAmong :: Scope -> [Int] -> N.Value -> Elaboration [Int]
mentionedAmong scope candidates value = do
  folded <- among <$> quoteFolded scope value
  if null folded then pure [] else among <$> quote scope value
  where
    among = filter (`elem` candidates) . mentionedLevels scope

quote :: Scope -> N.Value -> Elaboration Term
quote scope = E.quote (depth scope)

quoteFolded :: Scope -> N.Value -> Elaboration Term
quoteFolded scope = E.quoteFolded (depth scope)

eval :: Scope -> Term -> Elaboration N.Value
eval Scope {scopeContext} = E.evaluate scopeContext

-- an argument's value, folded until forced.
evalArgument :: Scope -> Term -> Elaboration N.Value
evalArgument Scope {scopeContext} = E.evaluateGlued scopeContext

inferCore :: Scope -> Term -> Elaboration N.Value
inferCore Scope {scopeContext} = E.infer scopeContext

-- the type of a term that elaboration built of checked parts.
typeCore :: Scope -> Term -> Elaboration N.Value
typeCore Scope {scopeContext} = E.typeOf scopeContext

requireUniverse :: Scope -> N.Value -> Elaboration Level
requireUniverse Scope {scopeContext} value =
  E.force value >>= \case
    N.VSort level -> pure level
    N.VNeutral (N.NMeta _ _) -> do
      level <- E.freshLevel
      E.unify scopeContext value (N.VSort level)
      pure level
    _ -> E.failure "annotation is not a type"

-- a let-bound local carrieth its value, so conversion seeth through it.
define :: Scope -> Maybe String -> N.Value -> N.Value -> Scope
define Scope {..} name value ty =
  Scope (K.Context (value : K.contextValues scopeContext) (ty : K.contextTypes scopeContext)) ((name >>= bindingName) : scopeNames) scopeRecursions
