-- | agreement of a host operation's model with its native operation.
--
-- a pure host operation computeth natively on literals and unfoldeth its
-- model on any other input. were the two to differ on one literal, a proof
-- about the model carried to that literal would prove `𝟘`. so a model is not
-- trusted for the file it standeth in: the kernel checketh by conversion that
-- it satisfieth the operation's defining equations, on variables. the
-- equations of each key fix its function on every literal by induction, as
-- `m + 0 = m` and `m + (n next) = (m + n) next` do, and conversion is closed
-- under substitution, so the model then agreeth with the native operation
-- wherever that computeth. the equations themselves are the trusted part.
--
-- an equation may name another host operation, whose native function is what
-- the equation meaneth; a model bound for that one was checked likewise.
module Tung.Core.Model (checkModel) where

import Control.Monad (foldM, forM_, unless, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (evalStateT)
import Data.Bifunctor (first)
import Data.List (find)
import Data.Map.Strict qualified as Map
import Tung.Core.Check qualified as K
import Tung.Core.Literal (hostTypeSymbol)
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Core.Universe (universes)
import Tung.Identity (ModuleId (..), SymbolId (..))
import Tung.Primitive (consConstructorId, emptyConstructorId, integerNegativeId, integerPositiveId, listName, naturalId, naturalSuccessorId, naturalZeroId, nayConstructorId, noneConstructorId, productConstructorId, someConstructorId, yeaConstructorId)

-- an equation over variables of the given types. the left side may be stuck
-- on some terms, such as a comparison of variables. each case replaceth every
-- occurrence of those terms in the left side's normal form by the values it
-- giveth, and stateth what the left side then is. since the left side is that
-- form with the stuck terms put back, a case decideth it wherever those terms
-- have the case's values.
data Equation = Equation [Term] Term [([(Term, Term)], Term)]

-- the model of a key must satisfy the key's equations.
checkModel :: Globals -> String -> SymbolId -> Either String ()
checkModel globals key model =
  equations globals key (Global model []) >>= zipWithM_ checked [0 :: Int ..]
  where
    checked position equation = first (failed position) (satisfied globals equation)
    failed position message = "the model of host key '" ++ key ++ "' doth not compute as the host doth: equation " ++ show position ++ ": " ++ message

-- both sides of each case are typed before they are compared, since a value
-- put for a stuck term might leave a term that hath no type.
satisfied :: Globals -> Equation -> Either String ()
satisfied globals (Equation types left cases) = flip evalStateT (universes []) do
  context <- foldM (\current ty -> K.bind current <$> K.evaluate globals current ty) K.emptyContext types
  let typed term = K.inferTerm globals context term >> K.evaluate globals context term
      normal term = typed term >>= lift . N.quote globals (length types)
  form <- normal left
  forM_ cases \(values, right) -> do
    stuck <- traverse (normal . fst) values
    -- the first stuck term is the outermost new input.
    let (abstracted, _) = abstractTerms stuck form
        put term (position, (_, value)) = substituteTerm (shiftTerm position value) term
    leftValue <- typed (foldl put abstracted (reverse (zip [0 ..] values)))
    rightValue <- typed right
    K.convert globals context leftValue rightValue

-- the defining equations of each key that may have a model, for the model
-- `f`. each input that the operation splitteth on is `0` or a successor, a
-- sign, or an empty or longer list, so the equations cover every literal.
equations :: Globals -> String -> Term -> Either String [Equation]
equations globals key f = case key of
  "equal_natural" ->
    pure
      [ closed (f `on` [zero, zero]) yea,
        one natural \n -> (f `on` [zero, next n]) `is` nay,
        one natural \m -> (f `on` [next m, zero]) `is` nay,
        two natural natural \m n -> (f `on` [next m, next n]) `is` (f `on` [m, n])
      ]
  "at_most_natural" ->
    pure
      [ closed (f `on` [zero, zero]) yea,
        one natural \n -> (f `on` [zero, next n]) `is` yea,
        one natural \m -> (f `on` [next m, zero]) `is` nay,
        two natural natural \m n -> (f `on` [next m, next n]) `is` (f `on` [m, n])
      ]
  "add_natural" ->
    pure
      [ one natural \m -> (f `on` [m, zero]) `is` m,
        two natural natural \m n -> (f `on` [m, next n]) `is` next (f `on` [m, n])
      ]
  "subtract_natural" ->
    pure
      [ one natural \m -> (f `on` [m, zero]) `is` m,
        one natural \n -> (f `on` [zero, next n]) `is` zero,
        two natural natural \m n -> (f `on` [next m, next n]) `is` (f `on` [m, n])
      ]
  "multiply_natural" -> do
    add <- host "add_natural"
    pure
      [ one natural \m -> (f `on` [m, zero]) `is` zero,
        two natural natural \m n -> (f `on` [m, next n]) `is` (add `on` [f `on` [m, n], m])
      ]
  -- the remainder groweth until it reacheth the divisor's predecessor `e`,
  -- and then the quotient groweth.
  "divide_remainder_natural" -> do
    equal <- host "equal_natural"
    pair <- pairOf natural
    pure
      [ one natural \n -> (f `on` [n, zero]) `is` pair zero n,
        one natural \e -> (f `on` [zero, next e]) `is` pair zero zero,
        two natural natural \n e ->
          let quotient = Field 0 (f `on` [n, next e])
              remainder = Field 1 (f `on` [n, next e])
              full = equal `on` [remainder, e]
           in (f `on` [next n, next e]) `when` [([(full, yea)], pair (next quotient) zero), ([(full, nay)], pair quotient (next remainder))]
      ]
  "natural_to_integer" -> pure [one natural \n -> (f `on` [n]) `is` above n]
  "integer_to_natural" -> do
    none <- constant noneConstructorId
    some <- constant someConstructorId
    pure
      [ one natural \n -> (f `on` [above n]) `is` (Apply Implicit some natural `on` [n]),
        one natural \n -> (f `on` [below n]) `is` Apply Implicit none natural
      ]
  "negate_integer" ->
    pure
      [ closed (f `on` [above zero]) (above zero),
        one natural \n -> (f `on` [above (next n)]) `is` below n,
        one natural \n -> (f `on` [below n]) `is` above (next n)
      ]
  -- `below n` is `-(n + 1)`, so numbers of two signs lose one from each.
  "add_integer" -> do
    add <- host "add_natural"
    let mixed order =
          [ one natural \n -> order (above zero) (below n) `is` below n,
            one natural \m -> order (above (next m)) (below zero) `is` above m,
            two natural natural \m n -> order (above (next m)) (below (next n)) `is` order (above m) (below n)
          ]
    pure $
      [ two natural natural \m n -> (f `on` [above m, above n]) `is` above (add `on` [m, n]),
        two natural natural \m n -> (f `on` [below m, below n]) `is` below (next (add `on` [m, n]))
      ]
        ++ mixed (\positive negative -> f `on` [positive, negative])
        ++ mixed (\positive negative -> f `on` [negative, positive])
  "subtract_integer" -> do
    add <- host "add_integer"
    pure
      [ one integer \a -> (f `on` [a, above zero]) `is` (add `on` [a, above zero]),
        two integer natural \a n -> (f `on` [a, above (next n)]) `is` (add `on` [a, below n]),
        two integer natural \a n -> (f `on` [a, below n]) `is` (add `on` [a, above (next n)])
      ]
  "multiply_integer" -> do
    multiply <- host "multiply_natural"
    -- a product `size` of two signs is its negation, for `0` and for `k + 1`.
    let negated size k = [([(size, zero)], above zero), ([(size, next k)], below k)]
    pure
      [ two natural natural \m n -> (f `on` [above m, above n]) `is` above (multiply `on` [m, n]),
        two natural natural \m n -> (f `on` [below m, below n]) `is` above (multiply `on` [next m, next n]),
        Equation [natural, natural, natural] (f `on` [above (Local 2), below (Local 1)]) (negated (multiply `on` [Local 2, next (Local 1)]) (Local 0)),
        Equation [natural, natural, natural] (f `on` [below (Local 2), above (Local 1)]) (negated (multiply `on` [next (Local 2), Local 1]) (Local 0))
      ]
  "equal_integer" -> do
    equal <- host "equal_natural"
    pure
      [ two natural natural \m n -> (f `on` [above m, above n]) `is` (equal `on` [m, n]),
        two natural natural \m n -> (f `on` [below m, below n]) `is` (equal `on` [m, n]),
        two natural natural \m n -> (f `on` [above m, below n]) `is` nay,
        two natural natural \m n -> (f `on` [below m, above n]) `is` nay
      ]
  "at_most_integer" -> do
    atMost <- host "at_most_natural"
    pure
      [ two natural natural \m n -> (f `on` [above m, above n]) `is` (atMost `on` [m, n]),
        two natural natural \m n -> (f `on` [below m, below n]) `is` (atMost `on` [n, m]),
        two natural natural \m n -> (f `on` [above m, below n]) `is` nay,
        two natural natural \m n -> (f `on` [below m, above n]) `is` yea
      ]
  -- the remainder is never negative: where `m = q · (e + 1) + r`, the dividend
  -- `-(m + 1)` is `-(q + 1) · (e + 1) + (e - r)`.
  "divide_remainder_integer" -> do
    divide <- host "divide_remainder_natural"
    subtract' <- host "subtract_natural"
    pair <- pairOf integer
    let quotient m e = Field 0 (divide `on` [m, next e])
        remainder m e = Field 1 (divide `on` [m, next e])
        rest m e = above (subtract' `on` [e, remainder m e])
        (m2, e1, k0) = (Local 2, Local 1, Local 0)
    pure
      [ one natural \m -> (f `on` [above m, above zero]) `is` pair (above zero) (above m),
        one natural \m -> (f `on` [below m, above zero]) `is` pair (above zero) (below m),
        two natural natural \m e -> (f `on` [above m, above (next e)]) `is` pair (above (quotient m e)) (above (remainder m e)),
        Equation
          [natural, natural, natural]
          (f `on` [above m2, below e1])
          [ ([(quotient m2 e1, zero)], pair (above zero) (above (remainder m2 e1))),
            ([(quotient m2 e1, next k0)], pair (below k0) (above (remainder m2 e1)))
          ],
        two natural natural \m e -> (f `on` [below m, above (next e)]) `is` pair (below (quotient m e)) (rest m e),
        two natural natural \m e -> (f `on` [below m, below e]) `is` pair (above (next (quotient m e))) (rest m e)
      ]
  "equal_unicode" -> byCode "equal_natural"
  "at_most_unicode" -> byCode "at_most_natural"
  -- strings are compared and joined as their lists of scalars, whose laws
  -- the model must satisfy as a function of those lists.
  "equal_string" -> do
    (compared, unicodes, empty, cons) <- overLists id
    equal <- host "equal_unicode"
    pure
      [ closed (compared `on` [empty, empty]) yea,
        two unicode unicodes \b m -> (compared `on` [empty, cons b m]) `is` nay,
        two unicode unicodes \a l -> (compared `on` [cons a l, empty]) `is` nay,
        four unicode unicodes \a l b m ->
          (compared `on` [cons a l, cons b m]) `when` [([(equal `on` [a, b], yea)], compared `on` [l, m]), ([(equal `on` [a, b], nay)], nay)]
      ]
  "at_most_string" -> do
    (compared, unicodes, empty, cons) <- overLists id
    atMost <- host "at_most_unicode"
    pure
      [ closed (compared `on` [empty, empty]) yea,
        two unicode unicodes \b m -> (compared `on` [empty, cons b m]) `is` yea,
        two unicode unicodes \a l -> (compared `on` [cons a l, empty]) `is` nay,
        four unicode unicodes \a l b m ->
          let there = atMost `on` [a, b]
              back = atMost `on` [b, a]
           in (compared `on` [cons a l, cons b m])
                `when` [ ([(there, yea), (back, yea)], compared `on` [l, m]),
                         ([(there, yea), (back, nay)], yea),
                         ([(there, nay), (back, yea)], nay)
                       ]
      ]
  "join_string" -> do
    fromList <- host "list_to_string"
    (joined, unicodes, empty, cons) <- overLists \case
      Apply Explicit function list | function == fromList -> list
      term -> term
    pure
      [ one unicodes \m -> (joined `on` [empty, m]) `is` m,
        Equation [unicode, unicodes, unicodes] (joined `on` [cons (Local 2) (Local 1), Local 0]) [([], cons (Local 2) (joined `on` [Local 1, Local 0]))]
      ]
  _ -> Left ("host key '" ++ key ++ "' may have no model")
  where
    natural = Global naturalId []
    integer = primitive "ℤ"
    unicode = primitive "unicode"
    primitive name = Global (SymbolId PrimitiveModule name) []
    zero = Global naturalZeroId []
    next n = Global naturalSuccessorId [] `on` [n]
    above n = Global integerPositiveId [] `on` [n]
    below n = Global integerNegativeId [] `on` [n]
    yea = Global yeaConstructorId []
    nay = Global nayConstructorId []
    on function inputs = applyArguments function [(Explicit, input) | input <- inputs]
    closed left right = Equation [] left [([], right)]
    left `is` right = left `when` [([], right)]
    when = (,)
    one ty scope = let (left, cases) = scope (Local 0) in Equation [ty] left cases
    two former latter scope = let (left, cases) = scope (Local 1) (Local 0) in Equation [former, latter] left cases
    four former latter scope = let (left, cases) = scope (Local 3) (Local 2) (Local 1) (Local 0) in Equation [former, latter, former, latter] left cases
    -- an earlier host operation, by its key.
    host wanted = maybe (Left ("the model of host key '" ++ key ++ "' needeth host key '" ++ wanted ++ "' bound first")) Right do
      (symbol, _) <- find (bound wanted . definitionBody . snd) (Map.toList globals)
      pure (Global symbol [])
    bound wanted = \case
      Host actual _ -> actual == wanted
      _ -> False
    -- a constructor or family at the base universe, where every host value is.
    constant symbol = case Map.lookup symbol globals of
      Just Definition {definitionUniverses} -> Right (Global symbol (replicate definitionUniverses LZero))
      Nothing -> Left ("the model of host key '" ++ key ++ "' needeth " ++ symbolName symbol)
    pairOf ty = (\constructor a b -> Apply Implicit (Apply Implicit constructor ty) ty `on` [a, b]) <$> constant productConstructorId
    -- a comparison of scalars is that of their code points.
    byCode wanted = do
      compared <- host wanted
      code <- host "unicode_to_natural"
      pure [two unicode unicode \a b -> (f `on` [a, b]) `is` (compared `on` [code `on` [a], code `on` [b]])]
    -- the model as a function of its two strings' lists: `string_to_list a`
    -- standeth still on a variable `a`, so the model's normal form readeth
    -- the strings through it alone, or it is rejected.
    overLists within = do
      toList <- host "string_to_list"
      list <- maybe (Left "missing list") constant (hostTypeSymbol listName)
      empty <- constant emptyConstructorId
      cons <- constant consConstructorId
      form <- N.normalise globals 2 (f `on` [Local 1, Local 0])
      let unicodes = list `on` [unicode]
          (body, _) = abstractTerms [toList `on` [Local 1], toList `on` [Local 0]] (within form)
      unless (all (< 2) (freeIndices body)) (Left ("the model of host key '" ++ key ++ "' must read its strings as lists"))
      pure
        ( Lambda Explicit unicodes (Lambda Explicit unicodes body),
          unicodes,
          Apply Implicit empty unicode,
          \a l -> Apply Implicit cons unicode `on` [a, l]
        )
