{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

-- | the values that evaluation maketh, and what can be read from one or built
-- of others without evaluating. the rules themselves stand in
-- `Tung.Core.Normalise` and, for coercion, composition, and glue, in
-- `Tung.Core.Kan`.
module Tung.Core.Value
  ( Value (..),
    Closure (..),
    Line (..),
    Neutral (..),
    MetaResolver,
    Normaliser (..),
    openNormaliser,
    closed,
    broken,
    closure,
    pattern VConstant,
    applyNeutral,
    neutralSpine,
    pathLayers,
    constructorForm,
    etaFields,
    intervalValue,
    intervalOf,
    pointOf,
    native,
    constantLine,
    familyApplied,
    familyType,
    formalCoerce,
    glueType,
    glueValue,
  )
where

import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (literalConstructor, literalType)
import Tung.Core.Syntax
import Tung.Identity (SymbolId (..))

data Value
  = VSort Level
  | VPi Plicity Value Closure
  | VLambda Plicity Value Closure
  | VNeutral Neutral
  | VLiteral SymbolId HostLiteral
  | -- a transparent global applied to its spine, with its unfolding computed
    -- only when forced. evaluation keepeth definitions folded in nested
    -- positions; every public evaluation result is forced at its head.
    VGlued SymbolId [Level] [(Plicity, Value)] Value
  | -- a field of a folded value, with its projection computed only when
    -- forced: `(s make z).value` forced is a field of the
    -- eliminator its definition is stuck in, and quoting that quoteth every
    -- method.
    VGluedField Int Value Value
  | -- the type of an interval variable, which no universe containeth.
    VInterval
  | -- an interval value that is no variable; a variable is a neutral local,
    -- as 'intervalValue' keepeth it.
    VIntervalValue I.Point
  | VPath Closure Value Value
  | VPathLambda Closure
  | -- a glue type whose cases' faces are neither true nor impossible: its
    -- base, then its cases.
    VGlue Value [GlueCase I.Face Value]
  | -- a value of a glue type: the type's base and cases, each with its
    -- value on its face, then the base value.
    VGlueIn Value [(GlueCase I.Face Value, Value)] Value
  deriving stock (Show)

-- a closure is a body over an environment, its universe parameters' levels
-- and its locals' values, or a line that coercion's and composition's rules
-- build, taking the caller's normaliser and input. without levels each
-- parameter standeth for itself.
data Closure = Closure [Level] [Value] Term | Native Line
  deriving stock (Show)

-- a body whose universe parameters stand for themselves.
closure :: [Value] -> Term -> Closure
closure = Closure []

newtype Line = Line (Normaliser -> Value -> Value)

instance Show Line where
  show _ = "<line>"

-- neutral locals use levels, so extending a context requireth no shifting.
-- neutral applications inherit their plicity check from the core checker.
data Neutral
  = NLocal Int
  | NGlobal SymbolId [Level]
  | NApply Plicity Neutral Value
  | NMeta Int [Value]
  | NField Int Neutral
  | -- a stuck path at an interval value that is neither endpoint, with its
    -- type's endpoints.
    NPathApply Neutral I.Point Value Value
  | -- a coercion whose line is stuck, as a line of neutral types.
    NCoerce Closure I.Point I.Point Value
  | -- a formal coercion along a line of an indexed family whose parameters
    -- stay put, which only an eliminator taketh apart.
    NCarry Closure I.Point I.Point Value
  | -- a composition whose type is stuck, with the cases whose faces are
    -- neither zero nor one.
    NCompose Value I.Point I.Point [(I.Face, Closure)] Value
  | -- a stuck value of a glue type taken to its base, with the type's base
    -- and cases.
    NUnglue Value [GlueCase I.Face Value] Neutral
  deriving stock (Show)

-- closures contain syntax and values, never a snapshot of the solution store.
-- elaboration supplieth the current resolver at every evaluation or quotation.
type MetaResolver = Int -> Maybe Term

-- evaluation taketh checked terms alone, and on those it is total, so it is a
-- plain lazy function: a value that no rule readeth is never computed. a term
-- that breaketh this ground is a fault of the compiler, never of a source, and
-- endeth the run rather than letting anything be accepted.
broken :: String -> a
broken message = error ("evaluation met an unchecked term: " ++ message)

-- the hole solutions, definitions, and next negative probe level that
-- evaluation and quotation read. a hole solved after a value was made may
-- unblock a neutral in it, so forcing tryeth a neutral again; without holes
-- a neutral is stuck for good, and forcing leaveth it.
data Normaliser = Normaliser
  { resolveMeta :: MetaResolver,
    normalHoles :: Bool,
    normalGlobals :: Globals,
    probeLevel :: Int
  }

openNormaliser :: MetaResolver -> Globals -> Normaliser
openNormaliser resolve globals = Normaliser resolve True globals (-1)

-- checked core hath no holes.
closed :: Globals -> Normaliser
closed globals = Normaliser (\_ -> broken "unresolved term inference hole in core") False globals (-1)

-- an interval variable is a neutral local, so holes, patterns, and η treat
-- interval variables as any other local.
intervalValue :: I.Point -> Value
intervalValue = \case
  I.Variable level -> VNeutral (NLocal level)
  point -> VIntervalValue point

-- a value of interval type as a point.
intervalOf :: Value -> Maybe I.Point
intervalOf = \case
  VIntervalValue point -> Just point
  VNeutral (NLocal level) -> Just (I.Variable level)
  _ -> Nothing

pointOf :: Value -> I.Point
pointOf = fromMaybe (broken "an interval value is required") . intervalOf

native :: (Normaliser -> Value -> Value) -> Closure
native = Native . Line

-- a type that is a family applied in full, as its name, universe levels,
-- parameters, and indices.
familyApplied :: Normaliser -> Value -> Maybe (SymbolId, [Level], [(Plicity, Value)], [(Plicity, Value)])
familyApplied normaliser = \case
  VConstant name levels arguments
    | Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveIndexPlicities}} <- Map.lookup name (normalGlobals normaliser),
      length arguments == inductiveParameterCount + length inductiveIndexPlicities ->
        let (parameters, indices) = splitAt inductiveParameterCount arguments in Just (name, levels, parameters, indices)
  _ -> Nothing

familyType :: SymbolId -> [Level] -> [(Plicity, Value)] -> [(Plicity, Value)] -> Value
familyType name levels parameters indices = VNeutral (applyNeutral (NGlobal name levels) (parameters ++ indices))

-- a formal coercion, which from a point to itself is its value.
formalCoerce :: Closure -> I.Point -> I.Point -> Value -> Value
formalCoerce line from to value
  | from == to = value
  | otherwise = VNeutral (NCarry line from to value)

-- a neutral's path applications from the innermost, and what they apply.
pathLayers :: Neutral -> (Neutral, [(I.Point, Value, Value)])
pathLayers = go []
  where
    go layers (NPathApply inner point left right) = go ((point, left, right) : layers) inner
    go layers neutral = (neutral, layers)

-- a glue type, which is its case's type where that case's face holdeth.
glueType :: Value -> [GlueCase I.Face Value] -> Value
glueType base cases = case [ty | GlueCase face ty _ <- cases, I.isTrue face] of
  ty : _ -> ty
  [] -> VGlue base cases

-- a value of a glue type, which is its case's value where that case's face
-- holdeth.
glueValue :: Value -> [(GlueCase I.Face Value, Value)] -> Value -> Value
glueValue base cases inner = case [side | (glued, side) <- cases, I.isTrue (caseFace glued)] of
  side : _ -> side
  [] -> VGlueIn base cases inner

-- a line that is the same value at every point.
constantLine :: Value -> Closure
constantLine value = native \_ _ -> value

-- the fields of a saturated constructor application of an η family.
etaFields :: Globals -> Neutral -> Maybe [Value]
etaFields globals neutral = case neutralSpine neutral of
  (NGlobal constructor _, arguments) -> etaConstructorFields globals constructor arguments
  _ -> Nothing

-- a numeric literal readeth as its outer constructor; its fields stay literal
-- so induction, index matching, and unification share the same compact view.
constructorForm :: Value -> Value
constructorForm = \case
  VLiteral _ literal
    | Just (constructor, fields) <- literalConstructor literal ->
        VNeutral (applyNeutral (NGlobal constructor []) [(Explicit, VLiteral (literalType field) field) | field <- fields])
  value -> value

-- a constant that doth not compute further, with its universe levels and
-- arguments: a constructor or type family application, or a stuck computation.
pattern VConstant :: SymbolId -> [Level] -> [(Plicity, Value)] -> Value
pattern VConstant name levels arguments <- VNeutral (neutralSpine -> (NGlobal name levels, arguments))

-- a neutral applied to a spine of arguments; 'neutralSpine' undoeth it.
applyNeutral :: Neutral -> [(Plicity, Value)] -> Neutral
applyNeutral = foldl (\function (plicity, argument) -> NApply plicity function argument)

neutralSpine :: Neutral -> (Neutral, [(Plicity, Value)])
neutralSpine = go []
  where
    go arguments (NApply plicity function argument) = go ((plicity, argument) : arguments) function
    go arguments headValue = (headValue, arguments)
