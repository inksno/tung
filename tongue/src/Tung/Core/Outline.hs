-- | kernel answers as lines, for comparing a port of the kernel with this one.
-- every word standeth before its inputs, and a count before what it counteth,
-- so no bracket is needed.
--
-- `outlineCore` printeth checked definitions with all that they reach, one a
-- line, and numbereth them; `known_…` lines give the numbers of those that
-- literals and host operations need. `outlineNormal` printeth the normal form
-- of each definition's type and value by the same numbers.
--
-- for `outlineLevels`, each line of the input asketh about universe levels. it is three parts
-- between `|`: constraints that are assumed, constraints to prove from them,
-- and the levels that instantiate the assumed ones. a level is `zero`,
-- `parameter n`, `hole n`, `next l`, or `max l l`, and a constraint is
-- `equal l l` or `below l l`.
module Tung.Core.Outline (outlineLevels, outlineCore, outlineNormal) where

import Data.Char (isDigit, ord)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Tung.Core.Check (Environment (..))
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax hiding (levelAtoms)
import Tung.Core.Universe hiding (Atom (..), levelAtoms)
import Tung.Core.Universe qualified as U
import Tung.Identity (ModuleId (..), SymbolId (..))
import Tung.Primitive

outlineLevels :: String -> [String]
outlineLevels = concatMap (maybe ["no question"] answer . question) . lines

data Item = Number Int | ALevel Level | AConstraint Constraint

question :: String -> Maybe ([Constraint], [Constraint], [Level])
question text = case traverse (items . words) (parts text) of
  Just [assumed, proved, given] -> (,,) <$> traverse constraint assumed <*> traverse constraint proved <*> traverse level given
  _ -> Nothing
  where
    parts written = case break (== '|') written of
      (part, _ : rest) -> part : parts rest
      (part, []) -> [part]
    constraint = \case
      AConstraint value -> Just value
      _ -> Nothing
    level = \case
      ALevel value -> Just value
      _ -> Nothing

-- read from the last word, so each word findeth its inputs already read.
items :: [String] -> Maybe [Item]
items = foldr (\word rest -> rest >>= item word) (Just [])
  where
    item word rest = case (word, rest) of
      ("zero", _) -> Just (ALevel LZero : rest)
      ("parameter", Number index : later) -> Just (ALevel (LParam index) : later)
      ("hole", Number index : later) -> Just (ALevel (LMeta index) : later)
      ("next", ALevel inner : later) -> Just (ALevel (LSucc inner) : later)
      ("max", ALevel left : ALevel right : later) -> Just (ALevel (LMax left right) : later)
      ("equal", ALevel left : ALevel right : later) -> Just (AConstraint (LevelEqual left right) : later)
      ("below", ALevel left : ALevel right : later) -> Just (AConstraint (LevelBelow left right) : later)
      _
        | all isDigit word -> Just (Number (read word) : rest)
        | otherwise -> Nothing

answer :: ([Constraint], [Constraint], [Level]) -> [String]
answer (assumed, proved, given) =
  [ "satisfiable " ++ truth solvable,
    "one by one " ++ truth (satisfiableInTurn assumed)
  ]
    ++ concatMap about assumed
    ++ ["proved " ++ truth (entails assumed conclusion) | conclusion <- proved]
    ++ ["all proved " ++ truth (entailsAll assumed proved)]
    ++ [unwords ("least" : show hole : levelWords value) | solvable, (hole, value) <- Map.toList (leastHoles holes assumed)]
  where
    solvable = satisfiable assumed
    holes = Set.fromList [index | level <- concatMap constraintLevels assumed, U.Meta index <- Map.keys (U.levelAtoms level)]
    about constraint =
      [ unwords (constraintWords (normalised constraint)),
        "trivial " ++ truth (trivial constraint),
        unwords ("no level but zero" : map show (zeroHoles constraint)),
        either ("refused " ++) (unwords . ("instance" :) . constraintWords) (instantiateConstraint given constraint)
      ]
    normalised = \case
      LevelEqual left right -> LevelEqual (normaliseLevel left) (normaliseLevel right)
      LevelBelow left right -> LevelBelow (normaliseLevel left) (normaliseLevel right)

truth :: Bool -> String
truth holding = if holding then "yea" else "nay"

constraintWords :: Constraint -> [String]
constraintWords = \case
  LevelEqual left right -> "equal" : levelWords left ++ levelWords right
  LevelBelow left right -> "below" : levelWords left ++ levelWords right

levelWords :: Level -> [String]
levelWords = \case
  LZero -> ["zero"]
  LParam index -> ["parameter", show index]
  LMeta index -> ["hole", show index]
  LSucc inner -> "next" : levelWords inner
  LMax left right -> "max" : levelWords left ++ levelWords right

-- the definitions of one module, numbered with all that they reach.
data Reached = Reached
  { reachedGlobals :: Globals,
    reachedRoots :: [SymbolId],
    reachedNumbers :: Map.Map SymbolId Int
  }

reach :: Environment -> ModuleId -> Reached
reach (Environment globals) owner = Reached globals roots (Map.fromList (zip (Set.toAscList (walk Set.empty (roots ++ map snd knownSymbols))) [0 ..]))
  where
    roots = [name | name <- Map.keys globals, symbolModule name == owner]
    walk seen = \case
      [] -> seen
      name : rest
        | Set.member name seen -> walk seen rest
        | Just definition <- Map.lookup name globals -> walk (Set.insert name seen) (definitionReferences definition ++ rest)
        | otherwise -> walk seen rest

knownSymbols :: [(String, SymbolId)]
knownSymbols =
  [ ("natural", naturalId),
    ("zero", naturalZeroId),
    ("next", naturalSuccessorId),
    ("nonnegative", integerPositiveId),
    ("next_negative", integerNegativeId),
    ("yea", yeaConstructorId),
    ("nay", nayConstructorId),
    ("none", noneConstructorId),
    ("some", someConstructorId),
    ("pair", productConstructorId),
    ("empty", emptyConstructorId),
    ("cons", consConstructorId)
  ]
    ++ [(name, SymbolId PrimitiveModule name) | name <- literalTypeNames]

definitionReferences :: Definition -> [SymbolId]
definitionReferences Definition {definitionType, definitionBody} =
  termReferences definitionType ++ case definitionBody of
    Transparent term -> termReferences term
    TypeConstructor info -> metadata info
    EliminationTarget info term -> metadata info ++ termReferences term
    DataConstructor family _ -> [family]
    Eliminator family -> [family]
    Host _ model -> maybe [] pure model
    Assumption -> []
    Fixpoint _ term -> termReferences term
  where
    metadata InductiveInfo {inductiveFamilies, inductiveConstructorInfo, inductiveRules} =
      inductiveFamilies
        ++ concat [name : concat [termReferences ty | (_, ty, _) <- fields] | (name, fields) <- inductiveConstructorInfo]
        ++ concatMap termReferences inductiveRules

outlineCore :: Environment -> ModuleId -> [String]
outlineCore environment owner =
  [unwords ["known_" ++ name, show number] | (name, symbol) <- knownSymbols, Just number <- [Map.lookup symbol reachedNumbers]]
    ++ [unwords ("root" : [symbolNumber reached name]) | name <- reachedRoots]
    ++ [unwords (definitionWords reached name (reachedGlobals Map.! name)) | name <- Map.keys reachedNumbers]
  where
    reached@Reached {..} = reach environment owner

outlineNormal :: Environment -> ModuleId -> [String]
outlineNormal environment owner =
  concat
    [ line "type" name definitionType ++ case definitionBody of
        Transparent term -> line "value" name term
        _ -> []
    | name <- reachedRoots,
      let Definition {definitionType, definitionBody} = reachedGlobals Map.! name
    ]
  where
    reached@Reached {..} = reach environment owner
    line part name term = [unwords (part : symbolNumber reached name : either (("broken" :) . pure) (termWords reached) (N.normalise reachedGlobals 0 term))]

symbolNumber :: Reached -> SymbolId -> String
symbolNumber Reached {reachedNumbers} name = maybe "unknown" show (Map.lookup name reachedNumbers)

counted :: (a -> [String]) -> [a] -> [String]
counted write values = show (length values) : concatMap write values

definitionWords :: Reached -> SymbolId -> Definition -> [String]
definitionWords reached name Definition {..} =
  ["definition", symbol name, show definitionUniverses]
    ++ counted constraintWords definitionConstraints
    ++ term definitionType
    ++ case definitionBody of
      Transparent value -> "transparent" : term value
      TypeConstructor info -> "family" : metadata info
      EliminationTarget info value -> "target" : metadata info ++ term value
      DataConstructor family index -> ["constructor", symbol family, show index]
      Eliminator family -> ["eliminator", symbol family]
      Host key model -> ["host", key, maybe "without" symbol model]
      Assumption -> ["assumption"]
      Fixpoint arity value -> "fixpoint" : show arity : term value
  where
    symbol = symbolNumber reached
    term = termWords reached
    metadata InductiveInfo {..} =
      ["metadata"]
        ++ counted (pure . symbol) inductiveFamilies
        ++ [show inductiveParameterCount, show inductiveConstructorParameterCount]
        ++ counted (pure . plicityWord) inductiveIndexPlicities
        ++ counted (\(constructor, fields) -> "made" : symbol constructor : counted field fields) inductiveConstructorInfo
        ++ counted term inductiveRules
    field (plicity, ty, recursive) = "input" : plicityWord plicity : maybe "without" symbol recursive : term ty

plicityWord :: Plicity -> String
plicityWord = \case
  Explicit -> "explicit"
  plicity
    | writable plicity -> "implicit"
    | otherwise -> "searched"

termWords :: Reached -> Term -> [String]
termWords reached = term
  where
    term = \case
      Local index -> ["local", show index]
      Global name levels -> "global" : symbolNumber reached name : counted levelWords levels
      Sort level -> "sort" : levelWords level
      Pi plicity domain codomain -> "pi" : plicityWord plicity : term domain ++ term codomain
      Lambda plicity domain body -> "lambda" : plicityWord plicity : term domain ++ term body
      Apply plicity function argument -> "apply" : plicityWord plicity : term function ++ term argument
      Let annotation value body -> "let" : term annotation ++ term value ++ term body
      Meta index arguments -> "meta" : show index : counted term arguments
      Literal _ literal -> literalWords literal
      Field index value -> "field" : show index : term value
      Interval -> ["interval"]
      IntervalZero -> ["interval_zero"]
      IntervalOne -> ["interval_one"]
      Path family left right -> "path" : concatMap term [family, left, right]
      PathLambda body -> "path_lambda" : term body
      PathApply path at left right -> "path_apply" : concatMap term [path, at, left, right]
      Coerce family from to value -> "coerce" : concatMap term [family, from, to, value]
      Carry family from to value -> "carry" : concatMap term [family, from, to, value]
      Compose ty from to cases base -> "compose" : concatMap term [ty, from, to] ++ counted (\(face, side) -> faceWords face ++ term side) cases ++ term base
      Glue base cases -> "glue" : term base ++ counted glueCase cases
      GlueIn base cases value -> "glue_in" : term base ++ counted (\(glued, side) -> glueCase glued ++ term side) cases ++ term value
      Unglue base cases value -> "unglue" : term base ++ counted glueCase cases ++ term value
    faceWords face = "face" : counted (\(left, right) -> term left ++ term right) face
    glueCase (GlueCase face ty equivalence) = "glue_case" : faceWords face ++ term ty ++ term equivalence

literalWords :: HostLiteral -> [String]
literalWords = \case
  TextValue text -> "text" : counted (pure . show . ord) text
  NaturalValue value -> ["natural", show value]
  IntegerValue value
    | value >= 0 -> ["nonnegative", show value]
    | otherwise -> ["next_negative", show (negate value - 1)]
  FloatBits bits -> ["float", show bits]
  UnicodeValue value -> ["unicode", show (ord value)]
