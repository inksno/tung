-- | the reader of the lines that `Tung.Core.Outline` writeth: every word
-- standeth before its inputs, and a count before what it counteth. what is
-- read is unchecked, so that `Tung.Core.Replay` may be tried on wrong core.
--
-- the lines name each definition by a number. a `known_…` line giveth the
-- number of one that the kernel knoweth by name; a recursor and a nested
-- target take the names their family's declaration maketh, and any other is
-- named by its number alone.
module Tung.Core.Read (Core (..), readCore, readWords, untilEnd, levelRead, constraintRead) where

import Control.Monad (replicateM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..))
import Data.Char (chr, isDigit)
import Data.List (stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Tung.Core.Literal (literalType)
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..), inductionSymbol)

-- a file's definitions, and each one's number there.
data Core = Core
  { coreGlobals :: Globals,
    coreNumbers :: Map.Map SymbolId Int
  }

type Reading = StateT [String] (Either String)

readWords :: Reading a -> [String] -> Either String a
readWords reading written =
  runStateT reading written >>= \case
    (value, []) -> Right value
    (_, word : _) -> Left ("a word too many: " ++ word)

wrong :: String -> Reading a
wrong = lift . Left

nextWord :: Reading String
nextWord = StateT \case
  word : rest -> Right (word, rest)
  [] -> Left "a line endeth too soon"

natural :: Reading Integer
natural =
  nextWord >>= \word ->
    if not (null word) && all isDigit word then pure (read word) else wrong ("not a number: " ++ word)

number :: Reading Int
number =
  natural >>= \value ->
    if value <= fromIntegral (maxBound :: Int) then pure (fromInteger value) else wrong "a number is too large"

-- as many as fill the line.
untilEnd :: Reading a -> Reading [a]
untilEnd reading = StateT \case
  [] -> Right ([], [])
  written -> runStateT ((:) <$> reading <*> untilEnd reading) written

counted :: Reading a -> Reading [a]
counted reading = number >>= (`replicateM` reading)

expected :: String -> Reading ()
expected wanted = nextWord >>= \word -> if word == wanted then pure () else wrong ("wanted " ++ wanted ++ ", not " ++ word)

levelRead :: Reading Level
levelRead =
  nextWord >>= \case
    "zero" -> pure LZero
    "parameter" -> LParam <$> number
    "hole" -> LMeta <$> number
    "next" -> LSucc <$> levelRead
    "max" -> LMax <$> levelRead <*> levelRead
    word -> wrong ("no level: " ++ word)

constraintRead :: Reading Constraint
constraintRead =
  nextWord >>= \case
    "equal" -> LevelEqual <$> levelRead <*> levelRead
    "below" -> LevelBelow <$> levelRead <*> levelRead
    word -> wrong ("no constraint: " ++ word)

-- every `known_…` name must be one of those given.
readCore :: [(String, SymbolId)] -> String -> Either String Core
readCore names text = do
  known <- Map.fromList . concat <$> traverse knownLine written
  definitions <- concat <$> traverse definitionLine written
  let renamed = names' known (Map.fromList definitions)
      rename symbol = Map.findWithDefault symbol symbol renamed
      entries = [(rename (numbered index), mapDefinitionSymbols rename definition) | (index, definition) <- definitions]
      globals = Map.fromList entries
  if Map.size globals == length definitions
    then pure (Core globals (Map.fromList [(rename (numbered index), index) | (index, _) <- definitions]))
    else Left "two definitions have one name"
  where
    written = map words (lines text)
    knownLine = \case
      [key, index]
        | Just name <- stripPrefix "known_" key -> do
            symbol <- maybe (Left ("no known definition: " ++ name)) Right (lookup name names)
            target <- readWords number [index]
            pure [(target, symbol)]
      _ -> pure []
    definitionLine = \case
      "definition" : rest -> pure <$> readWords ((,) <$> number <*> definitionRead) rest
      _ -> pure []

-- what each numbered name standeth for.
names' :: Map.Map Int SymbolId -> Map.Map Int Definition -> Map.Map SymbolId SymbolId
names' known definitions = Map.fromList (concatMap named (Map.toList definitions))
  where
    own symbol = fromMaybe symbol (Map.lookup symbol families)
    families =
      Map.fromList
        ( [(numbered index, symbol) | (index, symbol) <- Map.toList known]
            ++ concat [targets info | Definition {definitionBody = TypeConstructor info} <- Map.elems definitions]
        )
    -- a group's nested targets follow its families, in the order that
    -- specialising maketh them, and are named after its first family.
    targets InductiveInfo {inductiveFamilies} = case inductiveFamilies of
      first : _ ->
        let SymbolId owner root = Map.findWithDefault first first (Map.fromList [(numbered index, symbol) | (index, symbol) <- Map.toList known])
            nested = [family | family <- inductiveFamilies, isTarget family]
         in [(family, SymbolId owner ("#nested_" ++ root ++ "_" ++ show position)) | (position, family) <- zip [0 :: Int ..] nested]
      [] -> []
    isTarget family = or [numbered index == family | (index, Definition {definitionBody = EliminationTarget {}}) <- Map.toList definitions]
    named (index, Definition {definitionBody}) = case definitionBody of
      Eliminator family -> [(numbered index, inductionSymbol (own family))]
      _ -> [(numbered index, own (numbered index))]

numbered :: Int -> SymbolId
numbered = SymbolId RootModule . show

symbolRead :: Reading SymbolId
symbolRead = numbered <$> number

definitionRead :: Reading Definition
definitionRead = Definition <$> number <*> counted constraintRead <*> termRead <*> bodyRead

bodyRead :: Reading DefinitionBody
bodyRead =
  nextWord >>= \case
    "transparent" -> Transparent <$> termRead
    "family" -> TypeConstructor <$> metadataRead
    "target" -> EliminationTarget <$> metadataRead <*> termRead
    "constructor" -> DataConstructor <$> symbolRead <*> number
    "eliminator" -> Eliminator <$> symbolRead
    "host" -> Host <$> nextWord <*> optionalSymbol
    "assumption" -> pure Assumption
    "fixpoint" -> Fixpoint <$> number <*> termRead
    word -> wrong ("no definition: " ++ word)

optionalSymbol :: Reading (Maybe SymbolId)
optionalSymbol = StateT \case
  "without" : rest -> Right (Nothing, rest)
  written -> runStateT (Just <$> symbolRead) written

metadataRead :: Reading InductiveInfo
metadataRead = expected "metadata" *> (InductiveInfo <$> counted symbolRead <*> number <*> number <*> counted plicityRead <*> counted constructorRead <*> counted termRead)
  where
    constructorRead = expected "made" *> ((,) <$> symbolRead <*> counted fieldRead)
    fieldRead = expected "input" *> ((\plicity recursive ty -> (plicity, ty, recursive)) <$> plicityRead <*> optionalSymbol <*> termRead)

plicityRead :: Reading Plicity
plicityRead =
  nextWord >>= \case
    "explicit" -> pure Explicit
    "implicit" -> pure Implicit
    "searched" -> pure Searched
    word -> wrong ("no plicity: " ++ word)

termRead :: Reading Term
termRead =
  nextWord >>= \case
    "local" -> Local <$> number
    "global" -> Global <$> symbolRead <*> counted levelRead
    "sort" -> Sort <$> levelRead
    "pi" -> Pi <$> plicityRead <*> termRead <*> termRead
    "lambda" -> Lambda <$> plicityRead <*> termRead <*> termRead
    "apply" -> Apply <$> plicityRead <*> termRead <*> termRead
    "let" -> Let <$> termRead <*> termRead <*> termRead
    "meta" -> Meta <$> number <*> counted termRead
    "field" -> Field <$> number <*> termRead
    "interval" -> pure Interval
    "interval_zero" -> pure IntervalZero
    "interval_one" -> pure IntervalOne
    "path" -> Path <$> termRead <*> termRead <*> termRead
    "path_lambda" -> PathLambda <$> termRead
    "path_apply" -> PathApply <$> termRead <*> termRead <*> termRead <*> termRead
    "coerce" -> Coerce <$> termRead <*> termRead <*> termRead <*> termRead
    "carry" -> Carry <$> termRead <*> termRead <*> termRead <*> termRead
    "compose" -> Compose <$> termRead <*> termRead <*> termRead <*> counted ((,) <$> faceRead <*> termRead) <*> termRead
    "glue" -> Glue <$> termRead <*> counted glueCaseRead
    "glue_in" -> GlueIn <$> termRead <*> counted ((,) <$> glueCaseRead <*> termRead) <*> termRead
    "unglue" -> Unglue <$> termRead <*> counted glueCaseRead <*> termRead
    "text" -> literal . TextValue <$> counted character
    "natural" -> literal . NaturalValue . fromInteger <$> natural
    "nonnegative" -> literal . IntegerValue <$> natural
    "next_negative" -> literal . IntegerValue . negate . (+ 1) <$> natural
    "float" -> literal . FloatBits . fromInteger <$> natural
    "unicode" -> literal . UnicodeValue <$> character
    word -> wrong ("no term: " ++ word)
  where
    literal value = Literal (literalType value) value
    character = number >>= \code -> if code <= 0x10ffff then pure (chr code) else wrong "no character"
    faceRead = expected "face" *> counted ((,) <$> termRead <*> termRead)
    glueCaseRead = expected "glue_case" *> (GlueCase <$> faceRead <*> termRead <*> termRead)
