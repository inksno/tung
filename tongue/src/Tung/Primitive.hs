{-# LANGUAGE GADTs #-}

-- | the one host catalogue for the checker and runtime boundary: every host key,
-- signature, constructor identity, and pure operation. `Tung.Core.Host`
-- checketh each `foreign` binding against it, and normalisation and the runner
-- share `pureOperation` over `HostValue`.
--
-- a pure binding paireth a native function with private typed codecs, so one
-- entry deriveth its signature and its erased applicator and GHC checketh
-- native types; nominal schemas are still validated when keys are bound.
-- polymorphic effect signatures stay separate. a host data type's identity is
-- its library path and name, with no shape matching or built-in bizen.
--
-- it also listeth the built-in spellings: the primitive types with `𝕀` and
-- `path`, the cubical operations, and those of them that are syntax rather
-- than globals (`𝕀`, `compose`, `glue`, `englue`, `unglue`). `--language-
-- metadata` giveth the editor the first two lists, and the source snapshot
-- offereth each unshadowed one as a `<primitive>` name.
module Tung.Primitive
  ( HostBinding (..),
    HostSignature (..),
    HostType (..),
    HostDataSchema (..),
    hostBindings,
    hostDataSchemas,
    hostArity,
    literalTypeNames,
    primitiveTypeNames,
    opaqueTypeFamilyNames,
    builtInTypeNames,
    builtInFunctionNames,
    syntaxBuiltInNames,
    hostTypeId,
    onlyConstructorId,
    yeaConstructorId,
    nayConstructorId,
    emptyConstructorId,
    consConstructorId,
    noneConstructorId,
    someConstructorId,
    productConstructorId,
    processResultConstructorId,
    requestConstructorId,
    responseConstructorId,
    tableConstructorId,
    leftConstructorId,
    rightConstructorId,
    findForeignBinding,
    HostValue (..),
    hostConstructor,
    hostConstructorIds,
    pureOperation,
    naturalSource,
    naturalId,
    naturalZeroId,
    naturalSuccessorId,
    equivalenceId,
    equivalenceConstructorId,
    coerceEquivalenceId,
    integerPositiveId,
    integerNegativeId,
    listName,
    oneName,
  )
where

import Data.Char (ord)
import Data.List (find)
import Data.Map.Strict qualified as Map
import GHC.TypeLits (Natural)
import Text.Read (readMaybe)
import Tung.Identity (ModuleId (..), SymbolId (..), importNamespace, recordConstructorName)
import Tung.Token (unicodeScalar)

-- host types are first order, except that an argument may be a function.
data HostType
  = HostVar String
  | HostCon String
  | HostApp String [HostType]
  | HostArrow [HostType] HostType
  deriving (Eq, Show)

data HostSignature = HostSignature
  { hostVariables :: [String],
    hostArguments :: [HostType],
    hostResult :: HostType
  }
  deriving (Eq, Show)

-- every host operation is reached through an annotated `foreign` let.
data HostBinding = HostBinding
  { hostName :: String,
    hostSignature :: HostSignature
  }
  deriving (Eq, Show)

-- a host data type is the `type` of this name declared in this library file;
-- the runtime readeth its constructors by identity.
data HostData = HostData
  { hostDataSource :: FilePath,
    hostDataName :: String
  }

-- nominal data declarations used by host operations have a fixed constructor
-- ABI. signatures reuse the same type language as the operation catalogue.
data HostDataSchema = HostDataSchema
  { hostDataType :: String,
    hostDataParameters :: [String],
    hostDataConstructors :: [(SymbolId, HostSignature)]
  }
  deriving (Eq, Show)

naturalData, oneData, twoData, listData, optionData, productData, sumData, tableData :: HostData
naturalData = HostData "number/natural.tung" "ℕ"
oneData = HostData "finite/one.tung" "𝟙"
twoData = HostData "finite/two.tung" "𝟚"
listData = HostData "collection/list.tung" "list"
optionData = HostData "type/option.tung" "option"
productData = HostData "logic/and.tung" "∧"
-- a fallible host effect returneth `string ∨ A`: an error message or a result.
sumData = HostData "logic/or.tung" "∨"
tableData = HostData "collection/table.tung" "table"

processResultData, requestData, responseData :: HostData
processResultData = HostData "process/outcome.tung" "process_outcome"
requestData = HostData "web/request.tung" "request"
responseData = HostData "web/response.tung" "response"

-- a bundle's fields, in the order the runtime buildeth and readeth them.
processResultFields, requestFields, responseFields :: [(String, HostType)]
processResultFields = [("status", integerType), ("output", textType), ("errors", textType)]
requestFields = [("method", textType), ("target", textType), ("headers", headersType), ("body", textType)]
responseFields = [("status", naturalType), ("headers", headersType), ("body", textType)]

headersType :: HostType
headersType = HostApp (canonicalDataTypeName tableData) [textType, textType]

fieldsConstructor :: HostData -> [(String, HostType)] -> String
fieldsConstructor HostData {hostDataName} = recordConstructorName hostDataName . map fst

hostData :: [HostData]
hostData = [naturalData, oneData, twoData, listData, optionData, productData, sumData, tableData, processResultData, requestData, responseData]

hostDataSchemas :: [HostDataSchema]
hostDataSchemas =
  [ schema naturalData [] [("zero", []), ("next", [naturalType])],
    schema oneData [] [("only", [])],
    schema twoData [] [("yea", []), ("nay", [])],
    schema optionData ["a"] [("none", []), ("some", [a])],
    schema listData ["a"] [("∅", []), ("‥", [a, listType a])],
    schema productData ["a", "b"] [("⸴", [a, b])],
    schema sumData ["a", "b"] [("inject₀", [a]), ("inject₁", [b])],
    schema tableData ["a", "b"] [("from_list", [listType (HostApp productName [a, b])])],
    record processResultData processResultFields,
    record requestData requestFields,
    record responseData responseFields
  ]
  where
    a = HostVar "a"
    b = HostVar "b"
    record dataType fields = schema dataType [] [(fieldsConstructor dataType fields, map snd fields)]
    schema dataType variables constructors =
      let name = canonicalDataTypeName dataType
          result = if null variables then HostCon name else HostApp name (map HostVar variables)
       in HostDataSchema name variables [(constructorId dataType constructor, HostSignature variables fields result) | (constructor, fields) <- constructors]

-- native types and type operators are available before library loading.
-- opaque unary families have no constructors or eliminators. their values
-- carry runtime resources, so an ordinary data schema cannot represent them.
opaqueTypeFamilyNames :: [String]
opaqueTypeFamilyNames = ["effect", "task"]

literalTypeNames :: [String]
literalTypeNames = ["ℤ", "float", "unicode", "string"]

primitiveTypeNames :: [String]
primitiveTypeNames = literalTypeNames ++ opaqueTypeFamilyNames

-- built-in spellings known to source checking and the editor: primitive types,
-- the interval, path, equivalence, and glue types, and cubical operations.
builtInTypeNames :: [String]
builtInTypeNames = primitiveTypeNames ++ ["𝕀", "path", "≃", "glue"]

builtInFunctionNames :: [String]
builtInFunctionNames = ["coerce", "transport", "compose", "equivalent", "coerce_≃", "englue", "unglue"]

-- built-ins that have no global definition, as `𝕀` liveth in no universe
-- and `compose`, `fill`, `glue`, and `englue` take face systems.
syntaxBuiltInNames :: [String]
syntaxBuiltInNames = ["𝕀", "compose", "glue", "englue", "unglue"]

hostTypeId :: String -> Maybe SymbolId
hostTypeId name = dataTypeId <$> find matches hostData
  where
    matches dataType = name == hostDataName dataType || name == canonicalDataTypeName dataType

-- `≃` and its one constructor, whose fields are a function and the
-- contractible fibres that glue types compute with.
equivalenceId, equivalenceConstructorId, coerceEquivalenceId :: SymbolId
equivalenceId = SymbolId PrimitiveModule "≃"
equivalenceConstructorId = SymbolId PrimitiveModule "equivalent"
-- coercion along a line between two points, as an equivalence.
coerceEquivalenceId = SymbolId PrimitiveModule "coerce_≃"

-- `ℕ` is declared in the library as any other type. literals need it before
-- any module is loaded, so `Tung.Core.Host` defineth it beforehand, and the
-- declaration must agree. a literal is a compact chain of its constructors.
naturalSource :: FilePath
naturalSource = hostDataSource naturalData

naturalId, naturalZeroId, naturalSuccessorId :: SymbolId
naturalId = dataTypeId naturalData
naturalZeroId = constructorId naturalData "zero"
naturalSuccessorId = constructorId naturalData "next"

-- `ℤ` is structural in the same way: `n nonnegative` is `n` and
-- `n next_negative` is `-(n + 1)`, so each integer hath one form.
integerPositiveId, integerNegativeId :: SymbolId
integerPositiveId = SymbolId PrimitiveModule "nonnegative"
integerNegativeId = SymbolId PrimitiveModule "next_negative"

onlyConstructorId, yeaConstructorId, nayConstructorId :: SymbolId
onlyConstructorId = constructorId oneData "only"
yeaConstructorId = constructorId twoData "yea"
nayConstructorId = constructorId twoData "nay"

emptyConstructorId, consConstructorId :: SymbolId
emptyConstructorId = constructorId listData "∅"
consConstructorId = constructorId listData "‥"

noneConstructorId, someConstructorId :: SymbolId
noneConstructorId = constructorId optionData "none"
someConstructorId = constructorId optionData "some"

productConstructorId :: SymbolId
productConstructorId = constructorId productData "⸴"

leftConstructorId, rightConstructorId :: SymbolId
leftConstructorId = constructorId sumData "inject₀"
rightConstructorId = constructorId sumData "inject₁"

processResultConstructorId, requestConstructorId, responseConstructorId, tableConstructorId :: SymbolId
processResultConstructorId = constructorId processResultData (fieldsConstructor processResultData processResultFields)
requestConstructorId = constructorId requestData (fieldsConstructor requestData requestFields)
responseConstructorId = constructorId responseData (fieldsConstructor responseData responseFields)
tableConstructorId = constructorId tableData "from_list"

-- catalogue names of the host data types.
listName, optionName, productName, oneName, twoName :: String
listName = canonicalDataTypeName listData
optionName = canonicalDataTypeName optionData
productName = canonicalDataTypeName productData
oneName = canonicalDataTypeName oneData
twoName = canonicalDataTypeName twoData

naturalType, integerType, floatType, textType, oneType :: HostType
naturalType = HostCon (canonicalDataTypeName naturalData)
integerType = HostCon "ℤ"
floatType = HostCon "float"
textType = HostCon "string"
oneType = HostCon oneName

listType, optionType :: HostType -> HostType
listType value = HostApp listName [value]
optionType value = HostApp optionName [value]

canonicalDataTypeName :: HostData -> String
canonicalDataTypeName HostData {hostDataSource, hostDataName} = importNamespace hostDataSource ++ "~" ++ hostDataName

constructorId :: HostData -> String -> SymbolId
constructorId HostData {hostDataSource} = SymbolId (SourceModule hostDataSource)

dataTypeId :: HostData -> SymbolId
dataTypeId HostData {hostDataSource, hostDataName} = SymbolId (SourceModule hostDataSource) hostDataName

hostArity :: HostBinding -> Int
hostArity = length . hostArguments . hostSignature

findForeignBinding :: String -> Maybe HostBinding
findForeignBinding key = Map.lookup key foreignBindings

foreignBindings :: Map.Map String HostBinding
foreignBindings = Map.fromList [(hostName binding, binding) | binding <- hostBindings]

hostBindings :: [HostBinding]
hostBindings =
  map fst pureBindings
    ++ [
         -- effects: actions that only the runner performeth.
         effect "effect_unit" ["a"] [variable "a"] (action (variable "a")),
         effect "effect_bind" ["a", "b"] [action (variable "a"), HostArrow [variable "a"] (action (variable "b"))] (action (variable "b")),
         effect "write" [] [textType] (action oneType),
         effect "read" [] [] (action (optionType textType)),
         effect "random" [] [] (action floatType),
         effect "unix_time" [] [] (action integerType),
         effect "sleep" [] [naturalType] (action oneType),
         effect "fork" ["a"] [action (variable "a")] (action (task (variable "a"))),
         effect "wait" ["a"] [task (variable "a")] (action (optionType (variable "a"))),
         effect "wait_for" ["a"] [task (variable "a"), naturalType] (action (optionType (variable "a"))),
         effect "cancel" ["a"] [task (variable "a")] (action oneType),
         effect "read_file" [] [textType] (action (outcome textType)),
         effect "write_file" [] [textType, textType] (action (outcome oneType)),
         effect "append_file" [] [textType, textType] (action (outcome oneType)),
         effect "arguments" [] [] (action (listType textType)),
         effect "environment" [] [textType] (action (optionType textType)),
         effect "exit" ["a"] [naturalType] (action (variable "a")),
         effect "run_process" [] [textType, listType textType] (action (outcome (HostCon (canonicalDataTypeName processResultData)))),
         effect "serve" [] [naturalType, HostArrow [HostCon (canonicalDataTypeName requestData)] (action (HostCon (canonicalDataTypeName responseData)))] (action textType)
       ]
  where
    variable = HostVar
    action value = HostApp "effect" [value]
    task value = HostApp "task" [value]
    outcome value = HostApp (canonicalDataTypeName sumData) [textType, value]
    effect name variables arguments result = HostBinding name (HostSignature variables arguments result)

-- a value crosseth the host boundary in this shape. each runtime convertth its
-- own representation, so pure operations have one meaning everywhere.
data HostValue
  = HostNatural Natural
  | HostInteger Integer
  | HostFloat Double
  | HostUnicode Char
  | HostText String
  | HostTruth Bool
  | HostOption (Maybe HostValue)
  | HostPair HostValue HostValue
  | HostList [HostValue]
  deriving (Eq, Show)

hostConstructor :: HostValue -> Maybe (SymbolId, [HostValue])
hostConstructor = \case
  HostTruth truth -> Just (if truth then yeaConstructorId else nayConstructorId, [])
  HostOption Nothing -> Just (noneConstructorId, [])
  HostOption (Just value) -> Just (someConstructorId, [value])
  HostPair first second -> Just (productConstructorId, [first, second])
  HostList [] -> Just (emptyConstructorId, [])
  HostList (first : rest) -> Just (consConstructorId, [first, HostList rest])
  _ -> Nothing

-- the constructors that the host buildeth. loaded definitions share these very
-- identities, so choosing a case by one compareth no name.
hostConstructorIds :: [SymbolId]
hostConstructorIds = [onlyConstructorId, yeaConstructorId, nayConstructorId, emptyConstructorId, consConstructorId, noneConstructorId, someConstructorId, productConstructorId, leftConstructorId, rightConstructorId]

-- the total pure operations of the catalogue. a partial result is an option:
-- division by zero, a negative natural, a non-scalar code point, an infinite
-- floor, or unreadable text yieldeth none. integer division is euclidean.
-- normalisation asketh for each host head it meeteth, so the catalogue is
-- looked up by key rather than searched, and one lookup giveth the binding
-- with its operation.
pureOperation :: String -> Maybe (HostBinding, [HostValue] -> Maybe HostValue)
pureOperation key = Map.lookup key pureOperations

pureOperations :: Map.Map String (HostBinding, [HostValue] -> Maybe HostValue)
pureOperations = Map.fromList [(hostName binding, entry) | entry@(binding, _) <- pureBindings]

-- codecs are private trusted ABI mappings. the binding GADT coupleth each
-- native function to its input and result codecs; one entry deriveth both
-- the checker signature and the adapter used by normalisation and execution.
data Codec a = Codec
  { codecType :: HostType,
    encodeHost :: a -> HostValue,
    decodeHost :: HostValue -> Maybe a
  }

data PureBinding where
  UnaryBinding :: String -> Codec a -> Codec b -> (a -> b) -> PureBinding
  BinaryBinding :: String -> Codec a -> Codec b -> Codec c -> (a -> b -> c) -> PureBinding

eraseBinding :: PureBinding -> (HostBinding, [HostValue] -> Maybe HostValue)
eraseBinding = \case
  UnaryBinding name argument result function ->
    ( HostBinding name (HostSignature [] [codecType argument] (codecType result)),
      \case [value] -> encodeHost result . function <$> decodeHost argument value; _ -> Nothing
    )
  BinaryBinding name left right result function ->
    ( HostBinding name (HostSignature [] [codecType left, codecType right] (codecType result)),
      \case [a, b] -> encodeHost result <$> (function <$> decodeHost left a <*> decodeHost right b); _ -> Nothing
    )

natural :: Codec Natural
natural = Codec naturalType HostNatural \case HostNatural value -> Just value; _ -> Nothing

integer :: Codec Integer
integer = Codec integerType HostInteger \case HostInteger value -> Just value; _ -> Nothing

float :: Codec Double
float = Codec floatType HostFloat \case HostFloat value -> Just value; _ -> Nothing

unicode :: Codec Char
unicode = Codec (HostCon "unicode") HostUnicode \case HostUnicode value -> Just value; _ -> Nothing

text :: Codec String
text = Codec textType HostText \case HostText value -> Just value; _ -> Nothing

truth :: Codec Bool
truth = Codec (HostCon twoName) HostTruth \case HostTruth value -> Just value; _ -> Nothing

optionCodec :: Codec a -> Codec (Maybe a)
optionCodec inner = Codec (optionType (codecType inner)) (HostOption . fmap (encodeHost inner)) \case
  HostOption value -> traverse (decodeHost inner) value
  _ -> Nothing

-- producing the pair constructor needeth neither numeric payload yet.
pairCodec :: Codec a -> Codec b -> Codec (a, b)
pairCodec left right = Codec (HostApp productName [codecType left, codecType right]) (\ ~(a, b) -> HostPair (encodeHost left a) (encodeHost right b)) \case
  HostPair a b -> (,) <$> decodeHost left a <*> decodeHost right b
  _ -> Nothing

listCodec :: Codec a -> Codec [a]
listCodec inner = Codec (listType (codecType inner)) (HostList . map (encodeHost inner)) \case
  HostList values -> traverse (decodeHost inner) values
  _ -> Nothing

pureBindings :: [(HostBinding, [HostValue] -> Maybe HostValue)]
pureBindings =
  map
    eraseBinding
    [ UnaryBinding "natural_to_integer" natural integer toInteger,
      UnaryBinding "integer_to_natural" integer (optionCodec natural) \a -> if a >= 0 then Just (fromInteger a) else Nothing,
      BinaryBinding "add_integer" integer integer integer (+),
      BinaryBinding "subtract_integer" integer integer integer (-),
      UnaryBinding "negate_integer" integer integer negate,
      BinaryBinding "subtract_natural" natural natural natural \a b -> if b > a then 0 else a - b,
      BinaryBinding "multiply_integer" integer integer integer (*),
      BinaryBinding "divide_remainder_integer" integer integer (pairCodec integer integer) \a b -> if b == 0 then (0, a) else euclidean a b,
      BinaryBinding "add_float" float float float (+),
      BinaryBinding "subtract_float" float float float (-),
      BinaryBinding "multiply_float" float float float (*),
      BinaryBinding "divide_float" float float float (/),
      UnaryBinding "sine_float" float float sin,
      -- the angle of the point (real, imaginary), in [0, 2π).
      BinaryBinding "arctan_float" float float float \real imaginary -> let angle = atan2 imaginary real in if angle < 0 then angle + 2 * pi else angle,
      UnaryBinding "exponent_float" float float exp,
      UnaryBinding "logarithm_float" float float log,
      UnaryBinding "⌊" float (optionCodec integer) \a -> if isNaN a || isInfinite a then Nothing else Just (floor a),
      BinaryBinding "equal_integer" integer integer truth (==),
      UnaryBinding "integer_to_string" integer text show,
      UnaryBinding "float_to_string" float text show,
      UnaryBinding "unicode_to_natural" unicode natural (fromIntegral . ord),
      UnaryBinding "natural_to_unicode" natural (optionCodec unicode) (unicodeScalar . toInteger),
      UnaryBinding "behead_string" text (optionCodec (pairCodec unicode text)) \case first : rest -> Just (first, rest); [] -> Nothing,
      UnaryBinding "string_to_list" text (listCodec unicode) id,
      UnaryBinding "list_to_string" (listCodec unicode) text id,
      BinaryBinding "join_string" text text text (++),
      BinaryBinding "equal_string" text text truth (==),
      BinaryBinding "equal_unicode" unicode unicode truth (==),
      BinaryBinding "at_most_string" text text truth (<=),
      BinaryBinding "at_most_unicode" unicode unicode truth (<=),
      BinaryBinding "at_most_integer" integer integer truth (<=),
      BinaryBinding "equal_float" float float truth (==),
      BinaryBinding "at_most_float" float float truth (<=),
      UnaryBinding "string_to_float" text (optionCodec float) readMaybe,
      BinaryBinding "equal_natural" natural natural truth (==),
      BinaryBinding "at_most_natural" natural natural truth (<=),
      BinaryBinding "add_natural" natural natural natural (+),
      BinaryBinding "multiply_natural" natural natural natural (*),
      BinaryBinding "divide_remainder_natural" natural natural (pairCodec natural natural) \a b -> if b == 0 then (0, a) else (a `div` b, a `mod` b),
      UnaryBinding "natural_to_string" natural text show
    ]
  where
    -- the remainder is never negative.
    euclidean a b =
      let (quotient, remainder) = a `divMod` b
       in if remainder < 0 then (quotient + 1, remainder - b) else (quotient, remainder)
