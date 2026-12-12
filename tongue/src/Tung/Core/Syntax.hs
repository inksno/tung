-- | explicit dependent terms. local variables use de bruijn indices; universe
-- parameters and inference holes are distinct from term variables.
module Tung.Core.Syntax
  ( Level (..),
    Constraint (..),
    Plicity (..),
    Term (..),
    HostLiteral (..),
    Definition (..),
    DefinitionBody (..),
    InductiveInfo (..),
    inductiveInfo,
    inductiveMethods,
    eliminatorCounts,
    constructorInfo,
    constructorRule,
    etaFamily,
    etaConstructorFields,
    Globals,
    children,
    subterms,
    mapChildren,
    mapDefinitionSymbols,
    traverseScoped,
    traverseLevelAtoms,
    mapLevelAtoms,
    traverseConstraint,
    mapConstraint,
    validLevel,
    mapLevels,
    instantiateLevel,
    instantiateLevels,
    instantiateCheckedLevels,
    termLevels,
    constraintLevels,
    eraseGlobalLevels,
    sameUpToLevels,
    abstractTerms,
    freeIndices,
    termReferences,
    termHoles,
    returnsSort,
    termTelescope,
    termSpine,
    applyArguments,
    shiftTerm,
  )
where

import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
import Data.List (findIndex)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Sequence qualified as Seq
import GHC.Generics (Generic)
import Tung.Core.Literal (HostLiteral (..))
import Tung.Identity (SymbolId)

data Level
  = LZero
  | LParam Int
  | LMeta Int
  | LSucc Level
  | LMax Level Level
  deriving stock (Eq, Ord, Show)

data Constraint = LevelEqual Level Level | LevelBelow Level Level
  deriving stock (Eq, Ord, Show, Generic)

data Plicity = Explicit | Implicit
  deriving stock (Eq, Ord, Show)

-- both types and values use this syntax. binder names are absent from identity.
-- term metas are temporary elaboration syntax; the kernel rejecteth every one.
data Term
  = Local Int
  | Global SymbolId [Level]
  | Sort Level
  | Pi Plicity Term Term
  | Lambda Plicity Term Term
  | Apply Plicity Term Term
  | Let Term Term Term
  | Meta Int [Term]
  | -- a literal nameth the host value type it inhabiteth. host value types
    -- have no universe parameters.
    Literal SymbolId HostLiteral
  | -- closed records. field names are distinct and sorted, so field order
    -- in source never affecteth identity.
    RecordType [(String, Term)]
  | Record [(String, Term)]
  | Project Term String
  | -- the field at an index of a value of a one-constructor family without
    -- indices, counting implicit fields, as lean's primitive projections.
    Field Int Term
  deriving stock (Eq, Show)

data Definition = Definition
  { definitionUniverses :: Int,
    definitionConstraints :: [Constraint],
    definitionType :: Term,
    definitionBody :: DefinitionBody
  }
  deriving stock (Eq, Show, Generic)

-- primitive constants are introduced together by checked inductive declarations.
-- constructor field types are scoped over parameters and preceding fields.
data DefinitionBody
  = Transparent Term
  | TypeConstructor InductiveInfo
  | -- a private nested-induction target. its checked alias body retaineth
    -- the ordinary container type; metadata giveth its specialised recursor.
    EliminationTarget InductiveInfo Term
  | DataConstructor SymbolId Int
  | Eliminator SymbolId
  | -- a trusted host constant, bound to a catalogue key. a pure operation
    -- reduceth on literal inputs. on other inputs it unfoldeth its model, a
    -- checked tung definition of the same type, when it hath one; any other
    -- host constant is opaque.
    Host String (Maybe SymbolId)
  | -- an `axiom` assumption: a constant with a checked type and no body.
    Assumption
  | -- a `fast` declaration with its inputs before the effect, whose body may
    -- name it. conversion never unfoldeth it; the runner doth.
    Fixpoint Int Term
  deriving stock (Eq, Show, Generic)

-- group order fixeth the shared recursor prefix; constructors remain per-family.
-- a recursive field endeth in any group member, directly or after function inputs.
data InductiveInfo = InductiveInfo
  { inductiveFamilies :: [SymbolId],
    inductiveParameterCount :: Int,
    inductiveConstructorParameterCount :: Int,
    inductiveIndexPlicities :: [Plicity],
    inductiveConstructorInfo :: [(SymbolId, [(Plicity, Term, Maybe SymbolId)])],
    -- each checked rule is scoped over the common recursor prefix followed
    -- by its constructor's fields. both evaluators execute these terms.
    inductiveRules :: [Term]
  }
  deriving stock (Eq, Show, Generic)

type Globals = Map.Map SymbolId Definition

-- every recursor in a mutual group taketh the same ordered method prefix.
inductiveInfo :: Globals -> SymbolId -> Either String InductiveInfo
inductiveInfo globals family = case definitionBody <$> Map.lookup family globals of
  Just (TypeConstructor info) -> pure info
  Just (EliminationTarget info _) -> pure info
  _ -> Left "missing inductive group member"

inductiveMethods :: Globals -> InductiveInfo -> Either String [(SymbolId, [(Plicity, Term, Maybe SymbolId)])]
inductiveMethods _ InductiveInfo {inductiveFamilies = [_], inductiveConstructorInfo} = pure inductiveConstructorInfo
inductiveMethods globals info = concat <$> traverse methods (inductiveFamilies info)
  where
    methods = fmap inductiveConstructorInfo . inductiveInfo globals

-- the inductive metadata, shared prefix length, and total eliminator arity.
eliminatorCounts :: Globals -> SymbolId -> Either String (InductiveInfo, Int, Int)
eliminatorCounts globals family = do
  info@InductiveInfo {..} <- inductiveInfo globals family
  methods <- inductiveMethods globals info
  let prefixCount = inductiveParameterCount + length inductiveFamilies + length methods
  pure (info, prefixCount, prefixCount + length inductiveIndexPlicities + 1)

-- a constructor's uniform parameter count and field metadata.
constructorInfo :: Globals -> SymbolId -> Maybe (Int, [(Plicity, Term, Maybe SymbolId)])
constructorInfo globals constructor
  | Just Definition {definitionBody = DataConstructor owner index} <- Map.lookup constructor globals,
    Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveConstructorInfo}} <- Map.lookup owner globals,
    (selected, fields) : _ <- drop index inductiveConstructorInfo,
    selected == constructor =
      Just (inductiveParameterCount, fields)
  | otherwise = Nothing

-- the constructor's field metadata and checked computation rule in a target.
constructorRule :: Globals -> SymbolId -> InductiveInfo -> SymbolId -> Maybe ([(Plicity, Term, Maybe SymbolId)], Term)
constructorRule globals family InductiveInfo {..} constructor
  | Just Definition {definitionBody = DataConstructor owner index} <- Map.lookup constructor globals,
    Just row <- if owner == family then Just index else findIndex ((== constructor) . fst) inductiveConstructorInfo,
    row >= 0,
    ((selected, fields), rule) : _ <- drop row (zip inductiveConstructorInfo inductiveRules),
    selected == constructor =
      Just (fields, rule)
  | otherwise = Nothing

-- a family with one constructor, no indices, and no field that nameth a
-- family of its group hath η, as lean's structures: each of its values
-- equaleth its constructor applied to its fields. a recursive family is
-- excluded, since eliminating a neutral child would unfold without end.
etaFamily :: Globals -> SymbolId -> Maybe (SymbolId, Int, Int)
etaFamily globals family = case definitionBody <$> Map.lookup family globals of
  Just (TypeConstructor InductiveInfo {inductiveFamilies = [_], inductiveIndexPlicities = [], inductiveConstructorInfo = [(constructor, fields)], inductiveParameterCount})
    | all (\(_, _, recursive) -> isNothing recursive) fields -> Just (constructor, inductiveParameterCount, length fields)
  _ -> Nothing

-- the fields of a saturated constructor application of an η family.
etaConstructorFields :: Globals -> SymbolId -> [(Plicity, a)] -> Maybe [a]
etaConstructorFields globals constructor arguments
  | Just Definition {definitionBody = DataConstructor owner _} <- Map.lookup constructor globals,
    Just (_, parameters, count) <- etaFamily globals owner,
    length arguments == parameters + count =
      Just (map snd (drop parameters arguments))
  | otherwise = Nothing

mapSymbols :: (SymbolId -> SymbolId) -> Term -> Term
mapSymbols f = runIdentity . traverseScoped visit
  where
    visit _ (Global symbol levels) _ = pure (Global (f symbol) levels)
    visit _ (Literal symbol value) _ = pure (Literal (f symbol) value)
    visit _ _ descend = descend

-- metadata carrieth identities too, including recursive field annotations
-- and a host binding's structural model.
mapDefinitionSymbols :: (SymbolId -> SymbolId) -> Definition -> Definition
mapDefinitionSymbols f definition@Definition {definitionType, definitionBody} =
  definition {definitionType = mapSymbols f definitionType, definitionBody = body definitionBody}
  where
    body = \case
      Transparent term -> Transparent (mapSymbols f term)
      TypeConstructor info -> TypeConstructor (metadata info)
      EliminationTarget info term -> EliminationTarget (metadata info) (mapSymbols f term)
      DataConstructor family index -> DataConstructor (f family) index
      Eliminator family -> Eliminator (f family)
      Host key model -> Host key (f <$> model)
      Assumption -> Assumption
      Fixpoint arity term -> Fixpoint arity (mapSymbols f term)
    metadata info@InductiveInfo {inductiveFamilies, inductiveConstructorInfo, inductiveRules} =
      info
        { inductiveFamilies = map f inductiveFamilies,
          inductiveConstructorInfo = [(f symbol, [(plicity, mapSymbols f ty, f <$> recursive) | (plicity, ty, recursive) <- fields]) | (symbol, fields) <- inductiveConstructorInfo],
          inductiveRules = map (mapSymbols f) inductiveRules
        }

-- product domains retain their original scope over preceding binders.
termTelescope :: Term -> ([(Plicity, Term)], Term)
termTelescope = \case
  Pi plicity domain codomain -> let (rest, result) = termTelescope codomain in ((plicity, domain) : rest, result)
  term -> ([], term)

-- whether a term is a sort, or a product ending in one.
returnsSort :: Term -> Bool
returnsSort = \case
  Sort _ -> True
  Pi _ _ codomain -> returnsSort codomain
  _ -> False

-- application inputs stay in written order, with their original plicities.
termSpine :: Term -> (Term, [(Plicity, Term)])
termSpine = go []
  where
    go arguments (Apply plicity function argument) = go ((plicity, argument) : arguments) function
    go arguments headTerm = (headTerm, arguments)

applyArguments :: Term -> [(Plicity, Term)] -> Term
applyArguments = foldl (\function (plicity, argument) -> Apply plicity function argument)

-- free locals move past the given number of new outer binders.
shiftTerm :: Int -> Term -> Term
shiftTerm amount = runIdentity . traverseScoped move
  where
    move bound (Local index) _ | index >= bound = pure (Local (index + amount))
    move _ _ descend = descend

-- | each immediate subterm, in order, with the number of binders between it
-- and its parent. every term traversal is built from these two functions.
children :: Term -> [(Int, Term)]
children = getConst . mapChildren (\binders child -> Const [(binders, child)])

-- every node of a term in pre-order. each node is consed once onto the rest,
-- since nested appends would copy it once per enclosing node.
subterms :: Term -> [Term]
subterms term = go term []
  where
    go current rest = current : foldr (go . snd) rest (children current)

mapChildren :: (Applicative f) => (Int -> Term -> f Term) -> Term -> f Term
mapChildren f = \case
  Pi plicity domain codomain -> Pi plicity <$> f 0 domain <*> f 1 codomain
  Lambda plicity domain body -> Lambda plicity <$> f 0 domain <*> f 1 body
  Apply plicity function argument -> Apply plicity <$> f 0 function <*> f 0 argument
  Let annotation value body -> Let <$> f 0 annotation <*> f 0 value <*> f 1 body
  Meta identity arguments -> Meta identity <$> traverse (f 0) arguments
  RecordType fields -> RecordType <$> traverse (traverse (f 0)) fields
  Record fields -> Record <$> traverse (traverse (f 0)) fields
  Project record name -> (`Project` name) <$> f 0 record
  Field index value -> Field index <$> f 0 value
  term@Local {} -> pure term
  term@Global {} -> pure term
  term@Sort {} -> pure term
  term@Literal {} -> pure term

-- visit a node before its children, carrying the number of enclosing binders.
-- use the lazy default descent at most once; replacements are not revisited.
-- this walk tracketh depth but doth not validate local indices.
traverseScoped :: (Applicative f) => (Int -> Term -> f Term -> f Term) -> Term -> f Term
traverseScoped visit = go 0
  where
    go bound term = visit bound term (mapChildren (\binders -> go (bound + binders)) term)

traverseLevels :: (Applicative f) => (Level -> f Level) -> Term -> f Term
traverseLevels f = traverseScoped visit
  where
    visit _ (Global name levels) _ = Global name <$> traverse f levels
    visit _ (Sort level) _ = Sort <$> f level
    visit _ _ descend = descend

mapLevels :: (Level -> Level) -> Term -> Term
mapLevels f = runIdentity . traverseLevels (Identity . f)

traverseLevelAtoms :: (Applicative f) => (Level -> f Level) -> Level -> f Level
traverseLevelAtoms f = \case
  LSucc level -> LSucc <$> traverseLevelAtoms f level
  LMax left right -> LMax <$> traverseLevelAtoms f left <*> traverseLevelAtoms f right
  atom -> f atom

mapLevelAtoms :: (Level -> Level) -> Level -> Level
mapLevelAtoms f = runIdentity . traverseLevelAtoms (Identity . f)

traverseConstraint :: (Applicative f) => (Level -> f Level) -> Constraint -> f Constraint
traverseConstraint f = \case
  LevelEqual left right -> LevelEqual <$> f left <*> f right
  LevelBelow left right -> LevelBelow <$> f left <*> f right

mapConstraint :: (Level -> Level) -> Constraint -> Constraint
mapConstraint f = runIdentity . traverseConstraint (Identity . f)

validLevel :: Maybe Int -> Bool -> Level -> Either String ()
validLevel bound holes =
  fmap (const ()) . traverseLevelAtoms \case
    LParam index | index < 0 || maybe False (index >=) bound -> Left "unbound universe parameter"
    LMeta index | index < 0 || not holes -> Left "unresolved universe inference hole"
    atom -> Right atom

-- template holes are forbidden; supplied levels remain untouched, including
-- inference holes introduced by a caller.
-- the arguments are indexed once, so a partial application shareth them.
instantiateLevel :: [Level] -> Level -> Either String Level
instantiateLevel arguments = traverseLevelAtoms \case
  LParam index -> maybe (Left "unbound universe parameter") Right (Seq.lookup index indexed)
  LMeta _ -> Left "unresolved universe inference hole"
  LZero -> Right LZero
  atom -> Right atom
  where
    indexed = Seq.fromList arguments

instantiateLevels :: [Level] -> Term -> Either String Term
instantiateLevels arguments = traverseLevels (instantiateLevel arguments)

-- a checked definition's levels are in range and solved, so its body may be
-- instantiated lazily: evaluation walketh only the parts it reacheth, such as
-- one method of a dictionary rather than every proof beside it.
instantiateCheckedLevels :: [Level] -> Term -> Term
instantiateCheckedLevels arguments = mapLevels (mapLevelAtoms replace)
  where
    indexed = Seq.fromList arguments
    replace = \case
      LParam index | Just level <- Seq.lookup index indexed -> level
      atom -> atom

termLevels :: Term -> [Level]
termLevels = getConst . traverseLevels (\level -> Const [level])

constraintLevels :: Constraint -> [Level]
constraintLevels = getConst . traverseConstraint (\level -> Const [level])

-- search keys ignore global instantiations, but retain written sort levels.
eraseGlobalLevels :: Term -> Term
eraseGlobalLevels = runIdentity . traverseScoped erase
  where
    erase _ (Global name _) _ = pure (Global name [])
    erase _ _ descend = descend

-- equality that ignoreth global universe instantiations, as
-- 'eraseGlobalLevels' doth, without rebuilding either term.
sameUpToLevels :: Term -> Term -> Bool
sameUpToLevels left right = case (left, right) of
  (Global name _, Global other _) -> name == other
  _ -> blank left == blank right && and (zipWith (\(_, first) (_, second) -> sameUpToLevels first second) (children left) (children right))
  where
    blank = runIdentity . mapChildren (\_ _ -> Identity (Sort LZero))

-- replaceth each occurrence of the given terms, up to global universe levels,
-- with new innermost inputs, the first term outermost. the result liveth that
-- many binders deeper; the flags tell which terms occurred.
abstractTerms :: [Term] -> Term -> (Term, [Bool])
abstractTerms targets body = (abstracted, [position `elem` found | position <- [0 .. count - 1]])
  where
    count = length targets
    shifted = [map (shiftTerm (bound + count)) targets | bound <- [0 :: Int ..]]
    (found, abstracted) = traverseScoped replace (shiftTerm count body)
    replace bound term descend = case findIndex (sameUpToLevels term) (shifted !! bound) of
      Just position -> ([position], Local (bound + count - 1 - position))
      Nothing -> descend

-- the globals a term nameth, and the host types of its literals.
termReferences :: Term -> [SymbolId]
termReferences term =
  [ symbol
  | subterm <- subterms term,
    symbol <- case subterm of
      Global name _ -> [name]
      Literal name _ -> [name]
      _ -> []
  ]

-- the inference holes a term mentioneth.
termHoles :: Term -> [Int]
termHoles term = [target | Meta target _ <- subterms term]

-- free de bruijn indices, measured outside the term's own binders.
freeIndices :: Term -> [Int]
freeIndices = getConst . traverseScoped collect
  where
    collect bound (Local index) _ | index >= bound = Const [index - bound]
    collect _ _ descend = descend
