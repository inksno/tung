{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE PatternSynonyms #-}

-- | explicit dependent terms. local variables use de bruijn indices; universe
-- parameters and inference holes are distinct from term variables.
--
-- this module owneth pure core decomposition, application building, local
-- shifting, and universe traversal and substitution. `mapChildren` owneth each
-- constructor's binder increments; `traverseScoped` shareth preorder traversal
-- with a lazy default descent and doth not revisit replacements, leaving
-- local-index and error rules to callers. checking, induction, normalisation,
-- and elaboration share these; constraint solving stayeth in `Universe` and
-- semantic neutral spines in `Normalise`.
module Tung.Core.Syntax
  ( Level (..),
    Constraint (..),
    Plicity (Explicit, Implicit, Searched),
    writable,
    Term (..),
    GlueCase (..),
    traverseGlueCase,
    HostLiteral (..),
    Definition (..),
    DefinitionBody (..),
    InductiveInfo (..),
    inductiveInfo,
    inductiveMethods,
    eliminatorCounts,
    constructorInfo,
    constructorRule,
    pathEnds,
    pathDimension,
    etaFamily,
    etaInfo,
    etaConstructorFields,
    Globals,
    children,
    subterms,
    mapChildren,
    mapDefinitionSymbols,
    traverseScoped,
    raiseLevel,
    mapLevelAtoms,
    levelAtoms,
    traverseConstraint,
    mapConstraint,
    validLevel,
    mapLevels,
    instantiateLevel,
    instantiateLevels,
    instantiateCheckedLevel,
    termLevels,
    constraintLevels,
    eraseGlobalLevels,
    sameUpToLevels,
    abstractTerms,
    freeIndices,
    termReferences,
    definitionReferences,
    termHoles,
    returnsSort,
    termTelescope,
    termSpine,
    applyArguments,
    shiftTerm,
    substituteTerm,
  )
where

import Control.DeepSeq (NFData)
import Data.Foldable (toList)
import Data.Functor (void)
import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
import Data.List (findIndex)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Monoid (Endo (..))
import Data.Ord (comparing)
import Data.Sequence qualified as Seq
import Data.Set qualified as Set
import GHC.Generics (Generic)
import Tung.Core.Literal (HostLiteral (..))
import Tung.Identity (SymbolId)

data Level
  = LZero
  | LParam Int
  | LMeta Int
  | LSucc Level
  | LMax Level Level
  deriving stock (Eq, Ord, Show, Generic)
  deriving anyclass (NFData)

data Constraint = LevelEqual Level Level | LevelBelow Level Level
  deriving stock (Eq, Ord, Show, Generic)
  deriving anyclass (NFData)

-- an implicit input may be written at a call, or, as `@: class` declareth,
-- only found by search. as lean's binder information, that difference is
-- no part of identity: equality and order ignore it, and `Implicit`
-- matcheth both.
data Plicity = Explicit | Hidden Bool
  deriving stock (Show, Generic)
  deriving anyclass (NFData)

pattern Implicit :: Plicity
pattern Implicit <- Hidden _
  where
    Implicit = Hidden False

-- | `@: class`: an implicit input that no call writeth.
pattern Searched :: Plicity
pattern Searched = Hidden True

{-# COMPLETE Explicit, Implicit #-}

instance Eq Plicity where
  left == right = compare left right == EQ

instance Ord Plicity where
  compare = comparing \case
    Explicit -> False
    Implicit -> True

-- | whether a call may write this input.
writable :: Plicity -> Bool
writable = \case
  Hidden searched -> not searched
  Explicit -> True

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
  | -- the field at an index of a value of a one-constructor family without
    -- indices, counting implicit fields, as lean's primitive projections.
    Field Int Term
  | -- the interval of cartesian cubical type theory, `𝕀`, is no type: it is
    -- only the domain of a product or lambda, so an interval variable is
    -- bound by a function or a path. its points are its endpoints and its
    -- variables.
    Interval
  | IntervalZero
  | IntervalOne
  | -- a dependent path type: the family is scoped over one interval
    -- variable, then the endpoints at zero and one.
    Path Term Term Term
  | -- a path's body is scoped over one interval variable.
    PathLambda Term
  | -- a path at an interval value, with the endpoints of the path's type, so
    -- a stuck path at zero or one computeth to its endpoint. conversion
    -- ignoreth the endpoints, which typing fixeth.
    PathApply Term Term Term Term
  | -- coercion along a line of types scoped over one interval variable,
    -- from one point to another, of a value of the line at the first.
    Coerce Term Term Term Term
  | -- a formal coercion, as a coercion is written, along a line of an
    -- indexed family whose parameters stay put and whose indices move. it
    -- is a value of the family that eliminators compute on; only
    -- coercion maketh it, so it hath no source form.
    Carry Term Term Term Term
  | -- homogeneous composition in a type from one point to another. each
    -- case is a face, the equations between points that must hold, and a
    -- side scoped over the composition's interval variable; then the base,
    -- which each side at the first point equaleth on its face.
    Compose Term Term Term [([(Term, Term)], Term)] Term
  | -- a glue type: the base type, then its cases. on a case's face it is
    -- that case's type.
    Glue Term [GlueCase [(Term, Term)] Term]
  | -- a value of a glue type, written as the glue type's base and cases,
    -- each case with its value on its face, then the base value, which
    -- each case's equivalence taketh its value to.
    GlueIn Term [(GlueCase [(Term, Term)] Term, Term)] Term
  | -- a value of a glue type, written as the glue type's base and cases,
    -- taken to the base.
    Unglue Term [GlueCase [(Term, Term)] Term] Term
  deriving stock (Eq, Ord, Show, Generic)
  deriving anyclass (NFData)

-- a case of a glue type: under its face, a type and an equivalence from that
-- type to the glue type's base. a term's face is equations between interval
-- terms, and a value's is a solved face.
data GlueCase face a = GlueCase {caseFace :: face, caseType :: a, caseEquivalence :: a}
  deriving stock (Eq, Ord, Show, Generic, Functor, Foldable, Traversable)
  deriving anyclass (NFData)

-- a glue case with its face and its parts each replaced.
traverseGlueCase :: (Applicative f) => (face -> f face') -> (a -> f b) -> GlueCase face a -> f (GlueCase face' b)
traverseGlueCase onFace onPart (GlueCase face ty equivalence) = GlueCase <$> onFace face <*> onPart ty <*> onPart equivalence

data Definition = Definition
  { definitionUniverses :: Int,
    definitionConstraints :: [Constraint],
    definitionType :: Term,
    definitionBody :: DefinitionBody
  }
  deriving stock (Eq, Show, Generic)
  deriving anyclass (NFData)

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
  deriving anyclass (NFData)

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
  deriving anyclass (NFData)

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

-- a path constructor's ends: its type endeth in a path of its family rather
-- than in the family, its ends scoped over its parameters and fields.
pathEnds :: Globals -> SymbolId -> Maybe (Term, Term)
pathEnds globals constructor = case Map.lookup constructor globals of
  Just Definition {definitionType, definitionBody = DataConstructor {}}
    | Path _ left right <- snd (termTelescope definitionType) -> Just (left, right)
  _ -> Nothing

-- how many paths a constructor's type nesteth: one for a path constructor,
-- two for a square, and none for a point constructor.
pathDimension :: Globals -> SymbolId -> Int
pathDimension globals constructor = case Map.lookup constructor globals of
  Just Definition {definitionType, definitionBody = DataConstructor {}} -> go (snd (termTelescope definitionType))
  _ -> 0
  where
    go (Path line _ _) = 1 + go line
    go _ = 0

-- a family with one constructor, no indices, and no field that nameth a
-- family of its group hath η, as lean's structures: each of its values
-- equaleth its constructor applied to its fields. a recursive family is
-- excluded, since eliminating a neutral child would unfold without end.
etaFamily :: Globals -> SymbolId -> Maybe (SymbolId, Int, Int)
etaFamily globals family = case definitionBody <$> Map.lookup family globals of
  Just (TypeConstructor info) -> etaInfo info
  _ -> Nothing

-- the η shape that 'etaFamily' readeth from a family's metadata. a nested
-- target's metadata never hath one: the target shareth its group with the
-- family that nesteth it.
etaInfo :: InductiveInfo -> Maybe (SymbolId, Int, Int)
etaInfo = \case
  InductiveInfo {inductiveFamilies = [_], inductiveIndexPlicities = [], inductiveConstructorInfo = [(constructor, fields)], inductiveParameterCount}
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

-- a glued value's cases as its glue type's: each without its value.
-- free locals move past the given number of new outer binders.
shiftTerm :: Int -> Term -> Term
shiftTerm amount = runIdentity . traverseScoped move
  where
    move bound (Local index) _ | index >= bound = pure (Local (index + amount))
    move _ _ descend = descend

-- a binder's body with its innermost local replaced by a term of the scope
-- outside the binder.
substituteTerm :: Term -> Term -> Term
substituteTerm value = runIdentity . traverseScoped replace
  where
    replace bound (Local index) _
      | index == bound = pure (shiftTerm bound value)
      | index > bound = pure (Local (index - 1))
    replace _ _ descend = descend

-- | each immediate subterm, in order, with the number of binders between it
-- and its parent. every term traversal is built from these two functions.
children :: Term -> [(Int, Term)]
children = getConst . mapChildren (\binders child -> Const [(binders, child)])

-- every node of a term in pre-order. each node is consed once onto the rest,
-- since nested appends would copy it once per enclosing node.
subterms :: Term -> [Term]
subterms term = go term []
  where
    go current rest = current : appEndo (getConst (mapChildren (\_ child -> Const (Endo (go child))) current)) rest

-- every walk over terms goeth through here, so each is compiled for its own
-- applicative.
{-# INLINE mapChildren #-}
mapChildren :: (Applicative f) => (Int -> Term -> f Term) -> Term -> f Term
mapChildren f = \case
  Pi plicity domain codomain -> Pi plicity <$> f 0 domain <*> f 1 codomain
  Lambda plicity domain body -> Lambda plicity <$> f 0 domain <*> f 1 body
  Apply plicity function argument -> Apply plicity <$> f 0 function <*> f 0 argument
  Let annotation value body -> Let <$> f 0 annotation <*> f 0 value <*> f 1 body
  Meta identity arguments -> Meta identity <$> traverse (f 0) arguments
  Field index value -> Field index <$> f 0 value
  Path family left right -> Path <$> f 1 family <*> f 0 left <*> f 0 right
  PathLambda body -> PathLambda <$> f 1 body
  PathApply path interval left right -> PathApply <$> f 0 path <*> f 0 interval <*> f 0 left <*> f 0 right
  Coerce family from to value -> Coerce <$> f 1 family <*> f 0 from <*> f 0 to <*> f 0 value
  Carry family from to value -> Carry <$> f 1 family <*> f 0 from <*> f 0 to <*> f 0 value
  Compose ty from to cases base -> Compose <$> f 0 ty <*> f 0 from <*> f 0 to <*> traverse (\(face, side) -> (,) <$> faceTerms face <*> f 1 side) cases <*> f 0 base
  Glue base cases -> Glue <$> f 0 base <*> traverse glueCase cases
  GlueIn base cases value -> GlueIn <$> f 0 base <*> traverse (\(glued, side) -> (,) <$> glueCase glued <*> f 0 side) cases <*> f 0 value
  Unglue base cases value -> Unglue <$> f 0 base <*> traverse glueCase cases <*> f 0 value
  term@Interval -> pure term
  term@IntervalZero -> pure term
  term@IntervalOne -> pure term
  term@Local {} -> pure term
  term@Global {} -> pure term
  term@Sort {} -> pure term
  term@Literal {} -> pure term
  where
    faceTerms = traverse (\(left, right) -> (,) <$> f 0 left <*> f 0 right)
    glueCase = traverseGlueCase faceTerms (f 0)

-- visit a node before its children, carrying the number of enclosing binders.
-- use the lazy default descent at most once; replacements are not revisited.
-- this walk tracketh depth but doth not validate local indices.
{-# INLINE traverseScoped #-}
traverseScoped :: (Applicative f) => (Int -> Term -> f Term -> f Term) -> Term -> f Term
traverseScoped visit = go 0
  where
    go bound term = visit bound term (mapChildren (\binders -> go (bound + binders)) term)

{-# INLINE traverseLevels #-}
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

-- a level that many steps up.
raiseLevel :: Integer -> Level -> Level
raiseLevel count level = foldr (const LSucc) level [1 .. count]

mapLevelAtoms :: (Level -> Level) -> Level -> Level
mapLevelAtoms f = \case
  LSucc level -> LSucc (mapLevelAtoms f level)
  LMax left right -> LMax (mapLevelAtoms f left) (mapLevelAtoms f right)
  atom -> f atom

-- the zero, parameters, and holes that a level is built from.
levelAtoms :: Level -> Set.Set Level
levelAtoms = getConst . traverseLevelAtoms (Const . Set.singleton)

traverseConstraint :: (Applicative f) => (Level -> f Level) -> Constraint -> f Constraint
traverseConstraint f = \case
  LevelEqual left right -> LevelEqual <$> f left <*> f right
  LevelBelow left right -> LevelBelow <$> f left <*> f right

mapConstraint :: (Level -> Level) -> Constraint -> Constraint
mapConstraint f = runIdentity . traverseConstraint (Identity . f)

validLevel :: Maybe Int -> Bool -> Level -> Either String ()
validLevel bound holes =
  void . traverseLevelAtoms \case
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

-- a level of a checked definition's body at the definition's own levels, which
-- are in range and solved. without levels each parameter standeth for itself.
instantiateCheckedLevel :: [Level] -> Level -> Level
instantiateCheckedLevel [] = id
instantiateCheckedLevel arguments = mapLevelAtoms \case
  LParam index | level : _ <- drop index arguments -> level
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

-- the symbols a definition nameth in its type, body, and metadata.
definitionReferences :: Definition -> [SymbolId]
definitionReferences Definition {definitionType, definitionBody} =
  termReferences definitionType ++ case definitionBody of
    Transparent term -> termReferences term
    TypeConstructor info -> metadata info
    EliminationTarget info term -> metadata info ++ termReferences term
    DataConstructor family _ -> [family]
    Eliminator family -> [family]
    Host _ model -> toList model
    Assumption -> []
    Fixpoint _ term -> termReferences term
  where
    metadata InductiveInfo {inductiveFamilies, inductiveConstructorInfo, inductiveRules} =
      inductiveFamilies
        ++ concat [name : concat [termReferences ty ++ toList recursive | (_, ty, recursive) <- fields] | (name, fields) <- inductiveConstructorInfo]
        ++ concatMap termReferences inductiveRules

-- the inference holes a term mentioneth.
termHoles :: Term -> [Int]
termHoles term = [target | Meta target _ <- subterms term]

-- free de bruijn indices, measured outside the term's own binders.
freeIndices :: Term -> [Int]
freeIndices = getConst . traverseScoped collect
  where
    collect bound (Local index) _ | index >= bound = Const [index - bound]
    collect _ _ descend = descend
