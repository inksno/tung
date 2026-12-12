{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ViewPatterns #-}

-- | kernel checking and universe generalisation. source elaboration reuseth
-- these scoped operations; every completed term is independently rechecked.
module Tung.Core.Check
  ( Level (..),
    Constraint (..),
    Plicity (..),
    Term (..),
    SymbolId (..),
    ModuleId (..),
    Environment (..),
    emptyEnvironment,
    Inferred (..),
    infer,
    check,
    define,
    validate,
    normalise,
    universeNormalise,
    universeSatisfiable,
    universeEntails,
    Typing,
    Context (..),
    emptyContext,
    contextDepth,
    failure,
    evaluate,
    bind,
    inferTerm,
    checkType,
    checkTerm,
    convert,
    generalise,
    generaliseTerms,
    assume,
    defineInferred,
    requireNew,
    validateTypeAnnotation,
    openObligations,
    Checking (..),
    inferTermWith,
    checkTermWith,
    oblige,
    rejectMetas,
    validLevel,
  )
where

import Control.Monad (unless, when, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, put, runStateT)
import Data.Containers.ListUtils (nubOrd)
import Data.Foldable (foldlM, traverse_)
import Data.Functor.Const (Const (..))
import Data.List (sort)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import GHC.Generics (Generic)
import Tung.Core.Literal (literalType)
import Tung.Core.Normalise qualified as N
import Tung.Core.Render (renderMismatch)
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (ModuleId (..), SymbolId (..))

-- only independently checked definitions enter this environment. sequential
-- insertion and unique identities prevent recursive unfolding and postulates.
newtype Environment = Environment Globals
  deriving stock (Eq, Show, Generic)

emptyEnvironment :: Environment
emptyEnvironment = Environment Map.empty

data Inferred = Inferred
  { inferredUniverses :: Int,
    inferredConstraints :: [Constraint],
    inferredTerm :: Term,
    inferredType :: Term
  }
  deriving stock (Eq, Show, Generic)

type Typing = StateT U.Universes (Either String)

data Context = Context
  { contextValues :: [N.Value],
    contextTypes :: [N.Value]
  }

emptyContext :: Context
emptyContext = Context [] []

contextDepth :: Context -> Int
contextDepth = length . contextTypes

infer :: Environment -> Term -> Either String Inferred
infer environment@(Environment globals) term =
  judgement environment term [] (inferTerm globals emptyContext term >>= lift . N.quote globals 0)

check :: Environment -> Term -> Term -> Either String Inferred
check environment@(Environment globals) term annotation =
  judgement environment term [annotation] (annotation <$ (checkType globals emptyContext annotation >> checkTerm globals emptyContext term annotation))

judgement :: Environment -> Term -> [Term] -> Typing Term -> Either String Inferred
judgement environment term extra action = do
  traverse_ rejectMetas (term : extra)
  traverse_ (validLevel Nothing True) (concatMap termLevels (term : extra))
  (annotation, U.universeConstraints -> constraints) <- runStateT action (U.universes [])
  result <- generalise term annotation constraints
  result <$ validate environment result

define :: Environment -> SymbolId -> Maybe Term -> Term -> Either String Environment
define environment@(Environment globals) name annotation body = do
  requireNew globals name
  result <- maybe (infer environment body) (check environment body) annotation
  pure (insertChecked globals name result)

-- elaboration may infer under source scopes, but insertion always rechecketh a
-- closed generalised result. no source declaration can bypass the kernel.
-- an assumption is a constant whose checked type is all the kernel knoweth.
assume :: Environment -> SymbolId -> Inferred -> Either String Environment
assume environment@(Environment globals) name signature@Inferred {..} = do
  requireNew globals name
  validateTypeAnnotation environment "an axiom annotation is not a type" signature
  pure (Environment (Map.insert name (Definition inferredUniverses inferredConstraints inferredTerm Assumption) globals))

defineInferred :: Environment -> SymbolId -> Inferred -> Either String Environment
defineInferred environment@(Environment globals) name result = do
  requireNew globals name
  validate environment result
  pure (insertChecked globals name result)

-- each identity is defined once.
requireNew :: Globals -> SymbolId -> Either String ()
requireNew globals name = when (Map.member name globals) (Left "duplicate definition")

validateTypeAnnotation :: Environment -> String -> Inferred -> Either String ()
validateTypeAnnotation environment@(Environment globals) message signature@Inferred {..} = do
  validate environment signature
  N.normalise globals 0 inferredType >>= \case
    Sort _ -> pure ()
    _ -> Left message

insertChecked :: Globals -> SymbolId -> Inferred -> Environment
insertChecked globals name Inferred {..} =
  Environment (Map.insert name (Definition inferredUniverses inferredConstraints inferredType (Transparent inferredTerm)) globals)

-- the kernel rechecketh final terms with rigid universe parameters. inference
-- constraints are accepted only when the exported assumptions entail them.
validate :: Environment -> Inferred -> Either String ()
validate (Environment globals) Inferred {..} = do
  rejectMetas inferredTerm
  rejectMetas inferredType
  when (inferredUniverses < 0) (Left "negative universe parameter count")
  let levels = termLevels inferredTerm ++ termLevels inferredType ++ concatMap constraintLevels inferredConstraints
  traverse_ (validLevel (Just inferredUniverses) False) levels
  universes <- maybe (Left "inconsistent universe constraints") Right (U.satisfy inferredConstraints)
  (_, U.universeConstraints -> obligations) <- runStateT (checkType globals emptyContext inferredType >> checkTerm globals emptyContext inferredTerm inferredType) universes
  unless (U.entailsAll inferredConstraints (openObligations inferredConstraints obligations)) (Left "unproved universe constraint in core")

-- the obligations a search must still prove. a repeated, trivially true, or
-- assumed constraint needeth no search.
openObligations :: [Constraint] -> [Constraint] -> [Constraint]
openObligations assumptions obligations = [obligation | obligation <- nubOrd obligations, not (U.trivial obligation), obligation `Set.notMember` assumed]
  where
    assumed = Set.fromList assumptions

-- unchecked evaluation is private: a caller cannot normalise omega or an
-- arbitrary cyclic environment by bypassing the kernel.
normalise :: Environment -> Term -> Either String Term
normalise environment@(Environment globals) term = infer environment term >>= N.normalise globals 0 . inferredTerm

universeNormalise :: Level -> Level
universeNormalise = U.normaliseLevel

universeSatisfiable :: [Constraint] -> Bool
universeSatisfiable = U.satisfiable

universeEntails :: [Constraint] -> Constraint -> Bool
universeEntails = U.entails

failure :: String -> Typing a
failure = lift . Left

oblige :: Constraint -> Typing ()
oblige constraint = do
  current <- get
  -- conversion may evaluate types. reject inconsistent universes before NBE,
  -- rather than provisionally typing a non-normalising type-in-type calculus.
  -- a repeated or trivially true constraint cannot change satisfiability.
  unless (U.hasConstraint constraint current || U.trivial constraint) do
    maybe (failure "inconsistent universe constraints") put (U.constrain constraint current)

evaluate :: Globals -> Context -> Term -> Typing N.Value
evaluate globals Context {contextValues} = lift . N.evaluate globals contextValues

bind :: Context -> N.Value -> Context
bind Context {..} ty =
  Context (N.VNeutral (N.NLocal (length contextTypes)) : contextValues) (ty : contextTypes)

inferTerm :: Globals -> Context -> Term -> Typing N.Value
inferTerm globals = inferTermWith (kernelChecking globals)

-- inference rules are shared with typed metavariable checking. the kernel useth
-- fixed conversion and rejecteth holes; elaboration may only solve typed holes.
data Checking m = Checking
  { failCheck :: forall a. String -> m a,
    liftCheck :: forall a. Either String a -> m a,
    evaluateCheck :: Context -> Term -> m N.Value,
    -- an argument's value only instantiateth a codomain, so its definitions
    -- stay folded until something forceth them.
    argumentCheck :: Context -> Term -> m N.Value,
    quoteCheck :: Int -> N.Value -> m Term,
    instantiateCheck :: N.Closure -> N.Value -> m N.Value,
    forceCheck :: N.Value -> m N.Value,
    convertCheck :: Context -> N.Value -> N.Value -> m (),
    constrainCheck :: Constraint -> m (),
    inferMetaCheck :: Context -> Int -> [Term] -> m N.Value,
    definitionCheck :: SymbolId -> m (Maybe Definition)
  }

kernelChecking :: Globals -> Checking Typing
kernelChecking globals =
  Checking
    { failCheck = failure,
      liftCheck = lift,
      evaluateCheck = evaluate globals,
      argumentCheck = \Context {contextValues} -> lift . N.evaluateGlued (N.closed globals) contextValues,
      -- a closure is evaluated again where it is used, so an inferred
      -- codomain keepeth its definitions folded, as in elaboration.
      quoteCheck = \depth -> lift . N.quoteFoldedWith (N.closed globals) depth,
      instantiateCheck = \closure -> lift . N.instantiate globals closure,
      forceCheck = pure,
      convertCheck = convert globals,
      constrainCheck = oblige,
      inferMetaCheck = \_ _ _ -> failure "unresolved term inference hole in core",
      definitionCheck = pure . (`Map.lookup` globals)
    }

inferTermWith :: (Monad m) => Checking m -> Context -> Term -> m N.Value
inferTermWith operations@Checking {..} context@Context {..} = \case
  Local index
    | index >= 0, ty : _ <- drop index contextTypes -> pure ty
    | otherwise -> failCheck "unbound variable"
  Global name arguments ->
    definitionCheck name >>= \case
      Nothing -> failCheck "unknown definition"
      Just Definition {..} -> do
        unless (length arguments == definitionUniverses) (failCheck "wrong number of universe arguments")
        constraints <- liftCheck (traverse (U.instantiateConstraint arguments) definitionConstraints)
        traverse_ constrainCheck constraints
        annotation <- liftCheck (instantiateLevels arguments definitionType)
        evaluateCheck context annotation
  Sort level -> pure (N.VSort (LSucc level))
  Pi _ domain codomain -> do
    domainLevel <- checkTypeWith operations context domain
    domainValue <- evaluateCheck context domain
    codomainLevel <- checkTypeWith operations (bind context domainValue) codomain
    pure (N.VSort (U.normaliseLevel (LMax domainLevel codomainLevel)))
  Lambda plicity domain body -> do
    checkTypeWith operations context domain
    domainValue <- evaluateCheck context domain
    bodyType <- inferTermWith operations (bind context domainValue) body
    codomain <- quoteCheck (length contextTypes + 1) bodyType
    pure (N.VPi plicity domainValue (N.Closure contextValues codomain))
  Apply plicity function argument -> do
    functionType <- inferTermWith operations context function >>= forceCheck
    case functionType of
      N.VPi expected domain codomain -> do
        unless (plicity == expected) (failCheck "implicit and explicit arguments do not match")
        argumentType <- inferTermWith operations context argument
        convertCheck context argumentType domain
        argumentValue <- argumentCheck context argument
        instantiateCheck codomain argumentValue
      _ -> failCheck "application requireth a function"
  Let annotation value body -> do
    checkTypeWith operations context annotation
    checkTermWith operations context value annotation
    valueType <- evaluateCheck context annotation
    valueValue <- evaluateCheck context value
    inferTermWith operations (Context (valueValue : contextValues) (valueType : contextTypes)) body
  Meta identity arguments -> inferMetaCheck context identity arguments
  RecordType fields -> do
    unless (canonicalFields fields) (failCheck "record fields must be distinct and sorted")
    levels <- traverse (checkTypeWith operations context . snd) fields
    pure (N.VSort (U.normaliseLevel (foldr LMax LZero levels)))
  Record fields -> do
    unless (canonicalFields fields) (failCheck "record fields must be distinct and sorted")
    N.VRecordType <$> traverse (traverse (inferTermWith operations context)) fields
  Project record name ->
    inferTermWith operations context record >>= forceCheck >>= \case
      N.VRecordType fields | Just ty <- lookup name fields -> pure ty
      N.VRecordType _ -> failCheck ("record hath no field '" ++ name ++ "'")
      _ -> failCheck "projection from a non-record"
  -- a field's type is the constructor's field type, with the family's
  -- parameters and each earlier field, projected from the same value.
  Field index value ->
    inferTermWith operations context value >>= forceCheck >>= \case
      N.VNeutral neutral
        | (N.NGlobal family levels, arguments) <- N.neutralSpine neutral ->
            definitionCheck family >>= \case
              Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveIndexPlicities = [], inductiveConstructorInfo = [(constructor, fields)]}}
                | index >= 0,
                  index < length fields,
                  length arguments == inductiveParameterCount ->
                    definitionCheck constructor >>= \case
                      Just Definition {definitionType} -> do
                        constructorType <- liftCheck (instantiateLevels levels definitionType) >>= evaluateCheck emptyContext
                        let parameter ty argument =
                              forceCheck ty >>= \case
                                N.VPi _ _ codomain -> instantiateCheck codomain argument
                                _ -> failCheck "invalid constructor type"
                            walk ty position =
                              forceCheck ty >>= \case
                                N.VPi _ domain codomain
                                  | position == index -> pure domain
                                  | otherwise -> evaluateCheck context (Field position value) >>= instantiateCheck codomain >>= (`walk` (position + 1))
                                _ -> failCheck "invalid constructor type"
                        afterParameters <- foldlM parameter constructorType (map snd arguments)
                        walk afterParameters 0
                      _ -> failCheck "missing constructor"
              _ -> failCheck "a field projection needeth a one-constructor family without indices"
      _ -> failCheck "a field projection needeth a one-constructor family without indices"
  Literal name value
    | name == literalType value -> evaluateCheck context (Global name [])
    | otherwise -> failCheck ("a literal requireth the primitive " ++ symbolName (literalType value) ++ " type")

checkType :: Globals -> Context -> Term -> Typing Level
checkType globals = checkTypeWith (kernelChecking globals)

checkTypeWith :: (Monad m) => Checking m -> Context -> Term -> m Level
checkTypeWith operations@Checking {..} context term =
  inferTermWith operations context term >>= forceCheck >>= \case
    N.VSort level -> pure level
    _ -> failCheck "annotation is not a type"

checkTerm :: Globals -> Context -> Term -> Term -> Typing ()
checkTerm globals = checkTermWith (kernelChecking globals)

checkTermWith :: (Monad m) => Checking m -> Context -> Term -> Term -> m ()
checkTermWith operations@Checking {..} context term annotation = do
  actual <- inferTermWith operations context term
  expected <- evaluateCheck context annotation
  convertCheck context actual expected

rejectMetas :: Term -> Either String ()
rejectMetas term = unless (null (termHoles term)) (Left "unresolved term inference hole in core")

convert :: Globals -> Context -> N.Value -> N.Value -> Typing ()
convert globals context@Context {contextTypes} actual expected = do
  leftFolded <- lift (N.quoteFoldedWith (N.closed globals) depth actual)
  rightFolded <- lift (N.quoteFoldedWith (N.closed globals) depth expected)
  compareFolded context leftFolded rightFolded
  where
    depth = length contextTypes
    -- folded terms are compared by structure, as lean's kernel compareth
    -- arguments before it unfoldeth: equal parts of two large applications
    -- are never unfolded. a pair that differeth hath its heads unfolded and is
    -- compared again; only a pair that unfolding leaveth unchanged is
    -- normalised whole.
    compareFolded current left right = unless (left == right) do
      universes <- get
      case runStateT (structural current left right) universes of
        Right ((), after) -> put after
        Left _ -> do
          leftValue <- evaluate globals current left
          rightValue <- evaluate globals current right
          let quoteAs quotation = lift . quotation globals (contextDepth current)
          leftHead <- quoteAs (N.quoteFoldedWith . N.closed) leftValue
          rightHead <- quoteAs (N.quoteFoldedWith . N.closed) rightValue
          if leftHead /= left || rightHead /= right
            then compareFolded current leftHead rightHead
            else do
              normalLeft <- quoteAs N.quote leftValue
              normalRight <- quoteAs N.quote rightValue
              compareTerms current normalLeft normalRight
    -- congruence alone: any other difference faileth, and the enclosing pair
    -- is unfolded.
    structural _ left right | left == right = pure ()
    structural _ (Sort left) (Sort right) = oblige (LevelEqual left right)
    -- a definition's levels may not matter once it unfoldeth, so they must
    -- already be equal; any other pair is unfolded.
    structural _ (Global left ls) (Global right rs) | left == right, map U.normaliseLevel ls == map U.normaliseLevel rs = pure ()
    structural current (Pi lp ld lc) (Pi rp rd rc) | lp == rp = compareFolded current ld rd >> under current ld \inner -> compareFolded inner lc rc
    structural current (Lambda lp ld lb) (Lambda rp rd rb) | lp == rp = compareFolded current ld rd >> under current ld \inner -> compareFolded inner lb rb
    structural current (Apply lp lf la) (Apply rp rf ra) | lp == rp = structural current lf rf >> compareFolded current la ra
    structural current (RecordType left) (RecordType right) | map fst left == map fst right = zipWithM_ (compareFolded current) (map snd left) (map snd right)
    structural current (Record left) (Record right) | map fst left == map fst right = zipWithM_ (compareFolded current) (map snd left) (map snd right)
    structural current (Project left ln) (Project right rn) | ln == rn = structural current left right
    structural current (Field li left) (Field ri right) | li == ri = structural current left right
    structural _ _ _ = lift (Left "folded terms differ")
    -- the context groweth under each binder, so a value's type is known
    -- where only its type can decide.
    compareTerms _ (Sort left) (Sort right) = oblige (LevelEqual left right)
    compareTerms _ (Local left) (Local right) | left == right = pure ()
    compareTerms _ (Global left ls) (Global right rs) | left == right, length ls == length rs = traverse_ oblige (zipWith LevelEqual ls rs)
    compareTerms current (Pi lp ld lc) (Pi rp rd rc) | lp == rp = compareTerms current ld rd >> under current ld \inner -> compareTerms inner lc rc
    compareTerms current (Lambda lp ld lb) (Lambda rp rd rb) | lp == rp = compareTerms current ld rd >> under current ld \inner -> compareTerms inner lb rb
    compareTerms current left@(Apply lp lf la) right@(Apply rp rf ra) | lp == rp = do
      -- applications of different values may still be equal by their type.
      universes <- get
      case runStateT (compareTerms current lf rf >> compareTerms current la ra) universes of
        Right ((), after) -> put after
        Left problem -> do
          unit <- (&&) <$> unitTyped current left <*> unitTyped current right
          unless unit (lift (Left problem))
    compareTerms _ (Literal ln lv) (Literal rn rv) | ln == rn, lv == rv = pure ()
    compareTerms current (RecordType left) (RecordType right) | map fst left == map fst right = zipWithM_ (compareTerms current) (map snd left) (map snd right)
    compareTerms current (Record left) (Record right) | map fst left == map fst right = zipWithM_ (compareTerms current) (map snd left) (map snd right)
    compareTerms current (Project left ln) (Project right rn) | ln == rn = compareTerms current left right
    compareTerms current (Field li left) (Field ri right) | li == ri = compareTerms current left right
    -- η: a function equaleth the lambda that applieth it.
    compareTerms current (Lambda lp ld lb) right = under current ld \inner -> compareTerms inner lb (Apply lp (shiftTerm 1 right) (Local 0))
    compareTerms current left (Lambda rp rd rb) = under current rd \inner -> compareTerms inner (Apply rp (shiftTerm 1 left) (Local 0)) rb
    -- η for a family with one constructor and no indices: its constructor
    -- applied to fields equaleth any value whose fields are those.
    compareTerms current left right | Just fields <- etaTerm left = zipWithM_ (\index value -> compareTerms current value (Field index right)) [0 ..] fields
    compareTerms current left right | Just fields <- etaTerm right = zipWithM_ (\index value -> compareTerms current (Field index left) value) [0 ..] fields
    -- when the family hath no fields, any two of its values are equal, which
    -- only their types can tell.
    compareTerms current a b = do
      unit <- (&&) <$> unitTyped current a <*> unitTyped current b
      unless unit (failure (renderMismatch depth a b))
    under current domain continue = evaluate globals current domain >>= continue . bind current
    -- inference here only decideth; its constraints and failures are dropped.
    unitTyped current term = do
      universes <- get
      pure case runStateT (inferTerm globals current term) universes >>= N.quote globals (contextDepth current) . fst of
        Right ty | (Global family _, _) <- termSpine ty, Just (_, _, 0) <- etaFamily globals family -> True
        _ -> False
    etaTerm term = case termSpine term of
      (Global constructor _, arguments) -> etaConstructorFields globals constructor arguments
      _ -> Nothing

canonicalFields :: [(String, a)] -> Bool
canonicalFields fields = and (zipWith (<) names (drop 1 names))
  where
    names = map fst fields

-- direct hole equations are substituted; max constraints are retained rather
-- than choosing one of their branches. exported constraints qualify generalised
-- parameters and are rechecked at every global application. a value's holes
-- that its type lacketh take their least values, so a proof doth not export
-- the parameters of every constant it useth. a type or type family keepeth
-- them all, since its unfolding appeareth in other types.
generalise :: Term -> Term -> [Constraint] -> Either String Inferred
generalise term annotation constraints = do
  let kept = if returnsSort annotation then [term, annotation] else [annotation]
  (universes, assumptions, terms) <- generaliseKeeping kept [term, annotation] constraints
  case terms of
    [body, ty] -> pure (Inferred universes assumptions body ty)
    _ -> Left "invalid universe generalisation result"

-- a mutually scoped declaration group shareth one universe substitution. this
-- keepeth family signatures, constructor fields, and self references aligned.
generaliseTerms :: [Term] -> [Constraint] -> Either String (Int, [Constraint], [Term])
generaliseTerms terms = generaliseKeeping terms terms

-- holes outside the kept terms are lowered where 'U.leastHoles' alloweth;
-- every other hole becometh a parameter.
generaliseKeeping :: [Term] -> [Term] -> [Constraint] -> Either String (Int, [Constraint], [Term])
generaliseKeeping kept terms constraints = do
  unless (U.satisfiable constraints) (Left "inconsistent universe constraints")
  let substitution = foldl solve Map.empty constraints
      equated = U.normaliseLevel . replace substitution
      reduced = nubOrd [constraint | original <- constraints, let constraint = mapConstraint equated original, not (U.trivial constraint)]
      holesOf levels = Set.fromList [index | LMeta index <- Set.toList (Set.unions (map levelAtoms levels))]
      keptHoles = holesOf (map equated (concatMap termLevels kept))
      candidates = holesOf (map equated (concatMap termLevels terms) ++ concatMap constraintLevels reduced) `Set.difference` keptHoles
      least = U.leastHoles candidates reduced
      lower = mapLevelAtoms \case
        LMeta index | Just level <- Map.lookup index least -> level
        atom -> atom
      resolve = U.normaliseLevel . lower . equated
      solved = nubOrd [constraint | original <- reduced, let constraint = mapConstraint (U.normaliseLevel . lower) original, not (U.trivial constraint)]
      levels = map resolve (concatMap termLevels terms) ++ concatMap constraintLevels solved
      atoms = Set.unions (map levelAtoms levels)
      parameters = [index | LParam index <- Set.toList atoms]
      base = maximum (0 : map (+ 1) parameters)
      holes = sort [index | LMeta index <- Set.toList atoms]
      names = Map.fromList (zip holes [base ..])
      finish = U.normaliseLevel . rename names . resolve
  pure (base + length holes, map (mapConstraint finish) solved, map (mapLevels finish) terms)
  where
    -- one pass sufficeth: a substitution only replaceth holes, so an
    -- equation that is not a hole equation now never becometh one later.
    solve substitution constraint = case mapConstraint (U.normaliseLevel . replace substitution) constraint of
      LevelEqual left right
        | (index, level) : _ <- [(index, level) | (LMeta index, level) <- [(left, right), (right, left)], LMeta index `Set.notMember` levelAtoms level] ->
            Map.insert index level substitution
      _ -> substitution
    replace substitution = mapLevelAtoms \case
      LMeta index | Just level <- Map.lookup index substitution -> replace substitution level
      atom -> atom
    rename names = mapLevelAtoms \case
      LMeta index -> LParam (names Map.! index)
      atom -> atom

levelAtoms :: Level -> Set.Set Level
levelAtoms = getConst . traverseLevelAtoms (Const . Set.singleton)
