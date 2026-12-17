{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ViewPatterns #-}

-- | kernel checking and universe generalisation. source elaboration reuseth
-- these scoped operations; every completed term is independently rechecked.
-- the `Typing` monad keepeth explicit globals, because `Tung.Core.Inductive`
-- checketh constructors against two staged environments in one run.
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
    universeConflict,
    universeLeast,
    Typing,
    Context (..),
    emptyContext,
    contextDepth,
    failure,
    evaluate,
    bind,
    bindInterval,
    atPoint,
    inferTerm,
    checkType,
    checkTerm,
    convert,
    generalise,
    generaliseKeeping,
    assume,
    defineInferred,
    requireNew,
    validateTypeAnnotation,
    openObligations,
    Checking (..),
    inferTermWith,
    faceWith,
    restrictWith,
    oblige,
    rejectMetas,
    validLevel,
  )
where

import Control.Monad (forM, forM_, unless, when, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, put, runStateT)
import Data.Containers.ListUtils (nubOrd)
import Data.Foldable (foldlM, traverse_)
import Data.List (sort)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import GHC.Generics (Generic)
import Tung.Core.Interval qualified as I
import Tung.Core.Literal (literalType)
import Tung.Core.Normalise qualified as N
import Tung.Core.Render (renderMismatch)
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (ModuleId (..), SymbolId (..))
import Tung.Primitive (equivalenceId)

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
  result <- generalise 0 term annotation constraints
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

-- each universe parameter at the least level the constraints allow, for display.
universeLeast :: Int -> [Constraint] -> [Integer]
universeLeast = U.leastParameters

-- the least of the held constraints that conflict with a new one.
universeConflict :: [Constraint] -> Constraint -> [Constraint]
universeConflict held constraint = U.conflict constraint (U.universes held)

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

-- an interval variable is a local of the interval, which is no type.
bindInterval :: Context -> Context
bindInterval context = bind context N.VInterval

-- a context whose innermost binder is an interval variable at a point.
atPoint :: Context -> I.Point -> Context
atPoint Context {..} point = Context (N.intervalValue point : contextValues) (N.VInterval : contextTypes)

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
    domainLevel <- checkDomainWith operations context domain
    domainValue <- evaluateCheck context domain
    codomainLevel <- checkTypeWith operations (bind context domainValue) codomain
    pure (N.VSort (U.normaliseLevel (LMax domainLevel codomainLevel)))
  Lambda plicity domain body -> do
    checkDomainWith operations context domain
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
    -- an interval value is no field, so an interval variable never leaveth
    -- the path that bindeth it.
    let fieldType term =
          inferTermWith operations context term >>= \ty ->
            forceCheck ty >>= \case
              N.VInterval -> failCheck "an interval value is not a record field"
              _ -> pure ty
    N.VRecordType <$> traverse (traverse fieldType) fields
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
                                  -- an earlier field only instantiateth the rest,
                                  -- so it stayeth folded, as `(s lemma_reciprocate_of
                                  -- z).value` in the type of `.law`.
                                  | otherwise -> argumentCheck context (Field position value) >>= instantiateCheck codomain >>= (`walk` (position + 1))
                                _ -> failCheck "invalid constructor type"
                        afterParameters <- foldlM parameter constructorType (map snd arguments)
                        walk afterParameters 0
                      _ -> failCheck "missing constructor"
              _ -> failCheck "a field projection needeth a one-constructor family without indices"
      _ -> failCheck "a field projection needeth a one-constructor family without indices"
  Literal name value
    | name == literalType value -> evaluateCheck context (Global name [])
    | otherwise -> failCheck ("a literal requireth the primitive " ++ symbolName (literalType value) ++ " type")
  Interval -> failCheck "the interval is only the input of a function"
  IntervalZero -> pure N.VInterval
  IntervalOne -> pure N.VInterval
  -- a path type inhabiteth its family's universe, and each endpoint the
  -- family at its end.
  Path family left right -> do
    level <- checkTypeWith operations (bindInterval context) family
    checkEndsWith operations context (N.Closure contextValues family) left right
    pure (N.VSort level)
  -- a path lambda's type is its body's type over the interval, between the
  -- body at zero and at one.
  PathLambda body -> do
    bodyType <- inferTermWith operations (bindInterval context) body
    family <- quoteCheck (length contextTypes + 1) bodyType
    left <- argumentCheck (atPoint context I.Zero) body
    right <- argumentCheck (atPoint context I.One) body
    pure (N.VPath (N.Closure contextValues family) left right)
  PathApply path at left right ->
    inferTermWith operations context path >>= forceCheck >>= \case
      N.VPath family zeroEnd oneEnd -> do
        checkIntervalWith operations context at
        checkEndsWith operations context family left right
        forM_ [(left, zeroEnd), (right, oneEnd)] \(term, end) -> argumentCheck context term >>= \value -> convertCheck context value end
        argumentCheck context at >>= instantiateCheck family
      _ -> failCheck "path application requireth a path"
  -- coercion taketh a value of the line at one point to the line at another.
  Coerce family from to value -> do
    checkTypeWith operations (bindInterval context) family
    let closure = N.Closure contextValues family
    pointWith operations context from >>= instantiateCheck closure . N.intervalValue >>= checkValueWith operations context value
    pointWith operations context to >>= instantiateCheck closure . N.intervalValue
  -- a formal coercion is typed as a coercion, along a line of an indexed
  -- family whose parameters are the same at a fresh point as at zero.
  Carry family from to value -> do
    ty <- inferTermWith operations context (Coerce family from to value)
    let inner = bindInterval context
        parametersOf = \case
          N.VNeutral neutral
            | (N.NGlobal name _, arguments) <- N.neutralSpine neutral ->
                definitionCheck name >>= \case
                  Just Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveIndexPlicities = indices@(_ : _)}}
                    | length arguments == inductiveParameterCount + length indices -> pure (Just (name, map snd (take inductiveParameterCount arguments)))
                  _ -> pure Nothing
          _ -> pure Nothing
    atZero <- instantiateCheck (N.Closure contextValues family) (N.intervalValue I.Zero) >>= forceCheck >>= parametersOf
    atPoint <- evaluateCheck inner family >>= forceCheck >>= parametersOf
    case (atZero, atPoint) of
      (Just (name, zeroParameters), Just (other, parameters))
        | name == other -> zipWithM_ (convertCheck inner) parameters zeroParameters
      _ -> failCheck "a formal coercion's line is an indexed family"
    pure ty
  -- each side hath the type over the composition's variable in the whole
  -- context, not only on its face. under each face its side at the first
  -- point is the base, and under two faces at once their sides agree. a face
  -- whose equations cannot hold needeth nothing.
  Compose ty from to cases base -> do
    checkTypeWith operations context ty
    expected <- evaluateCheck context ty
    pointWith operations context from
    pointWith operations context to
    checkValueWith operations context base expected
    faces <- forM cases \(equations, side) -> do
      face <- faceWith operations context equations
      forM_ face \solved -> do
        inner <- restrictWith operations context solved
        evaluateCheck inner ty >>= checkValueWith operations (bindInterval inner) side
      pure face
    let sided = [(face, side) | (Just face, (_, side)) <- zip faces cases]
    forM_ (zip [1 ..] sided) \(position, (face, side)) -> do
      inner <- restrictWith operations context face
      start <- pointWith operations inner from >>= \point -> evaluateCheck (atPoint inner point) side
      baseValue <- evaluateCheck inner base
      convertCheck inner start baseValue
      forM_ (drop position sided) \(otherFace, other) ->
        forM_ (I.meet face otherFace) \both -> do
          shared <- bindInterval <$> restrictWith operations context both
          left <- evaluateCheck shared side
          right <- evaluateCheck shared other
          convertCheck shared left right
    pure expected
  -- a glue type inhabiteth its base's universe. under each case's face its
  -- type is in that universe and its equivalence goeth from its type to the
  -- base, and under two faces at once the cases agree.
  Glue base cases -> do
    level <- checkTypeWith operations context base
    faced <- forM cases \(equations, ty, equivalence) -> do
      face <- faceWith operations context equations
      forM_ face \solved -> do
        inner <- restrictWith operations context solved
        tyLevel <- checkTypeWith operations inner ty
        convertCheck inner (N.VSort tyLevel) (N.VSort level)
        evaluateCheck inner (Apply Explicit (Apply Explicit (Global equivalenceId [level, level]) ty) base) >>= checkValueWith operations inner equivalence
      pure (face, [ty, equivalence])
    agreeWith operations context faced
    pure (N.VSort level)
  -- a glued value hath its glue type: its base value is in the base, and
  -- under each case's face its value is in that case's type and the case's
  -- equivalence taketh it to the base value.
  GlueIn base cases inner -> do
    let glue = Glue base [(face, ty, equivalence) | (face, ty, equivalence, _) <- cases]
    inferTermWith operations context glue
    evaluateCheck context base >>= checkValueWith operations context inner
    faced <- forM cases \(equations, ty, equivalence, side) -> do
      face <- faceWith operations context equations
      forM_ face \solved -> do
        restricted <- restrictWith operations context solved
        evaluateCheck restricted ty >>= checkValueWith operations restricted side
        image <- evaluateCheck restricted (Apply Explicit (Field 0 equivalence) side)
        evaluateCheck restricted inner >>= convertCheck restricted image
      pure (face, [side])
    agreeWith operations context faced
    evaluateCheck context glue
  Unglue base cases inner -> do
    let glue = Glue base cases
    inferTermWith operations context glue
    evaluateCheck context glue >>= checkValueWith operations context inner
    evaluateCheck context base

-- a face's equations as a face, or nothing where they cannot hold.
faceWith :: (Monad m) => Checking m -> Context -> [(Term, Term)] -> m (Maybe I.Face)
faceWith operations context equations = I.solve <$> forM equations \(left, right) -> (,) <$> pointWith operations context left <*> pointWith operations context right

-- cases' terms agree under each meet of two of their faces.
agreeWith :: (Monad m) => Checking m -> Context -> [(Maybe I.Face, [Term])] -> m ()
agreeWith operations@Checking {..} context faced = do
  let present = [(face, terms) | (Just face, terms) <- faced]
  forM_ (zip [1 ..] present) \(position, (face, terms)) ->
    forM_ (drop position present) \(otherFace, others) ->
      forM_ (I.meet face otherFace) \both -> do
        shared <- restrictWith operations context both
        forM_ (zip terms others) \(term, other) -> do
          left <- evaluateCheck shared term
          right <- evaluateCheck shared other
          convertCheck shared left right

-- the context under a face: each variable that the face equateth with
-- another point becometh that point. every value and type is quoted and
-- evaluated again, so one that nameth a substituted variable computeth. a
-- quoted value nameth only variables, since a let's value is already
-- inlined.
restrictWith :: (Monad m) => Checking m -> Context -> I.Face -> m Context
restrictWith Checking {..} context@Context {..} face =
  Context <$> traverse again contextValues <*> traverse again contextTypes
  where
    depth = length contextTypes
    open level = maybe (N.VNeutral (N.NLocal level)) N.intervalValue (Map.lookup level (I.substitution face))
    substituted = context {contextValues = map open (reverse [0 .. depth - 1])}
    again value = quoteCheck depth value >>= evaluateCheck substituted

-- a product or lambda over the interval taketh its universe from its
-- result alone. functions out of the interval are kan, since coercion and
-- composition act on them pointwise.
checkDomainWith :: (Monad m) => Checking m -> Context -> Term -> m Level
checkDomainWith operations context = \case
  Interval -> pure LZero
  domain -> checkTypeWith operations context domain

checkIntervalWith :: (Monad m) => Checking m -> Context -> Term -> m ()
checkIntervalWith operations@Checking {..} context term =
  inferTermWith operations context term >>= forceCheck >>= \case
    N.VInterval -> pure ()
    _ -> failCheck "an interval value is required"

-- a checked interval value as its point.
pointWith :: (Monad m) => Checking m -> Context -> Term -> m I.Point
pointWith operations@Checking {..} context term = do
  checkIntervalWith operations context term
  evaluateCheck context term >>= either failCheck pure . N.pointOf

-- each endpoint against the line at its end.
checkEndsWith :: (Monad m) => Checking m -> Context -> N.Closure -> Term -> Term -> m ()
checkEndsWith operations@Checking {..} context line left right =
  forM_ [(I.Zero, left), (I.One, right)] \(end, term) ->
    instantiateCheck line (N.VIntervalValue end) >>= checkValueWith operations context term

checkValueWith :: (Monad m) => Checking m -> Context -> Term -> N.Value -> m ()
checkValueWith operations@Checking {..} context term expected = do
  actual <- inferTermWith operations context term
  convertCheck context actual expected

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
  compareFolded False context leftFolded rightFolded
  where
    depth = length contextTypes
    -- folded terms are compared by structure, as lean's kernel compareth
    -- arguments before it unfoldeth: equal parts of two large applications
    -- are never unfolded. a pair that differeth hath its heads unfolded and is
    -- compared again; only a pair that unfolding leaveth unchanged is
    -- normalised whole. the arguments of two applications of one head are a
    -- trial, which never normaliseth: their failure unfoldeth the head
    -- instead. two reals equal in their sequences differ in their regularity
    -- proofs, which `approximate` discardeth, and normalising those proofs
    -- to learn so took tens of gigabytes; lean's proof irrelevance spareth
    -- it the same work.
    compareFolded trial current left right = unless (left == right) do
      universes <- get
      case runStateT (structural trial current left right) universes of
        Right ((), after) -> put after
        Left _ -> do
          let quoteAs quotation = lift . quotation globals (contextDepth current)
          met <- lift (meeting current left right)
          case met of
            Just (leftMet, rightMet) -> do
              leftHead <- quoteAs (N.quoteFoldedWith . N.closed) leftMet
              rightHead <- quoteAs (N.quoteFoldedWith . N.closed) rightMet
              compareFolded trial current leftHead rightHead
            Nothing -> forcedHeads trial current left right
    forcedHeads trial current left right = do
      leftValue <- evaluate globals current left
      rightValue <- evaluate globals current right
      let quoteAs quotation = lift . quotation globals (contextDepth current)
      leftHead <- quoteAs (N.quoteFoldedWith . N.closed) leftValue
      rightHead <- quoteAs (N.quoteFoldedWith . N.closed) rightValue
      if leftHead /= left || rightHead /= right
        then compareFolded trial current leftHead rightHead
        else
          if trial
            then lift (Left "folded terms differ")
            else do
              normalLeft <- quoteAs N.quote leftValue
              normalRight <- quoteAs N.quote rightValue
              compareTerms current normalLeft normalRight
    -- two folded sides headed by different definitions meet where one,
    -- unfolded a definition at a time, reacheth the other's head, as lean's
    -- lazy delta reduction doth: `s inverse z` meeteth
    -- `(s lemma_reciprocate_of z).value` after one step, while forcing both
    -- would reach the eliminator `lemma_reciprocate_of` is stuck in and quote
    -- every method.
    meeting current left right = do
      let normaliser = N.closed globals
          glued = N.evaluateGlued normaliser (contextValues current)
          -- a folded field is a head too: an accessor unfoldeth to one.
          headName = \case
            N.VGlued name _ _ _ -> Just (Left name)
            N.VGluedField index _ _ -> Just (Right index)
            _ -> Nothing
          reach name value
            | headName value == Just name = Right (Just value)
            | otherwise = N.unfoldOnceWith normaliser value >>= maybe (Right Nothing) (reach name)
      leftValue <- glued left
      rightValue <- glued right
      case (headName leftValue, headName rightValue) of
        (Just one, Just other)
          | one /= other ->
              reach other leftValue >>= \case
                Just unfolded -> Right (Just (unfolded, rightValue))
                Nothing -> fmap (leftValue,) <$> reach one rightValue
        _ -> Right Nothing
    -- congruence alone: any other difference faileth, and the enclosing pair
    -- is unfolded.
    structural _ _ left right | left == right = pure ()
    -- a definition's levels may not matter once it unfoldeth, so they must
    -- already be equal; any other pair is unfolded.
    structural _ _ (Global left ls) (Global right rs) | left == right, map U.normaliseLevel ls == map U.normaliseLevel rs = pure ()
    structural trial current (Apply lp lf la) (Apply rp rf ra) | lp == rp = structural trial current lf rf >> compareFolded True current la ra
    structural trial current left right | Just step <- congruent (structural trial) (compareFolded trial) current left right = step
    structural _ _ _ _ = lift (Left "folded terms differ")
    -- the context groweth under each binder, so a value's type is known
    -- where only its type can decide.
    compareTerms _ (Local left) (Local right) | left == right = pure ()
    compareTerms _ (Global left ls) (Global right rs) | left == right, length ls == length rs = traverse_ oblige (zipWith LevelEqual ls rs)
    compareTerms current left@(Apply lp lf la) right@(Apply rp rf ra) | lp == rp = do
      -- applications of different values may still be equal by their type.
      universes <- get
      case runStateT (compareTerms current lf rf >> compareTerms current la ra) universes of
        Right ((), after) -> put after
        Left problem -> do
          unit <- (&&) <$> unitTyped current left <*> unitTyped current right
          unless unit (lift (Left problem))
    compareTerms _ (Literal ln lv) (Literal rn rv) | ln == rn, lv == rv = pure ()
    compareTerms _ left right | intervalEnd left, left == right = pure ()
    compareTerms current left right | Just step <- congruent compareTerms compareTerms current left right = step
    -- η: a path equaleth the path lambda that applieth it. the expansion
    -- taketh its endpoints from the lambda.
    compareTerms current (PathLambda left) right = compareTerms (bindInterval current) left (pathExpansion left right)
    compareTerms current left (PathLambda right) = compareTerms (bindInterval current) (pathExpansion right left) right
    -- η: a value of a glue type equaleth the value glued from its sides
    -- and its image in the base.
    compareTerms current (GlueIn base cases inner) right = glueEta current base cases inner right False
    compareTerms current left (GlueIn base cases inner) = glueEta current base cases inner left True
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
    -- structural congruence shared by folded and normal-form comparison.
    -- `spine` compareth elimination heads; `sub` compareth subterms.
    congruent _ _ _ (Sort left) (Sort right) = Just (oblige (LevelEqual left right))
    congruent _ sub current (Pi lp ld lc) (Pi rp rd rc) | lp == rp = Just (sub current ld rd >> under current ld \inner -> sub inner lc rc)
    congruent _ sub current (Lambda lp ld lb) (Lambda rp rd rb) | lp == rp = Just (sub current ld rd >> under current ld \inner -> sub inner lb rb)
    congruent _ sub current (RecordType left) (RecordType right) | map fst left == map fst right = Just (zipWithM_ (sub current) (map snd left) (map snd right))
    congruent _ sub current (Record left) (Record right) | map fst left == map fst right = Just (zipWithM_ (sub current) (map snd left) (map snd right))
    congruent spine _ current (Project left ln) (Project right rn) | ln == rn = Just (spine current left right)
    congruent spine _ current (Field li left) (Field ri right) | li == ri = Just (spine current left right)
    congruent _ sub current (Path lf ll lr) (Path rf rl rr) = Just (sub (bindInterval current) lf rf >> sub current ll rl >> sub current lr rr)
    congruent _ sub current (PathLambda left) (PathLambda right) = Just (sub (bindInterval current) left right)
    -- interval values are quoted in normal form, so equal ones are equal
    -- terms; the endpoints are fixed by the paths' types.
    congruent spine _ current (PathApply left li _ _) (PathApply right ri _ _) | li == ri = Just (spine current left right)
    congruent _ sub current (Coerce lf lr ls lv) (Coerce rf rr rs rv) | lr == rr, ls == rs = Just (sub (bindInterval current) lf rf >> sub current lv rv)
    congruent _ sub current (Carry lf lr ls lv) (Carry rf rr rs rv) | lr == rr, ls == rs = Just (sub (bindInterval current) lf rf >> sub current lv rv)
    -- sides are compared everywhere, though they matter only on their faces.
    congruent _ sub current (Compose lt lr ls lc lb) (Compose rt rr rs rc rb)
      | lr == rr,
        ls == rs,
        map fst lc == map fst rc =
          Just do
            sub current lt rt
            zipWithM_ (sub (bindInterval current)) (map snd lc) (map snd rc)
            sub current lb rb
    congruent _ sub current (Glue lb lc) (Glue rb rc) | faces lc == faces rc = Just (sub current lb rb >> glueCases sub current lc rc)
    congruent _ sub current (GlueIn lb lc lv) (GlueIn rb rc rv)
      | faces [(face, ty, equivalence) | (face, ty, equivalence, _) <- lc] == faces [(face, ty, equivalence) | (face, ty, equivalence, _) <- rc] =
          Just do
            sub current lb rb
            glueCases sub current [(face, ty, equivalence) | (face, ty, equivalence, _) <- lc] [(face, ty, equivalence) | (face, ty, equivalence, _) <- rc]
            zipWithM_ (\(_, _, _, left) (_, _, _, right) -> sub current left right) lc rc
            sub current lv rv
    congruent spine sub current (Unglue lb lc lv) (Unglue rb rc rv) | faces lc == faces rc = Just (sub current lb rb >> glueCases sub current lc rc >> spine current lv rv)
    congruent _ _ _ _ _ = Nothing
    faces cases = [face | (face, _, _) <- cases]
    glueCases sub current = zipWithM_ \(_, ty, equivalence) (_, otherTy, otherEquivalence) -> sub current ty otherTy >> sub current equivalence otherEquivalence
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
    glueEta current base cases inner other flipped = do
      let oriented left right = if flipped then compareTerms current right left else compareTerms current left right
      oriented inner (Unglue base [(face, ty, equivalence) | (face, ty, equivalence, _) <- cases] other)
      forM_ cases \(equations, _, _, side) -> do
        face <- faceWith (kernelChecking globals) current equations
        forM_ face \solved -> do
          restricted <- restrictWith (kernelChecking globals) current solved
          sideValue <- evaluate globals restricted side
          otherValue <- evaluate globals restricted other
          if flipped then convert globals restricted otherValue sideValue else convert globals restricted sideValue otherValue
    intervalEnd = \case
      IntervalZero -> True
      IntervalOne -> True
      _ -> False
    pathExpansion body path = PathApply (shiftTerm 1 path) (Local 0) (endpoint IntervalZero) (endpoint IntervalOne)
      where
        endpoint point = shiftTerm 1 (substituteTerm point body)

canonicalFields :: [(String, a)] -> Bool
canonicalFields fields = and (zipWith (<) names (drop 1 names))
  where
    names = map fst fields

-- direct hole equations are substituted; max constraints are retained rather
-- than choosing one of their branches. exported constraints qualify generalised
-- parameters and are rechecked at every global application. a definition's
-- holes that its type lacketh take their least values, so a proof doth not
-- export the parameters of every constant it useth, and a type doth not carry
-- levels no use of it can name: each would be a fresh hole at every occurrence,
-- and two unfoldings of one type would differ in all of them.
--
-- the first @written@ parameters are levels the source wrote; a hole never
-- taketh one of their indices, even where a group member nameth only some.
generalise :: Int -> Term -> Term -> [Constraint] -> Either String Inferred
generalise written term annotation constraints = do
  (universes, assumptions, terms) <- generaliseFrom written [annotation] [term, annotation] constraints
  case terms of
    [body, ty] -> pure (Inferred universes assumptions body ty)
    _ -> Left "invalid universe generalisation result"

-- holes outside the kept terms are lowered where 'U.leastHoles' alloweth;
-- every other hole becometh a parameter. a mutually scoped declaration group
-- shareth one substitution, keeping its signatures and self references aligned.
generaliseKeeping :: [Term] -> [Term] -> [Constraint] -> Either String (Int, [Constraint], [Term])
generaliseKeeping = generaliseFrom 0

generaliseFrom :: Int -> [Term] -> [Term] -> [Constraint] -> Either String (Int, [Constraint], [Term])
generaliseFrom written kept terms constraints = do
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
      base = maximum (written : map (+ 1) parameters)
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
