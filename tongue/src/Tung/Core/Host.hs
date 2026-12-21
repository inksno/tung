-- | host bindings in the core. a host declaration bindeth one key of the
-- shared catalogue, 'Tung.Primitive.hostBindings', to a kernel-checked type
-- that matcheth its catalogued signature.
--
-- consistency: the standard model readeth each primitive type as its runtime
-- set, each pure host function as its total definition, and each effect type as
-- a one-element set. host constants therefore cannot inhabit an empty type;
-- `sorry` is the one reported exception. no constant extracteth the result of an
-- effect, and a `fast` fixpoint stayeth opaque. pure host functions compute
-- only on literal arguments.
module Tung.Core.Host
  ( defineHost,
    defineFixpoint,
    effectInputs,
    primitiveDefinitions,
    sorrySymbol,
    literalCaseSymbol,
    unitSymbol,
    onlySymbol,
    pairSymbol,
    pairConstructorSymbol,
    matchMain,
  )
where

import Control.Monad (foldM, forM_, unless, void, when)
import Data.List (elemIndex, find, isSuffixOf, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Set qualified as Set
import System.FilePath (splitDirectories)
import Tung.Core.Check qualified as K
import Tung.Core.Inductive qualified as I
import Tung.Core.Literal (hostTypeSymbol, literalTypeNames)
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..), inductionSymbol)
import Tung.Primitive (HostBinding (..), HostDataSchema (..), HostSignature (..), HostType (..), coerceEquivalenceId, equivalenceConstructorId, equivalenceId, findForeignBinding, hostDataSchemas, integerNegativeId, integerPositiveId, modelSource, naturalSuccessorId, naturalZeroId, oneName, opaqueTypeFamilyNames, pureOperation)

-- primitive types and `sorry` precede every module. host value types live in
-- the base universe, so literals carry no levels. `sorry` inhabiteth every type;
-- it is the one reported assumption, and running it faileth.
primitiveDefinitions :: Globals
primitiveDefinitions =
  Map.union (Map.unions [numberDefinitions, tupleDefinitions, pathDefinitions, equivalenceDefinitions]) . Map.fromList $
    [(SymbolId PrimitiveModule name, Definition 0 [] (Sort LZero) (Host name Nothing)) | name <- literalTypeNames, name `notElem` ["ℕ", "ℤ"]]
      ++ [(SymbolId PrimitiveModule name, Definition 1 [] (Pi Explicit (Sort (LParam 0)) (Sort (LParam 0))) (Host name Nothing)) | name <- opaqueTypeFamilyNames]
      ++ [ (sorrySymbol, Definition 1 [] (Pi Implicit (Sort (LParam 0)) (Local 0)) (Host "sorry" Nothing)),
           -- `[@α: *; @β; x: α; k: α; yes: β; no: β; β]` chooseth `yes` when the
           -- literals `x` and `k` are equal. literal patterns compile to it.
           (literalCaseSymbol, Definition 1 [] literalCaseType (Host "literal_case" Nothing))
         ]
  where
    literalCaseType =
      Pi Implicit (Sort LZero) . Pi Implicit (Sort (LParam 0)) $
        Pi Explicit (Local 1) (Pi Explicit (Local 2) (Pi Explicit (Local 2) (Pi Explicit (Local 3) (Local 4))))

-- `ℕ` is an inductive family with `0` and `next`, and `ℤ` one with
-- `nonnegative` and `next_negative` over `ℕ`. each is checked like any
-- other and eliminated by `unbuild`. literals represent their values; the
-- normaliser and the runner read a literal as its constructors.
numberDefinitions :: Globals
numberDefinitions = family integer [(integerPositiveId, fromNatural), (integerNegativeId, fromNatural)] (family natural [(naturalZeroId, Global natural []), (naturalSuccessorId, Pi Explicit (Global natural []) (Global natural []))] Map.empty)
  where
    natural = SymbolId PrimitiveModule "ℕ"
    integer = SymbolId PrimitiveModule "ℤ"
    fromNatural = Pi Explicit (Global natural []) (Global integer [])
    family name constructors globals =
      case I.inferInductive (K.Environment globals) name (inductionSymbol name) 0 (Sort LZero) constructors [] of
        Right (K.Environment extended) -> extended
        Left message -> error ("invalid primitive " ++ symbolName name ++ ": " ++ message)

sorrySymbol, literalCaseSymbol, unitSymbol, onlySymbol, pairSymbol, pairConstructorSymbol, pathSymbol, transportSymbol, coerceSymbol :: SymbolId
sorrySymbol = SymbolId PrimitiveModule "sorry"
literalCaseSymbol = SymbolId PrimitiveModule "literal_case"
unitSymbol = SymbolId PrimitiveModule "#unit"
onlySymbol = SymbolId PrimitiveModule "#only"
pairSymbol = SymbolId PrimitiveModule "#pair"
pairConstructorSymbol = SymbolId PrimitiveModule "#pair_of"
pathSymbol = SymbolId PrimitiveModule "path"
transportSymbol = SymbolId PrimitiveModule "transport"
coerceSymbol = SymbolId PrimitiveModule "coerce"

-- `#unit` and `#pair` are internal one-constructor families with η that
-- course-of-values recursion packeth its descendant tuples into. `#` keepeth
-- their names out of source scope; the kernel checketh them as any other
-- inductive family.
tupleDefinitions :: Globals
tupleDefinitions =
  case I.defineInductive K.emptyEnvironment unitDeclaration >>= (`I.defineInductive` pairDeclaration) of
    Right (K.Environment defined) -> defined
    Left message -> error ("invalid primitive tuple: " ++ message)
  where
    first = Sort (LParam 0)
    second = Sort (LParam 1)
    unitDeclaration =
      I.InductiveDeclaration unitSymbol (inductionSymbol unitSymbol) 0 1 [] first [(onlySymbol, Global unitSymbol [LParam 0])]
    pairDeclaration =
      I.InductiveDeclaration
        pairSymbol
        (inductionSymbol pairSymbol)
        2
        2
        []
        (Pi Explicit first (Pi Explicit second (Sort (LMax (LParam 0) (LParam 1)))))
        [ ( pairConstructorSymbol,
            Pi Implicit first . Pi Implicit second . Pi Explicit (Local 1) . Pi Explicit (Local 1) $
              Apply Explicit (Apply Explicit (Global pairSymbol [LParam 0, LParam 1]) (Local 3)) (Local 2)
          )
        ]

-- `path: [α: [𝕀; *]; 0 α; 1 α; *]` nameth the kernel's dependent path
-- type, `coerce: [α: [𝕀; *]; r: 𝕀; s: 𝕀; r α; s α]` its coercion, and
-- `transport: [α: [𝕀; *]; 0 α; 1 α]` coercion from zero to one, so each is
-- written as any other application. they are ordinary checked definitions,
-- not trusted constants.
pathDefinitions :: Globals
pathDefinitions = case foldM define K.emptyEnvironment [(pathSymbol, pathBody, pathType), (transportSymbol, transportBody, transportType), (coerceSymbol, coerceBody, coerceType)] of
  Right (K.Environment defined) -> defined
  Left message -> error ("invalid cubical primitive: " ++ message)
  where
    define environment (name, body, ty) = K.defineInferred environment name (K.Inferred 1 [] body ty)
    family = Pi Explicit Interval (Sort (LParam 0))
    at index point = Apply Explicit (Local index) point
    pathType = Pi Explicit family (Pi Explicit (at 0 IntervalZero) (Pi Explicit (at 1 IntervalOne) (Sort (LParam 0))))
    pathBody = Lambda Explicit family (Lambda Explicit (at 0 IntervalZero) (Lambda Explicit (at 1 IntervalOne) (Path (at 3 (Local 0)) (Local 1) (Local 0))))
    transportType = Pi Explicit family (Pi Explicit (at 0 IntervalZero) (at 1 IntervalOne))
    transportBody = Lambda Explicit family (Lambda Explicit (at 0 IntervalZero) (Coerce (at 2 (Local 0)) IntervalZero IntervalOne (Local 0)))
    coerceType = Pi Explicit family (Pi Explicit Interval (Pi Explicit Interval (Pi Explicit (at 2 (Local 1)) (at 3 (Local 1)))))
    coerceBody = Lambda Explicit family (Lambda Explicit Interval (Lambda Explicit Interval (Lambda Explicit (at 2 (Local 1)) (Coerce (at 4 (Local 0)) (Local 2) (Local 1) (Local 0)))))

-- `α ≃ β` is an equivalence as glue types compute with it: a function with
-- contractible fibres, each fibre over `b` a point `a` with a path from `b`
-- to `a f`. its one constructor `equivalent` taketh the function, the
-- centre of each fibre, the centre's path, and the contraction of every
-- fibre to the centre, as a path of points and the square of their paths:
--
-- > function: [α; β], center: [β; α],
-- > center_path: [b: β; {_ ^ β} path b ((b center) function)],
-- > contract: [b: β; a: α; p: {_ ^ β} path b (a function); {_ ^ α} path (b center) a],
-- > contract_path: [b: β; a: α; p: {_ ^ β} path b (a function);
-- >   {i ^ {_ ^ β} path b ((i (b contract a p)) function)} path (b center_path) p]
equivalenceDefinitions :: Globals
equivalenceDefinitions = case I.defineInductive K.emptyEnvironment declaration >>= \environment -> K.defineInferred environment coerceEquivalenceId coerceEquivalence of
  Right (K.Environment defined) -> defined
  Left message -> error ("invalid primitive ≃: " ++ message)
  where
    -- each side hath its own universe, so an equivalence may join a type
    -- with one a universe higher, as univalence's doth.
    first = Sort (LParam 0)
    second = Sort (LParam 1)
    declaration = I.InductiveDeclaration equivalenceId (inductionSymbol equivalenceId) 2 2 [] (Pi Explicit first (Pi Explicit second (Sort (LMax (LParam 0) (LParam 1))))) [(equivalenceConstructorId, constructor)]
    apply function argument = Apply Explicit function argument
    function = Pi Explicit (Local 1) (Local 1)
    center = Pi Explicit (Local 1) (Local 3)
    centerPath = Pi Explicit (Local 2) (Path (Local 4) (Local 0) (apply (Local 2) (apply (Local 1) (Local 0))))
    contract = Pi Explicit (Local 3) (Pi Explicit (Local 5) (Pi Explicit (Path (Local 6) (Local 1) (apply (Local 4) (Local 0))) (Path (Local 8) (apply (Local 4) (Local 2)) (Local 1))))
    contractPath =
      Pi Explicit (Local 4) . Pi Explicit (Local 6) . Pi Explicit (Path (Local 7) (Local 1) (apply (Local 5) (Local 0))) $
        Path
          (Path (Local 9) (Local 3) (apply (Local 7) (PathApply (apply (apply (apply (Local 4) (Local 3)) (Local 2)) (Local 1)) (Local 0) (apply (Local 6) (Local 3)) (Local 2))))
          (apply (Local 4) (Local 2))
          (Local 0)
    result = apply (apply (Global equivalenceId [LParam 0, LParam 1]) (Local 6)) (Local 5)
    constructor = Pi Implicit first . Pi Implicit second . Pi Explicit function . Pi Explicit center . Pi Explicit centerPath . Pi Explicit contract . Pi Explicit contractPath $ result

-- `coerce_≃: [α: [𝕀; *]; r: 𝕀; s: 𝕀; r α ≃ s α]` is coercion from `r` to
-- `s` as an equivalence, after ABCFHL: its function is the coercion, and each
-- later field is the identity equivalence's, coerced from `r` to `s` along
-- the line of that field's type for coercion to each point. coercion from a
-- point to itself is the identity, so at `r` each line is the identity
-- equivalence's field type. it is an ordinary checked definition, which
-- composition in a universe glueth by.
coerceEquivalence :: K.Inferred
coerceEquivalence = K.Inferred 1 [] (body 0) (signature 0)
  where
    level = LParam 0
    signature = pi line \α -> pi interval \r -> pi interval \s -> equivalence (α `at` r) (α `at` s)
    body = lam line \α -> lam interval \r -> lam interval \s ->
      let ty = (α `at`)
          start = ty r
          -- each field for coercion to `j`.
          function j = lam start \x -> coerce ty r j x
          center j = coerce (\k -> pi (ty k) \_ -> start) r j (lam start id)
          centerPath j =
            coerce (\k -> pi (ty k) \b -> path (const (ty k)) b (function k `apply` (center k `apply` b))) r j $
              lam start \b -> pathLam (const b)
          contractType k b a = pi (path (const (ty k)) b (function k `apply` a)) \_ -> path (const start) (center k `apply` b) a
          contract j = coerce (\k -> pi (ty k) \b -> pi start \a -> contractType k b a) r j (lam start \b -> lam start \a -> lam (path (const start) b a) id)
          contractPath j =
            coerce
              ( \k -> pi (ty k) \b -> pi start \a -> pi (path (const (ty k)) b (function k `apply` a)) \p ->
                  path (\i -> path (const (ty k)) b (function k `apply` pathApply (contract k `apply` b `apply` a `apply` p) i (center k `apply` b) a)) (centerPath k `apply` b) p
              )
              r
              j
              (lam start \b -> lam start \a -> lam (path (const start) b a) \p -> meet start b a p)
       in foldl apply (const (Global equivalenceConstructorId [level, level]) `implicit` start `implicit` ty s) (map ($ s) [function, center, centerPath, contract, contractPath])
    -- terms built by levels: a builder taketh the depth it standeth at.
    var bound depth = Local (depth - bound - 1)
    binder former domain scope depth = former (domain depth) (scope (var depth) (depth + 1))
    scoped scope depth = scope (var depth) (depth + 1)
    lam = binder (Lambda Explicit)
    pi = binder (Pi Explicit)
    line = pi interval \_ -> const (Sort level)
    interval = const Interval
    at function point depth = Apply Explicit (function depth) (point depth)
    apply = at
    implicit function argument depth = Apply Implicit (function depth) (argument depth)
    equivalence first second depth = Apply Explicit (Apply Explicit (Global equivalenceId [level, level]) (first depth)) (second depth)
    path family left right depth = Path (scoped family depth) (left depth) (right depth)
    pathLam scope depth = PathLambda (scoped scope depth)
    pathApply p point left right depth = PathApply (p depth) (point depth) (left depth) (right depth)
    coerce family from to value depth = Coerce (scoped family depth) (from depth) (to depth) (value depth)
    compose ty from to cases base depth = Compose (ty depth) (from depth) (to depth) [([(left depth, right depth) | (left, right) <- face], scoped side depth) | (face, side) <- cases] (base depth)
    zero = const IntervalZero
    one = const IntervalOne
    -- the square of `p` at the meet of two points, as `type/path.tung`'s
    -- `meet` buildeth it: standing at `b` where either point is zero, and
    -- filling `p` up to the other where one is one.
    meet ty b a p = pathLam \i -> pathLam \j ->
      let fill target = \k -> compose ty zero target [([(k, zero)], const b), ([(k, one)], \l -> pathApply p l b a)] b
       in compose ty zero one [([(i, zero)], const b), ([(j, zero)], const b), ([(i, one)], fill j), ([(j, one)], fill i)] b

-- a model is a checked tung definition of the same type that conversion
-- unfoldeth when an input is not a literal; the runner keepeth the native
-- operation. only a pure operation can have one.
defineHost :: K.Environment -> SymbolId -> String -> Maybe SymbolId -> K.Inferred -> Either String K.Environment
defineHost environment@(K.Environment globals) name key model signature@K.Inferred {..} = do
  K.requireNew globals name
  HostBinding {hostSignature} <- maybe (Left ("unknown host key '" ++ key ++ "'")) pure (findForeignBinding key)
  when (any (isHost key . definitionBody) (Map.elems globals)) (Left ("host key '" ++ key ++ "' is already bound"))
  K.validateTypeAnnotation environment "host annotation is not a type" signature
  -- validation checked the annotation; raw normalisation is now safe.
  ty <- N.normalise globals 0 inferredTerm
  unless (matches hostSignature ty) (Left ("host key '" ++ key ++ "' requireth a different type"))
  validateHostData globals hostSignature
  forM_ model \symbol -> do
    when (isNothing (pureOperation key)) (Left ("host key '" ++ key ++ "' is not a pure operation, so it cannot have a model"))
    unless (any (catalogued (symbolModule name)) (modelSource key)) $
      Left (maybe ("host key '" ++ key ++ "' hath no trusted model") (\source -> "the model of host key '" ++ key ++ "' belongeth to " ++ source) (modelSource key))
    Definition {definitionUniverses, definitionType, definitionBody} <- maybe (Left "unknown model") pure (Map.lookup symbol globals)
    case definitionBody of
      Transparent _ -> pure ()
      _ -> Left "a model must be a let definition"
    unless (definitionUniverses == inferredUniverses) (Left "a model must have the binding's universe parameters")
    modelType <- N.normalise globals 0 definitionType
    unless (modelType == ty) (Left "a model must have the binding's type")
  pure (K.Environment (Map.insert name (Definition inferredUniverses inferredConstraints ty (Host key model)) globals))
  where
    isHost wanted (Host actual _) = wanted == actual
    isHost _ _ = False
    -- a library file checked by itself, as in an editor, is named by its
    -- full path.
    catalogued (SourceModule path) source = splitDirectories source `isSuffixOf` splitDirectories path
    catalogued _ _ = False

-- a canonical name alone doth not establish its runtime representation. check
-- the nominal schema and its dependencies before a host can produce values.
-- the visited set stopth recursive schemas, such as list, from looping.
validateHostData :: Globals -> HostSignature -> Either String ()
validateHostData globals HostSignature {..} = void (types Set.empty (hostArguments ++ [hostResult]))
  where
    types = foldM validate
    validate seen = \case
      HostVar _ -> pure seen
      HostCon name -> family seen name
      HostApp name arguments -> family seen name >>= \checked -> types checked arguments
      HostArrow arguments result -> types seen (arguments ++ [result])
    family seen name = case find ((== name) . hostDataType) hostDataSchemas of
      Nothing -> pure seen
      Just _ | Set.member name seen -> pure seen
      Just HostDataSchema {..} -> do
        let invalid = Left ("host data '" ++ name ++ "' requireth its catalogued constructors")
        symbol <- maybe invalid pure (hostTypeSymbol name)
        Definition {definitionType, definitionBody} <- maybe invalid pure (Map.lookup symbol globals)
        info <- case definitionBody of
          TypeConstructor info -> pure info
          _ -> invalid
        let actualConstructors = map fst (inductiveConstructorInfo info)
        normal <- N.normalise globals 0 definitionType
        unless
          ( inductiveParameterCount info == length hostDataParameters
              && null (inductiveIndexPlicities info)
              && sort actualConstructors == sort (map fst hostDataConstructors)
              && parameterKinds (length hostDataParameters) normal
          )
          invalid
        forM_ hostDataConstructors \(constructor, signature) -> do
          index <- maybe invalid pure (elemIndex constructor actualConstructors)
          Definition {definitionType, definitionBody} <- maybe invalid pure (Map.lookup constructor globals)
          case definitionBody of
            DataConstructor owner position | owner == symbol && position == index -> pure ()
            _ -> invalid
          normal <- N.normalise globals 0 definitionType
          unless (matches signature normal) invalid
        types (Set.insert name seen) (concatMap (\(_, HostSignature {..}) -> hostArguments ++ [hostResult]) hostDataConstructors)
    parameterKinds 0 (Sort _) = True
    parameterKinds count (Pi Explicit (Sort _) result) | count > 0 = parameterKinds (count - 1) result
    parameterKinds _ _ = False

-- a fixpoint may name itself without bound, so its type must end in an effect
-- after its inputs. the standard model readeth every effect type, and so every
-- function into one, as a one-element set, so a fixpoint inhabiteth no empty
-- type. conversion never unfoldeth it, so normalisation terminateth.
defineFixpoint :: K.Environment -> SymbolId -> K.Inferred -> Either String K.Environment
defineFixpoint (K.Environment globals) name result@K.Inferred {..} = do
  K.requireNew globals name
  -- validation readeth no arity; the inputs are counted once the type is checked.
  let environment arity = K.Environment (Map.insert name (Definition inferredUniverses inferredConstraints inferredType (Fixpoint arity inferredTerm)) globals)
  K.validate (environment 0) result
  arity <- N.normalise globals 0 inferredType >>= maybe (Left "a fast declaration's type must end in an effect") Right . effectInputs
  pure (environment arity)

-- the inputs of a normal type before the effect it endeth in.
effectInputs :: Term -> Maybe Int
effectInputs = \case
  Pi _ _ codomain -> (+ 1) <$> effectInputs codomain
  Apply Explicit (Global symbol _) _ | symbol == SymbolId PrimitiveModule "effect" -> Just 0
  _ -> Nothing

-- main must be an effect of the library unit type.
matchMain :: Globals -> Term -> Either String ()
matchMain globals ty = do
  normal <- N.normalise globals 0 ty
  unless (matches (HostSignature [] [] (HostApp "effect" [HostCon oneName])) normal) (Left "main requireth a unit effect type")

-- a normal type matcheth a signature when its implicit type inputs, explicit
-- inputs, and result agree. data types match by declaration; universe levels
-- are not constrained, as the model existeth at every universe.
matches :: HostSignature -> Term -> Bool
matches HostSignature {..} = quantified [] hostVariables
  where
    quantified bound (variable : rest) (Pi Implicit (Sort _) body) = quantified (variable : bound) rest body
    quantified bound [] ty = function bound 0 hostArguments hostResult ty
    quantified _ _ _ = False
    -- explicit inputs are unnamed: no later type dependeth on them.
    function bound depth (argument : rest) result (Pi Explicit domain codomain) =
      hostType bound depth argument domain && function bound (depth + 1) rest result codomain
    function bound depth [] result ty = hostType bound depth result ty
    function _ _ _ _ _ = False
    hostType bound depth expected actual = case expected of
      HostVar variable | Local index <- actual -> fmap (+ depth) (elemIndex variable bound) == Just index
      HostCon typeName | Global symbol _ <- actual -> hostTypeSymbol typeName == Just symbol
      HostApp typeName arguments
        | (Global symbol _, actuals) <- termSpine actual,
          all ((== Explicit) . fst) actuals,
          length arguments == length actuals ->
            hostTypeSymbol typeName == Just symbol && and (zipWith (hostType bound depth) arguments (map snd actuals))
      HostArrow arguments result -> function bound depth arguments result actual
      _ -> False
