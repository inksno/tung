-- closed examples exercise dependent typing independently of source elaboration.
module Test.Core (group) where

import Control.Monad (foldM)
import Data.Either (isRight)
import Test.Harness (Test, expect, expectEq, propertyTest)
import Test.QuickCheck qualified as QuickCheck
import Test.Support
import Tung.Core
import Tung.Source (universeConflict, universeLeast)

group :: IO [Test]
group = pure (typingTests ++ reductionTests ++ globalTests ++ kernelTests ++ pathTests ++ universeTests)

typingTests :: [Test]
typingTests =
  [ expectEq "a type is a term" (Right (sort 1)) (inferredType <$> infer emptyEnvironment (sort 0)),
    expectEq "a universe annotation hole is inferred" (Right (0, sort 1, [])) $ do
      result <- check emptyEnvironment (sort 0) (Sort (LMeta 0))
      pure (inferredUniverses result, inferredType result, inferredConstraints result),
    expectEq "identity retaineth its bound type" (Right identityType) (inferredType <$> infer emptyEnvironment identity),
    expectEq "application substituteth its result type" (Right (Pi Explicit (sort 0) (sort 0))) (inferredType <$> infer emptyEnvironment (Apply Explicit identity (sort 0))),
    rejectContaining "a universe cannot contain itself" "inconsistent universe constraints" (check emptyEnvironment (sort 0) (sort 0)),
    rejectContaining "inferred universes cannot contain themselves" "inconsistent universe constraints" (check emptyEnvironment (Sort (LMeta 0)) (Sort (LMeta 0))),
    rejectContaining "closed terms have no local variable" "unbound variable" (infer emptyEnvironment (Local 0)),
    rejectContaining "negative local indices are invalid" "unbound variable" (infer emptyEnvironment (Local (-1))),
    rejectContaining "a function domain must be a type" "annotation is not a type" (infer emptyEnvironment (Lambda Explicit identity (Local 0))),
    rejectContaining "a product result must be a type" "annotation is not a type" (infer emptyEnvironment (Pi Explicit (sort 0) (Lambda Explicit (Local 0) (Local 0)))),
    rejectContaining "application respecteth argument visibility" "implicit and explicit arguments do not match" (infer emptyEnvironment (Apply Implicit identity (sort 0))),
    rejectContaining "checking respecteth binder visibility" "cannot unify normal forms" (check emptyEnvironment identity (Pi Implicit (sort 1) (Pi Explicit (Local 0) (Local 1))))
  ]

reductionTests :: [Test]
reductionTests =
  [ expectEq "beta reduction avoideth capture beneath a binder" (Right nestedIdentity) (normalise emptyEnvironment betaUnderBinder),
    expectEq "let reduction avoideth capture beneath a binder" (Right nestedIdentity) (normalise emptyEnvironment letUnderBinder),
    expectEq "a let preserveth its outer type binding" (Right (Pi Implicit (sort 1) (Pi Explicit (Local 0) (Local 1)), Lambda Implicit (sort 1) (Lambda Explicit (Local 0) (Local 0)))) $ do
      result <- infer emptyEnvironment dependentLet
      normal <- normalise emptyEnvironment dependentLet
      pure (inferredType result, normal),
    expectEq "a type reduceth its argument" (Right (Lambda Explicit (sort 0) (Local 0))) (normalise emptyEnvironment (Apply Explicit identity (sort 0))),
    rejectContaining "normalisation rejecteth an ill-typed term" "application requireth a function" (normalise emptyEnvironment (Apply Explicit (sort 0) (sort 0))),
    rejectContaining "omega is rejected before evaluation" "application requireth a function" (normalise emptyEnvironment (Apply Explicit omega omega))
  ]
  where
    nestedIdentity = Lambda Explicit (sort 1) (Lambda Explicit (sort 1) (Local 1))
    betaUnderBinder = Lambda Explicit (sort 1) (Apply Explicit nestedIdentity (Local 0))
    letUnderBinder = Lambda Explicit (sort 1) (Let (sort 1) (Local 0) (Lambda Explicit (sort 1) (Local 1)))
    dependentLet = Lambda Implicit (sort 1) (Let (sort 1) (Local 0) (Lambda Explicit (Local 0) (Local 0)))
    omega = Lambda Explicit (sort 0) (Apply Explicit (Local 0) (Local 0))

globalTests :: [Test]
globalTests =
  [ expectEq "global aliases reduce transitively" (Right (sort 0)) $ do
      first <- define emptyEnvironment (name "first") Nothing (sort 0)
      second <- define first (name "second") (Just (sort 1)) (Global (name "first") [])
      normalise second (Global (name "second") []),
    expectEq "one polymorphic definition supporteth different universes" (Right (Lambda Explicit (sort 0) (Local 0), sort 0)) $ do
      environment <- polymorphicEnvironment
      lower <- normalise environment (Apply Implicit (Global (name "identity") [level 1]) (sort 0))
      higher <- normalise environment (Apply Explicit (Apply Implicit (Global (name "identity") [level 2]) (sort 1)) (sort 0))
      pure (lower, higher),
    expectEq "products retain the maximum of inuniverses" (Right (sort 3)) $ do
      environment <- define emptyEnvironment (name "arrow") Nothing (Pi Explicit (Sort (LMeta 0)) (Sort (LMeta 1)))
      inferredType <$> infer environment (Global (name "arrow") [level 0, level 2]),
    expectEq "folded carriers retain global universe arguments" (Right [True, False]) $ do
      environment <- defineInductive emptyEnvironment (InductiveDeclaration (name "carrier") (name "carrier_induction") 0 1 [] (Sort (LParam 0)) [(name "value", Global (name "carrier") [LParam 0])])
      pure [isRight (check environment (Global (name "value") [level 0]) (Global (name "carrier") [level index])) | index <- [0, 1]],
    -- the body's own level is the maximum of the annotation's, so `maximum`
    -- keepeth only those two.
    expectEq "constrained globals accept universe inference holes" (Right 2) $ do
      environment <- define emptyEnvironment (name "maximum") (Just maximumAnnotation) (Sort (LMeta 0))
      inferredUniverses <$> infer environment (Global (name "maximum") [LMeta 0, LMeta 1]),
    rejectContaining "unknown definitions are rejected" "unknown definition" (infer emptyEnvironment (Global (name "unknown") [])),
    rejectContaining "self-reference cannot define a recursive global" "unknown definition" (define emptyEnvironment (name "loop") Nothing (Global (name "loop") [])),
    rejectContaining "definitions cannot replace an existing identity" "duplicate definition" $ do
      environment <- define emptyEnvironment (name "fixed") Nothing (sort 0)
      define environment (name "fixed") Nothing (Global (name "fixed") []),
    rejectContaining "global universe arity is checked" "wrong number of universe arguments" $ do
      environment <- polymorphicEnvironment
      infer environment (Global (name "identity") [])
  ]

kernelTests :: [Test]
kernelTests =
  [ expectEq "inference generaliseth universe holes" (Right 1) (inferredUniverses <$> infer emptyEnvironment (Sort (LMeta 0))),
    expectEq "maximum inference doth not guess an is branch" (Right (2, Sort (LMax (LParam 0) (LParam 1)), False)) $ do
      result <- check emptyEnvironment (Sort (LMeta 0)) maximumAnnotation
      pure (inferredUniverses result, inferredTerm result, universeEntails (inferredConstraints result) (LevelEqual (LParam 0) (LParam 1))),
    expectEq "a maximum bounded by a constant forceth its holes to zero" (Right (0, [], Sort (level 1))) $ do
      result <- check emptyEnvironment (sort 0) maximumAnnotation
      pure (inferredUniverses result, inferredConstraints result, inferredType result),
    accepts "the kernel independently accepteth a constrained universe judgement" (validate emptyEnvironment constrained),
    expectEq "a value's own universe holes take their least values; a type keepeth its holes" (Right [(0, [], Just lowered), (1, [LevelBelow (level 2) (LParam 0)], Nothing)]) $ do
      environment <- defineInductive emptyEnvironment (InductiveDeclaration (name "wrap") (name "wrap_induction") 0 2 [LevelBelow (LSucc (LParam 1)) (LParam 0)] (Sort (LParam 0)) [(name "wrap_make", Pi Explicit (Sort (LParam 1)) (Global (name "wrap") [LParam 0, LParam 1]))])
      value <- infer environment (passing [LMeta 0, LMeta 1])
      family <- infer environment (Global (name "wrap") [LMeta 0, level 1])
      pure [(inferredUniverses result, inferredConstraints result, term) | (result, term) <- [(value, Just (inferredTerm value)), (family, Nothing)]],
    -- `tower` is thirty nested `double`s; its normal form hath 2^30 nodes, so
    -- only a comparison that leaveth equal parts folded endeth.
    accepts "conversion compareth folded parts and unfoldeth only the pair that differeth" $ do
      start <- carrierEnvironment
      environment <- foldM (\current (symbol, annotation, body) -> define current (name symbol) (Just annotation) body) start folding
      let pair a = Apply Explicit (Apply Explicit (Global (name "pair") []) a)
          tower = Global (name "tower") []
      check environment (Lambda Explicit (pair tower carrier) (Local 0)) (Pi Explicit (pair tower (Apply Explicit (Global (name "same") []) carrier)) (pair tower carrier)),
    rejectContaining "the kernel requireth evidence for universe is" "unproved universe constraint in core" (validate emptyEnvironment constrained {inferredConstraints = []}),
    rejectContaining "the kernel rejecteth unresolved holes" "unresolved universe inference hole" (validate emptyEnvironment constrained {inferredTerm = Sort (LMeta 0)}),
    rejectContaining "the kernel rejecteth unresolved term inference holes" "unresolved term inference hole in core" (validate emptyEnvironment (Inferred 0 [] (Meta 0 []) (sort 0))),
    rejectContaining "the kernel rejecteth out-of-scope universe parameters" "unbound universe parameter" (validate emptyEnvironment constrained {inferredUniverses = 1}),
    rejectContaining "inconsistent assumptions cannot justify a judgement" "inconsistent universe constraints" (validate emptyEnvironment constrained {inferredConstraints = [LevelEqual (LParam 0) (LSucc (LParam 0))]}),
    rejectContaining "the kernel checketh the claimed type" "inconsistent universe constraints" (validate emptyEnvironment (Inferred 0 [] (sort 0) (sort 0))),
    rejectContaining "a judgement hath no negative count of universes" "negative universe parameter count" (validate emptyEnvironment (Inferred (-1) [] (sort 0) (sort 1))),
    rejectContaining "a literal cannot claim another type" "a literal requireth the primitive ℤ type" (infer emptyEnvironment (Literal (name "mine") (IntegerValue 1)))
  ]
  where
    constrained = Inferred 2 [LevelEqual (LSucc (LParam 0)) (LParam 1)] (Sort (LParam 0)) (Sort (LParam 1))
    -- the identity's type lacketh the wrapper's levels; only `1 + 1 <= ?0` boundeth ?0.
    passing levels = Apply Explicit (Lambda Explicit (Global (name "wrap") levels) identity) (Apply Explicit (Global (name "wrap_make") levels) (sort 0))
    lowered = passing [level 2, level 1]
    carrierEnvironment = defineInductive emptyEnvironment (InductiveDeclaration (name "carrier") (name "carrier_induction") 0 0 [] (sort 0) [(name "value", Global (name "carrier") [])])
    carrier = Global (name "carrier") []
    endo = Pi Explicit (sort 0) (sort 0)
    folding =
      [ ("double", endo, Lambda Explicit (sort 0) (Pi Explicit (Local 0) (Local 1))),
        ("same", endo, Lambda Explicit (sort 0) (Local 0)),
        ("pair", Pi Explicit (sort 0) endo, Lambda Explicit (sort 0) (Lambda Explicit (sort 0) (Pi Explicit (Local 1) (Local 1)))),
        ("tower", sort 0, iterate (Apply Explicit (Global (name "double") [])) carrier !! 30)
      ]

-- paths of cubical type theory. the binders are `A`, `a`, `b`, and a path
-- `p` from `a` to `b`, so an interval variable bound inside is `Local 0`.
pathTests :: [Test]
pathTests =
  [ expectEq "a constant path is reflexivity" (Right (Pi Explicit (sort 0) (Pi Explicit (Local 0) (Path (Local 2) (Local 0) (Local 0))))) $
      inferredType <$> infer emptyEnvironment (Lambda Explicit (sort 0) (Lambda Explicit (Local 0) (PathLambda (Local 1)))),
    expectEq "a path at an endpoint is that endpoint" (Right (overPath (Local 2))) $
      normalise emptyEnvironment (overPath (PathApply (Local 0) IntervalZero (Local 2) (Local 1))),
    accepts "paths prove function extensionality" $
      check emptyEnvironment extensionality extensionalityType,
    rejectContaining "the interval is not a type" "not a type" (infer emptyEnvironment (Lambda Explicit IntervalZero (Local 0))),
    rejectContaining "an interval variable doth not leave its path" "only the input of a function" (infer emptyEnvironment (PathLambda (Local 0))),
    rejectContaining "a path's endpoints are its body's" "cannot unify normal forms" $
      check emptyEnvironment (Lambda Explicit (sort 0) (Lambda Explicit (Local 0) (Lambda Explicit (Local 1) (PathLambda (Local 2))))) (Pi Explicit (sort 0) (Pi Explicit (Local 0) (Pi Explicit (Local 1) (Path (Local 3) (Local 1) (Local 0))))),
    rejectContaining "a path is applied at an interval value" "interval value is required" (infer emptyEnvironment (overPath (PathApply (Local 0) (Local 2) (Local 2) (Local 1)))),
    rejectContaining "a path application nameth its type's endpoints" "cannot unify normal forms" (infer emptyEnvironment (overPath (PathApply (Local 0) IntervalZero (Local 1) (Local 1)))),
    rejectContaining "only a path is applied at an interval value" "requireth a path" (infer emptyEnvironment (overPath (PathLambda (PathApply (Local 3) (Local 0) (Local 3) (Local 3))))),
    expectEq "coercion from a point to itself is the value" (Right (overLine (Local 0))) $
      normalise emptyEnvironment (overLine (Coerce (Apply Explicit (Local 3) (Local 0)) (Local 1) (Local 1) (Local 0))),
    expectEq "coercion along a line of a universe is the value" (Right (Lambda Explicit (sort 0) (Local 0))) $
      normalise emptyEnvironment (Lambda Explicit (sort 0) (Coerce (sort 0) IntervalZero IntervalOne (Local 0))),
    expectEq "coercion along a line of type variables stayeth stuck" (Right (overLine (Coerce (Apply Explicit (Local 3) (Local 0)) (Local 1) IntervalZero (Local 0)))) $
      normalise emptyEnvironment (overLine (Coerce (Apply Explicit (Local 3) (Local 0)) (Local 1) IntervalZero (Local 0))),
    expectEq "coercion of a constructed η-family coerceth each field" (Right (overBoxLine (putOf (Apply Explicit (Local 1) IntervalOne) (Coerce (Apply Explicit (Local 2) (Local 0)) IntervalZero IntervalOne (Local 0))))) $
      normalise boxed (overBoxLine (Coerce (Apply Explicit (Global box []) (Apply Explicit (Local 2) (Local 0))) IntervalZero IntervalOne (putOf (Apply Explicit (Local 1) IntervalZero) (Local 0)))),
    expectEq "coercion of a function carrieth its input back along the domain" (Right (overFunction (Lambda Explicit (Apply Explicit (Local 2) IntervalOne) (Coerce (Local 3) IntervalZero IntervalOne (Apply Explicit (Local 1) (Coerce (Apply Explicit (Local 4) (Local 0)) IntervalOne IntervalZero (Local 0))))))) $
      normalise emptyEnvironment (overFunction (Coerce (Pi Explicit (Apply Explicit (Local 3) (Local 0)) (Local 3)) IntervalZero IntervalOne (Local 0))),
    expectEq "coercion along a line of path types composeth at each point" (Right (overPath (PathLambda (Compose (Local 4) IntervalZero IntervalOne [([(Local 0, IntervalZero)], Coerce (Local 6) (Local 0) IntervalOne (Local 4)), ([(Local 0, IntervalOne)], Coerce (Local 6) (Local 0) IntervalOne (Local 3))] (Coerce (Local 5) IntervalZero IntervalOne (at 1 (Local 0))))))) $
      normalise emptyEnvironment (overPath (Coerce (Path (Local 5) (Local 3) (Local 2)) IntervalZero IntervalOne (Local 0))),
    rejectContaining "coercion's value is of the line at its first point" "cannot unify" (infer emptyEnvironment (overLine (Coerce (Apply Explicit (Local 3) (Local 0)) IntervalZero IntervalOne (Local 0)))),
    rejectContaining "coercion's points are interval values" "interval value is required" (infer emptyEnvironment (overLine (Coerce (Apply Explicit (Local 3) (Local 0)) (Local 0) (Local 1) (Local 0)))),
    accepts "a formal coercion goeth along a line of an indexed family whose parameters stay put" (infer pointed (overPoint (Carry (Apply Explicit (Apply Explicit (Global point []) (Local 5)) (PathApply (Local 2) (Local 0) (Local 4) (Local 3))) IntervalZero IntervalOne (Local 0)))),
    expectEq "a formal coercion from a point to itself is its value" (Right (overPoint (Local 0))) $
      normalise pointed (overPoint (Carry (Apply Explicit (Apply Explicit (Global point []) (Local 5)) (PathApply (Local 2) (Local 0) (Local 4) (Local 3))) IntervalZero IntervalZero (Local 0))),
    rejectContaining
      "a formal coercion's line keepeth its family's parameters"
      "cannot unify"
      ( infer pointed . Lambda Explicit (Pi Explicit Interval (sort 0)) . Lambda Explicit (Apply Explicit (Local 0) IntervalZero) . Lambda Explicit (Apply Explicit (Apply Explicit (Global point []) (Apply Explicit (Local 1) IntervalZero)) (Local 0)) $
          Carry (Apply Explicit (Apply Explicit (Global point []) (Apply Explicit (Local 3) (Local 0))) (Coerce (Apply Explicit (Local 4) (Local 0)) IntervalZero (Local 0) (Local 2))) IntervalZero IntervalOne (Local 0)
      ),
    rejectContaining "a formal coercion's line is a family's" "indexed family" (infer emptyEnvironment (overLine (Carry (Apply Explicit (Local 3) (Local 0)) (Local 1) IntervalZero (Local 0)))),
    expectEq "a composition from a point to itself is its base" (Right (overPath (Local 2))) $
      normalise emptyEnvironment (overPath (Compose (Local 3) IntervalOne IntervalOne [] (Local 2))),
    expectEq "a composition whose face holdeth is its side at the second point" (Right (overPath (Local 1))) $
      normalise emptyEnvironment (overPath (Compose (Local 3) IntervalZero IntervalOne [([], at 1 (Local 0))] (Local 2))),
    expectEq "a composition droppeth a case whose equations cannot hold" (Right (overPath (Compose (Local 3) IntervalZero IntervalOne [] (Local 2)))) $
      normalise emptyEnvironment (overPath (Compose (Local 3) IntervalZero IntervalOne [([(IntervalZero, IntervalOne)], Local 2)] (Local 2))),
    expectEq "a composition of functions composeth at each input" (Right (overFunctions (Lambda Explicit (Local 1) (Compose (Local 2) IntervalZero IntervalOne [] (Apply Explicit (Local 1) (Local 0)))))) $
      normalise emptyEnvironment (overFunctions (Compose (Pi Explicit (Local 1) (Local 2)) IntervalZero IntervalOne [] (Local 0))),
    expectEq "a composition of paths composeth at each point, its ends as sides" (Right (overPath (PathLambda (Compose (Local 4) IntervalZero IntervalOne [([(Local 0, IntervalZero)], Local 4), ([(Local 0, IntervalOne)], Local 3)] (at 1 (Local 0)))))) $
      normalise emptyEnvironment (overPath (Compose (Path (Local 4) (Local 2) (Local 1)) IntervalZero IntervalOne [] (Local 0))),
    expectEq "a composition of an η-family composeth each field" (Right (overBox (putOf (Local 1) (Compose (Local 1) IntervalZero IntervalOne [] (Field 0 (Local 0)))))) $
      normalise boxed (overBox (Compose (Apply Explicit (Global box []) (Local 1)) IntervalZero IntervalOne [] (Local 0))),
    -- under paths' variables `j` and `k`, the side `p` at `j` starteth at
    -- the base `p` at `k` only where `j` is `k`.
    accepts "a face may equate two variables" (infer emptyEnvironment (overPath (PathLambda (PathLambda (Compose (Local 5) IntervalZero IntervalOne [([(Local 1, Local 0)], at 3 (Local 2))] (at 2 (Local 0))))))),
    rejectContaining "a side at the first point is the base on its face" "cannot unify" (infer emptyEnvironment (overPath (PathLambda (PathLambda (Compose (Local 5) IntervalZero IntervalOne [([(Local 1, IntervalZero)], at 3 (Local 2))] (at 2 (Local 0))))))),
    -- under `j` zero, the let's value `p` at `j` is `a`.
    accepts "a face substituteth into a let's value" (infer emptyEnvironment (overPath (PathLambda (Let (Local 4) (at 1 (Local 0)) (Compose (Local 5) IntervalZero IntervalOne [([(Local 1, IntervalZero)], Local 1)] (Local 4)))))),
    -- under a path's variable `j`, two sides on `j` one that both start at `a`.
    accepts "sides that agree where both faces hold compose" (infer emptyEnvironment (overPath (PathLambda (Compose (Local 4) IntervalZero IntervalOne [([(Local 0, IntervalOne)], at 2 (Local 0)), ([(Local 0, IntervalOne)], at 2 (Local 0))] (Local 3))))),
    rejectContaining "sides agree where both faces hold" "cannot unify" (infer emptyEnvironment (overPath (PathLambda (Compose (Local 4) IntervalZero IntervalOne [([(Local 0, IntervalOne)], at 2 (Local 0)), ([(Local 0, IntervalOne)], Local 4)] (Local 3))))),
    rejectContaining "a side hath the composition's type on its face" "cannot unify" (infer emptyEnvironment (overPath (Compose (Local 3) IntervalZero IntervalOne [([], Local 1)] (Local 2)))),
    accepts "a side whose face cannot hold needeth no type" (infer emptyEnvironment (overPath (Compose (Local 3) IntervalZero IntervalOne [([(IntervalZero, IntervalOne)], Local 1)] (Local 2)))),
    -- under `A`, `e: A ≃ A`, `j: 𝕀`, and `a: A`, where `≃` standeth in for
    -- the primitive with only its function, the field that glue readeth.
    expectEq "a glue type is its case's type where that case's face holdeth" (Right (overGlue (Local 3))) $
      normalise primitives (overGlue (Glue (Local 3) [GlueCase [] (Local 3) (Local 2)])),
    expectEq "a glue type droppeth a case whose face cannot hold" (Right (overGlue (Glue (Local 3) []))) $
      normalise primitives (overGlue (Glue (Local 3) [GlueCase [(IntervalZero, IntervalOne)] (Local 3) (Local 2)])),
    accepts "a glue type's case is an equivalence on its face" (infer primitives (overGlue (Glue (Local 3) [GlueCase [(Local 1, IntervalZero)] (Local 3) (Local 2)]))),
    rejectContaining "a glue type's case is an equivalence to its base" "cannot unify" (infer primitives (overGlue (Glue (Local 3) [GlueCase [(Local 1, IntervalZero)] (Local 3) (Local 3)]))),
    rejectContaining "a glued value's side is its base value under the equivalence" "cannot unify" (infer primitives (overGlue (GlueIn (Local 3) [(GlueCase [(Local 1, IntervalZero)] (Local 3) (Local 2), Local 0)] (Local 0)))),
    expectEq "unglue at a true face applieth the equivalence's function" (Right (overGlue (Apply Explicit (Field 0 (Local 2)) (Local 0)))) $
      normalise primitives (overGlue (Unglue (Local 3) [GlueCase [] (Local 3) (Local 2)] (Local 0)))
  ]
  where
    equivalence = SymbolId PrimitiveModule "≃"
    -- `≃` hath a universe for each side, as the primitive doth.
    first = Sort (LParam 0)
    second = Sort (LParam 1)
    primitives =
      either error id . defineInductive emptyEnvironment $
        InductiveDeclaration equivalence (inductionSymbol equivalence) 2 2 [] (Pi Explicit first (Pi Explicit second (Sort (LMax (LParam 0) (LParam 1))))) [(SymbolId PrimitiveModule "equivalent", Pi Implicit first (Pi Implicit second (Pi Explicit (Pi Explicit (Local 1) (Local 1)) (Apply Explicit (Apply Explicit (Global equivalence [LParam 0, LParam 1]) (Local 2)) (Local 1)))))]
    overGlue = Lambda Explicit (sort 0) . Lambda Explicit (Apply Explicit (Apply Explicit (Global equivalence [LZero, LZero]) (Local 0)) (Local 0)) . Lambda Explicit Interval . Lambda Explicit (Local 2)
    -- `point: [A: *; A; *]`, whose one constructor `at: [a: A; A point a]`
    -- is at its field.
    point = name "point"
    pointed =
      either error id . defineInductive emptyEnvironment $
        InductiveDeclaration point (inductionSymbol point) 1 0 [] (Pi Explicit (sort 0) (Pi Explicit (Local 0) (sort 0))) [(name "at", Pi Implicit (sort 0) (Pi Explicit (Local 0) (Apply Explicit (Apply Explicit (Global point []) (Local 1)) (Local 0))))]
    -- binders `A`, `a: A`, `b: A`, `p: {_ ^ A} path a b`, and `x: A point a`.
    overPoint = overPath . Lambda Explicit (Apply Explicit (Apply Explicit (Global point []) (Local 3)) (Local 2))
    -- `box: [A: *; *]`, whose one constructor `put: [@A: *; A; A box]` hath η.
    box = name "box"
    put = name "put"
    boxed =
      either error id . defineInductive emptyEnvironment $
        InductiveDeclaration box (inductionSymbol box) 1 0 [] (Pi Explicit (sort 0) (sort 0)) [(put, Pi Implicit (sort 0) (Pi Explicit (Local 0) (Apply Explicit (Global box []) (Local 1))))]
    putOf ty = Apply Explicit (Apply Implicit (Global put []) ty)
    -- binders `A: [𝕀; *]`, then `a: 0 A`.
    overBoxLine = Lambda Explicit (Pi Explicit Interval (sort 0)) . Lambda Explicit (Apply Explicit (Local 0) IntervalZero)
    -- binders `A`, then `r: A box`.
    overBox = Lambda Explicit (sort 0) . Lambda Explicit (Apply Explicit (Global box []) (Local 0))
    -- binders `A: [𝕀; *]`, `j: 𝕀`, and `a: A j`.
    overLine = Lambda Explicit (Pi Explicit Interval (sort 0)) . Lambda Explicit Interval . Lambda Explicit (Apply Explicit (Local 1) (Local 0))
    -- binders `P: [𝕀; *]`, `B`, and `f: [0 P; B]`.
    overFunction = Lambda Explicit (Pi Explicit Interval (sort 0)) . Lambda Explicit (sort 0) . Lambda Explicit (Pi Explicit (Apply Explicit (Local 1) IntervalZero) (Local 1))
    -- binders `A` and `f: [A; A]`.
    overFunctions = Lambda Explicit (sort 0) . Lambda Explicit (Pi Explicit (Local 0) (Local 1))
    pathType = Path (Local 3) (Local 1) (Local 0)
    overPath body = Lambda Explicit (sort 0) (Lambda Explicit (Local 0) (Lambda Explicit (Local 1) (Lambda Explicit pathType body)))
    -- `p` at an interval value, under the given number of interval binders.
    at depth point = PathApply (Local depth) point (Local (depth + 2)) (Local (depth + 1))
    -- `[A; B; f; g; h: [a: A; (a f) = (a g)]; f = g]`.
    endo depth = Pi Explicit (Local depth) (Local depth)
    pointwise = Pi Explicit (Local 3) (Path (Local 4) (Apply Explicit (Local 2) (Local 0)) (Apply Explicit (Local 1) (Local 0)))
    extensionalityType = Pi Explicit (sort 0) (Pi Explicit (sort 0) (Pi Explicit (endo 1) (Pi Explicit (endo 2) (Pi Explicit pointwise (Path (endo 5) (Local 2) (Local 1))))))
    extensionality =
      Lambda Explicit (sort 0) . Lambda Explicit (sort 0) . Lambda Explicit (endo 1) . Lambda Explicit (endo 2) . Lambda Explicit pointwise . PathLambda $
        Lambda Explicit (Local 5) (PathApply (Apply Explicit (Local 2) (Local 0)) (Local 1) (Apply Explicit (Local 4) (Local 0)) (Apply Explicit (Local 3) (Local 0)))

universeTests :: [Test]
universeTests =
  [ expect "strict successor constraints have no solution" (not (universeSatisfiable [LevelBelow (LSucc (LParam 0)) (LParam 0)])),
    expect "universe maxima preserve each lower bound" (universeEntails [] (LevelBelow (LParam 0) (LMax (LParam 0) (LParam 1)))),
    expect "unrelated universe parameters are not same" (not (universeEntails [] (LevelEqual (LParam 0) (LParam 1)))),
    expectEq "universe entailment preserveth disjunctions, offsets, and both equality directions" [True, False, False, False, True] $
      let p = LParam 0
          q = LParam 1
          r = LParam 2
          choice = LevelBelow p (LMax q r)
       in [ universeEntails [choice] (LevelBelow p (LMax (LSucc q) r)),
            universeEntails [choice] (LevelBelow p q),
            universeEntails [LevelBelow p (LSucc q)] (LevelBelow p q),
            universeEntails [LevelBelow p q] (LevelEqual p q),
            universeEntails [LevelBelow p q, LevelBelow q r] (LevelBelow p r)
          ],
    expect "an impossible maximum is rejected before unrelated choices"
      $ not
      $ universeSatisfiable
        ( [LevelEqual (LParam 64) LZero, LevelEqual (LParam 65) LZero]
            ++ [LevelBelow (LSucc LZero) (LMax (LParam (2 * index)) (LParam (2 * index + 1))) | index <- [0 .. 32]]
        ),
    expect "universe search rechecketh previously satisfied choices" $
      let x = LParam 0
          y = LParam 1
          z = LParam 2
          w = LParam 3
       in not (universeSatisfiable [LevelEqual y z, LevelEqual x w, LevelBelow x (LMax y z), LevelBelow (LSucc y) (LMax x w)]),
    -- the second constraint already holdeth when it is added, and the third
    -- contradicteth it.
    expect "a constraint that already holdeth still bindeth later ones"
      $ not
      $ universeSatisfiableInTurn [LevelBelow (LParam 5) (LParam 6), LevelBelow (LParam 0) (LParam 1), LevelBelow (LSucc (LParam 1)) (LParam 0)],
    propertyTest "constraints added one by one hold when they do together" $ QuickCheck.forAll constraintGenerator $ \constraints ->
      universeSatisfiableInTurn constraints QuickCheck.=== universeSatisfiable constraints,
    propertyTest "universe generalisation discardeth exactly tautological constraints" $ QuickCheck.forAll singleConstraintGenerator $ \constraint ->
      let generalised = do
            environment <- inferInductive emptyEnvironment (name "constraint") (name "constraint_induction") 0 (Sort (LMax (LParam 0) (LParam 1))) [] [constraint]
            inferredConstraints <$> infer environment (Global (name "constraint") [LParam 0, LParam 1])
          expected = if universeSatisfiable [constraint] then Right (universeEntails [] constraint) else Left "inconsistent universe constraints"
       in fmap null generalised QuickCheck.=== expected,
    propertyTest "universe normalisation preserveth arithmetic meaning" $ QuickCheck.forAll levelGenerator $ \expression ->
      all (\assignment -> evalLevel assignment expression == evalLevel assignment (universeNormalise expression)) assignments,
    propertyTest "bounded witnesses prevent false universe rejection" $ QuickCheck.forAll constraintGenerator $ \constraints ->
      not (any (\assignment -> all (satisfies assignment) constraints) assignments) || universeSatisfiable constraints,
    -- a satisfiable set that a new constraint breaketh keepeth only a
    -- conflict that each of its members is needed for.
    propertyTest "a universe conflict is least" $
      QuickCheck.forAll constraintGenerator $ \constraints ->
        QuickCheck.forAll singleConstraintGenerator $ \added ->
          let found = universeConflict constraints added
              conflicting held = not (universeSatisfiable (added : held))
              without index = take index found ++ drop (index + 1) found
           in universeSatisfiable constraints && conflicting constraints QuickCheck.==>
                conflicting found && not (any (conflicting . without) [0 .. length found - 1]),
    -- the levels a signature is shown at satisfy its constraints.
    propertyTest "a shown universe assignment satisfieth its constraints" $
      QuickCheck.forAll constraintGenerator $ \constraints ->
        universeSatisfiable constraints QuickCheck.==> all (satisfies (map fromInteger (universeLeast 2 constraints))) constraints,
    propertyTest "bounded universe solving agreeth with every model" $
      QuickCheck.forAll constraintGenerator $ \constraints ->
        QuickCheck.forAll singleConstraintGenerator $ \conclusion ->
          let bounded = constraints ++ [LevelBelow (LParam index) (LSucc (LSucc LZero)) | index <- [0, 1]]
              models = filter (\assignment -> all (satisfies assignment) bounded) [[a, b] | a <- [0 .. 2], b <- [0 .. 2]]
           in (universeSatisfiable bounded, universeEntails bounded conclusion)
                QuickCheck.=== (not (null models), all (`satisfies` conclusion) models),
    propertyTest "entailed universe constraints hold in every bounded model" $
      QuickCheck.forAll constraintGenerator $ \constraints ->
        QuickCheck.forAll singleConstraintGenerator $ \conclusion ->
          not (universeEntails constraints conclusion)
            || all (\assignment -> not (all (satisfies assignment) constraints) || satisfies assignment conclusion) assignments
  ]

identity, identityType :: Term
identity = Lambda Explicit (sort 1) (Lambda Explicit (Local 0) (Local 0))
identityType = Pi Explicit (sort 1) (Pi Explicit (Local 0) (Local 1))

maximumAnnotation :: Term
maximumAnnotation = Sort (LMax (LSucc (LMeta 1)) (LSucc (LMeta 2)))

polymorphicEnvironment :: Either String Environment
polymorphicEnvironment = define emptyEnvironment (name "identity") Nothing (Lambda Implicit (Sort (LMeta 0)) (Lambda Explicit (Local 0) (Local 0)))

name :: String -> SymbolId
name = SymbolId RootModule

-- bounded assignments can prove satisfiability; their absence doth not prove failure.
assignments :: [[Int]]
assignments = [[a, b] | a <- [0 .. 6], b <- [0 .. 6]]

evalLevel :: [Int] -> Level -> Int
evalLevel assignment = \case
  LZero -> 0
  LParam index -> assignment !! index
  LSucc expression -> evalLevel assignment expression + 1
  LMax left right -> max (evalLevel assignment left) (evalLevel assignment right)
  LMeta _ -> error "the universe model generator doth not produce inference holes"

satisfies :: [Int] -> Constraint -> Bool
satisfies assignment = \case
  LevelEqual left right -> evalLevel assignment left == evalLevel assignment right
  LevelBelow left right -> evalLevel assignment left <= evalLevel assignment right

levelGenerator :: QuickCheck.Gen Level
levelGenerator = QuickCheck.sized (generate . min 3)
  where
    generate 0 = QuickCheck.elements [LZero, LParam 0, LParam 1]
    generate depth =
      QuickCheck.frequency
        [ (3, generate 0),
          (1, LSucc <$> generate (depth - 1)),
          (2, LMax <$> generate (depth - 1) <*> generate (depth - 1))
        ]

singleConstraintGenerator :: QuickCheck.Gen Constraint
singleConstraintGenerator = QuickCheck.oneof [LevelEqual <$> levelGenerator <*> levelGenerator, LevelBelow <$> levelGenerator <*> levelGenerator]

constraintGenerator :: QuickCheck.Gen [Constraint]
constraintGenerator = QuickCheck.chooseInt (0, 3) >>= (`QuickCheck.vectorOf` singleConstraintGenerator)
