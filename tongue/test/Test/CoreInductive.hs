-- induction exerciseth computation, indexed motives, and the kernel boundary.
module Test.CoreInductive (group) where

import Control.Monad (foldM)
import Data.Either (isLeft, isRight)
import Data.List (isInfixOf)
import Test.Harness (Test, expectEq, propertyTest)
import Test.QuickCheck qualified as QuickCheck
import Test.Support
import Tung.Core

group :: IO [Test]
group = pure (tests ++ mutualTests ++ nestedTests ++ higherTests ++ [conversionTest])

tests :: [Test]
tests =
  [ expectEq "natural induction computeth recursive hypotheses" (Right two) $ do
      environment <- naturalEnvironment
      normalise environment (naturalInduction naturalMotive zero successorMethod two),
    accepts "neutral induction surviveth quotation and rechecking" $ do
      environment <- naturalEnvironment
      let term = Lambda Explicit natural (naturalInduction naturalMotive zero successorMethod (Local 0))
      normal <- normalise environment term
      infer environment normal >>= validate environment,
    expectEq "small inductives allow large elimination" (Right (sort 0)) $ do
      environment <- naturalEnvironment
      let motive = Lambda Explicit natural (sort 1)
          method = Lambda Explicit natural (Lambda Explicit (sort 1) (sort 0))
      normalise environment (apply Explicit (global "natural_induction" [level 2]) [motive, sort 0, method, zero]),
    -- a parameter's type nameth no family, so it stayeth folded: `big`'s
    -- body hath 2^30 nodes in normal form, as `s: ℝ quotient ≈` normalised
    -- unfolded `≈` into the whole of real equivalence.
    accepts "a family's parameter types stay folded" $ do
      start <- naturalEnvironment >>= \environment -> define environment (symbol "twice") (Just (Pi Explicit (sort 0) (sort 0))) (Lambda Explicit (sort 0) (Pi Explicit (Local 0) (Local 1)))
      related <- defineInductive start (InductiveDeclaration (symbol "related") (symbol "related_induction") 1 0 [] (Pi Explicit (Pi Explicit natural (sort 0)) (sort 0)) [])
      environment <- define related (symbol "big") (Just (Pi Explicit natural (sort 0))) (Lambda Explicit natural (iterate (Apply Explicit (global "twice" [])) natural !! 30))
      let parameter = Apply Explicit (global "related" []) (global "big" [])
      defineInductive environment (InductiveDeclaration (symbol "holder") (symbol "holder_induction") 1 0 [] (Pi Explicit parameter (sort 0)) [(symbol "hold", Pi Implicit parameter (Apply Explicit (global "holder" []) (Local 0)))]),
    -- an earlier field only instantiateth a later one's type, so it stayeth a
    -- projection of the folded value. forced, `boxes_at n` is an induction
    -- stuck on `n`, and quoting it quoteth its step, which runneth 2^60
    -- steps, as `(s make z).main` forced quoted every method of
    -- the quotient eliminator its definition is stuck in.
    accepts "a dependent field's type nameth the folded earlier field" $ do
      start <- boxEnvironment
      environment <- foldM (\current (symbol', annotation, body) -> define current (symbol symbol') (Just annotation) body) start boxDefinitions
      let at = Apply Explicit (global "boxes_at" []) (Local 0)
      check environment (Lambda Explicit natural (Field 1 at)) (Pi Explicit natural (Apply Explicit (global "witness" []) (Field 0 at))),
    -- a pi type's domain stayeth folded, so a field's type may be a folded
    -- parameter, as `A` of `(b → c) ∧ b`, which the kernel forceth to apply
    -- the field.
    accepts "a field of a folded function type applieth" $ do
      start <- naturalEnvironment >>= \environment -> define environment (symbol "twice") (Just (Pi Explicit (sort 0) (sort 0))) (Lambda Explicit (sort 0) (Pi Explicit (Local 0) (Local 1)))
      environment <- defineInductive start (InductiveDeclaration (symbol "held") (symbol "held_induction") 1 0 [] (Pi Explicit (sort 0) (sort 0)) [(symbol "hold", Pi Implicit (sort 0) (Pi Explicit (Local 0) (Apply Explicit (global "held" []) (Local 1))))])
      let held = Apply Explicit (global "held" []) (Apply Explicit (global "twice" []) natural)
      check environment (Lambda Explicit held (Apply Explicit (Field 0 (Local 0)) zero)) (Pi Explicit held natural),
    -- the arguments of two `forget` applications differ, and learning so by
    -- normal forms would run `slow`'s 2^60 steps; they are a trial, so
    -- `forget` unfoldeth instead, as two reals with equal sequences meet
    -- under `approximate` despite their regularity proofs.
    accepts "differing arguments of one head unfold the head before normalising" $ do
      start <- boxEnvironment
      environment <- foldM (\current (symbol', annotation, body) -> define current (symbol symbol') (Just annotation) body) start (namedBoxDefinitions ++ [("forget", Pi Explicit box (sort 0), Lambda Explicit box natural)])
      let forgotten argument = Apply Explicit (global "forget" []) (Apply Explicit (global "boxes_at" []) argument)
      check environment (Lambda Explicit natural (Apply Explicit (Apply Implicit (global "witness_make" []) (forgotten (Local 0))) zero)) (Pi Explicit natural (Apply Explicit (global "witness" []) (forgotten (successor (Local 0))))),
    expectEq "indexed induction retaineth the constructor result index" (Right vectorOne) $ do
      environment <- vectorEnvironment
      normalise environment vectorReconstruction,
    rejectContaining "an indexed constructor cannot inhabit another index" "cannot unify normal forms" $ do
      environment <- vectorEnvironment
      check environment vectorEmpty (vector natural (successor zero)),
    expectEq "identity transport along reflexivity computeth" (Right transportedIdentity) $ do
      environment <- identityEnvironment
      normalise environment transport,
    rejectContaining "reflexivity cannot identify distinct constructors" "cannot unify normal forms" $ do
      environment <- identityEnvironment
      check environment reflexivity (identity natural zero (successor zero)),
    rejectContaining "elimination requireth every constructor method" "cannot unify normal forms" $ do
      environment <- naturalEnvironment
      check environment (apply Explicit (global "natural_induction" [level 0]) [naturalMotive, zero]) natural,
    accepts "partly supplied eliminators remain ordinary functions" $ do
      environment <- naturalEnvironment
      infer environment (apply Explicit (global "natural_induction" [level 0]) [naturalMotive, zero]) >>= validate environment,
    rejectContaining "elimination rejecteth an extra constructor method" "application requireth a function" $ do
      environment <- naturalEnvironment
      infer environment (Apply Explicit (naturalInduction naturalMotive zero successorMethod two) zero),
    rejectContaining "elimination checketh the motive universe" "cannot unify normal forms" $ do
      environment <- naturalEnvironment
      infer environment (naturalInduction zero zero successorMethod two),
    rejectContaining "elimination checketh recursive hypothesis types" "cannot unify normal forms" $ do
      environment <- naturalEnvironment
      let method = Lambda Explicit natural (Lambda Explicit (sort 0) zero)
      infer environment (naturalInduction naturalMotive zero method two),
    rejectContaining "unselected methods cannot hide term inference holes" "unresolved term inference hole in core" $ do
      environment <- naturalEnvironment
      normalise environment (naturalInduction naturalMotive zero (Meta 0 []) zero),
    rejectContaining "inductive metadata rejecteth inference holes before evaluation" "unresolved term inference hole in core" $ do
      environment <- naturalEnvironment
      defineInductive environment (badDeclaration (Meta 0 [])),
    rejectContaining "negative recursive fields are rejected" "inductive occurrence must be strictly positive" $ do
      environment <- naturalEnvironment
      defineInductive environment (badDeclaration (Pi Explicit bad natural)),
    rejectContaining "double-negative recursive fields are rejected" "inductive occurrence must be strictly positive" $ do
      environment <- naturalEnvironment
      defineInductive environment (badDeclaration (Pi Explicit (Pi Explicit bad natural) natural)),
    rejectContaining "transparent aliases cannot hide negative recursive fields" "inductive occurrence must be strictly positive" $ do
      environment <- naturalEnvironment
      aliased <- define environment (symbol "negative") Nothing (Lambda Explicit (sort 0) (Pi Explicit (Local 0) natural))
      defineInductive aliased (badDeclaration (Apply Explicit (global "negative" []) bad)),
    rejectContaining "stored fields cannot exceed the inductive universe" "inconsistent universe constraints" $ do
      environment <- naturalEnvironment
      defineInductive environment (badDeclaration (sort 0)),
    rejectContaining "constructor results must name their declared family" "inductive occurrence must be a direct saturated family application" $ do
      environment <- naturalEnvironment
      defineInductive environment vectorDeclaration {inductiveConstructors = [(symbol "vector_empty", Pi Implicit (Sort (LParam 0)) natural)]},
    rejectContaining "constructor results require all family indices" "annotation is not a type" $ do
      environment <- naturalEnvironment
      defineInductive environment vectorDeclaration {inductiveConstructors = [(symbol "vector_empty", Pi Implicit (Sort (LParam 0)) (Apply Implicit (global "vector" [LParam 0]) (Local 0)))]},
    rejectContaining "uniform parameters cannot change in constructor results" "cannot unify normal forms" $ do
      environment <- naturalEnvironment
      defineInductive environment vectorDeclaration {inductiveUniverses = 0, inductiveType = Pi Implicit (sort 0) (Pi Explicit natural (sort 0)), inductiveConstructors = [(symbol "vector_empty", Pi Implicit (sort 0) (apply Explicit (Apply Implicit (global "vector" []) natural) [zero]))]},
    rejectContaining "recursive family arguments cannot contain that family" "inductive family cannot occur inside its arguments" $ do
      environment <- naturalEnvironment
      let family = Apply Explicit (global "nested" [])
          declaration = InductiveDeclaration (symbol "nested") (symbol "nested_induction") 0 0 [] (Pi Explicit (sort 0) (sort 0)) [(symbol "nested_make", Pi Explicit (family (family natural)) (family natural))]
      defineInductive environment declaration,
    rejectContaining "a family signature hath its declared parameters" "inductive parameter count exceedeth family signature" $
      defineInductive emptyEnvironment (InductiveDeclaration (symbol "wide") (symbol "wide_induction") 2 0 [] (Pi Implicit (sort 0) (sort 0)) []),
    rejectContaining "a family signature endeth in a universe" "inductive family signature must end in a universe" $
      naturalEnvironment >>= (`defineInductive` InductiveDeclaration (symbol "valued") (symbol "valued_induction") 0 0 [] (Pi Explicit natural natural) []),
    rejectContaining "a constructor taketh the uniform parameters" "constructor is missing uniform parameters" $
      naturalEnvironment >>= (`defineInductive` boxDeclaration (Apply Implicit (global "box" []) natural)),
    rejectContaining "a constructor's uniform parameters are implicit" "constructor uniform parameters must be implicit" $
      defineInductive emptyEnvironment (boxDeclaration (Pi Explicit (sort 0) (Apply Implicit (global "box" []) (Local 0)))),
    rejectContaining "an indexed container cannot hold its family" "nested recursion in indexed containers is not supported" $
      vectorEnvironment >>= (`defineInductive` badDeclaration (vector bad zero)),
    rejectContaining "self references keep one universe vector" "recursive family universe arguments must remain uniform" $
      inferInductive emptyEnvironment (symbol "mixed") (symbol "mixed_induction") 0 (Sort (LMeta 0)) [(symbol "mixed_make", Pi Explicit (global "mixed" [LMeta 0]) (global "mixed" [LMeta 1]))] [],
    rejectContaining "inductive names cannot replace checked globals" "duplicate inductive declaration name" $ do
      environment <- naturalEnvironment
      defineInductive environment naturalDeclaration,
    rejectContaining "a family hath no negative count of universes" "negative inductive universe count" $
      defineInductive emptyEnvironment naturalDeclaration {inductiveUniverses = -1},
    rejectContaining "a nested target's name is new" "duplicate nested target identity" $ do
      environment <- pairEnvironment >>= \pairs -> define pairs (symbol "#nested_bad_0") Nothing (sort 0)
      defineInductive environment (badDeclaration (apply Explicit (global "pair" []) [bad, natural])),
    accepts "inductive inference generaliseth universe holes" $ do
      environment <- naturalEnvironment
      inferred <- inferInductive environment (symbol "inferred_box") (symbol "inferred_box_induction") 1 (Pi Implicit (Sort (LMeta 0)) (Sort (LMeta 0))) [(symbol "inferred_box_make", Pi Implicit (Sort (LMeta 0)) (Pi Explicit (Local 0) (Apply Implicit (global "inferred_box" [LMeta 0]) (Local 1))))] []
      result <- infer inferred (global "inferred_box" [level 0])
      validate inferred result,
    -- the family's sort is the least level above its field, as in lean, so
    -- the family taketh only the field's level.
    expectEq "an inferred family's sort is the least level its fields allow" (Right (Sort (LSucc (LParam 0)), [])) do
      environment <-
        inferInductive
          emptyEnvironment
          (symbol "universe_field")
          (symbol "universe_field_induction")
          0
          (Sort (LMeta 0))
          [(symbol "universe_field_make", Pi Explicit (Sort (LMeta 1)) (global "universe_field" [LMeta 0, LMeta 1]))]
          []
      mapM_ (\(name, levels) -> infer environment (global name levels) >>= validate environment) [("universe_field_make", [level 1]), ("universe_field_induction", [level 1, LZero])]
      inferred <- infer environment (global "universe_field" [LMeta 0])
      pure (inferredType inferred, inferredConstraints inferred),
    -- a level the source wrote is a parameter, passed on by self references;
    -- inference keepeth it, though no field nameth it.
    expectEq "a written level in a self reference stayeth a parameter" (Right (2, Pi Explicit (Sort (LParam 0)) (Sort (LMax (LParam 0) (LParam 1))))) do
      let lifted = Pi Explicit (Sort (LParam 0)) (Sort (LMax (LParam 0) (LParam 1)))
      environment <- inferInductive emptyEnvironment (symbol "lifted") (symbol "lifted_induction") 1 lifted [(symbol "lifted_up", Pi Implicit (Sort (LParam 0)) (Pi Explicit (Local 0) (Apply Explicit (global "lifted" [LParam 0, LParam 1]) (Local 1))))] []
      infer environment (global "lifted_up" [LParam 0, LParam 1]) >>= validate environment
      inferred <- infer environment (global "lifted" [LParam 0, LParam 1])
      pure (inferredUniverses inferred, inferredType inferred),
    rejectContaining "inductive inference cannot rewrite concrete self universes" "inference placeholders" $
      inferInductive emptyEnvironment (symbol "concrete") (symbol "concrete_induction") 0 (sort 0) [(symbol "concrete_make", global "concrete" [level 1])] []
  ]

-- the direct kernel API must certify container polarity, independently of
-- source elaboration and without any privileged container spelling.
nestedTests :: [Test]
nestedTests =
  [ expectEq "nested container polarity is certified by the mutual kernel" (Right [True, True]) $
      traverse
        ( \(stored, accepted) -> do
            base <- naturalEnvironment
            container <-
              defineInductive
                base
                ( InductiveDeclaration
                    box
                    (inductionSymbol box)
                    1
                    0
                    []
                    (Pi Explicit (sort 0) (sort 0))
                    [(symbol "store", Pi Implicit (sort 0) (Pi Explicit stored (Apply Explicit (Global box []) (Local 1))))]
                )
            let result = defineInductive container (badDeclaration (Apply Explicit (Global box []) bad)) {inductiveEliminator = inductionSymbol (symbol "bad")}
            pure (if accepted then isRight result else isLeft result)
        )
        [(Local 0, True), (Pi Explicit (Local 0) natural, False)]
  ]
  where
    box = symbol "container"

mutualTests :: [Test]
mutualTests =
  expectEq
    "joint induction keepeth distinct motive universes"
    (Right [zero, natural])
    ( do
        environment <- naturalEnvironment >>= (`defineInductives` mutualDeclarations)
        let evenMotive = Lambda Explicit evenFamily natural
            oddMotive = Lambda Explicit oddFamily (sort 0)
            evenMethod = Lambda Explicit oddFamily (Lambda Explicit (sort 0) zero)
            oddMethod = Lambda Explicit evenFamily (Lambda Explicit natural natural)
            prefix = [evenMotive, oddMotive, zero, evenMethod, oddMethod]
            child = Apply Explicit (global "from_even" []) (global "zero_even" [])
            induction family value = apply Explicit (Global (inductionSymbol (symbol family)) [level 0, level 1]) (prefix ++ [value])
        traverse (normalise environment) [induction "even" (Apply Explicit (global "from_odd" []) child), induction "odd" child]
    )
    : [ rejectContaining label reason do
          environment <- naturalEnvironment
          defineInductives environment declarations
      | (label, reason, declarations) <-
          [ ("joint positivity encloseth negative sibling occurrences", "strictly positive", [evenDeclaration, oddDeclaration {inductiveConstructors = [(symbol "from_even", Pi Explicit (Pi Explicit evenFamily natural) oddFamily)]}]),
            ("joint parameters require the same telescope length", "shared parameters", [parameterisedEven, oddDeclaration]),
            ("joint parameters agree in visibility", "mutual inductive parameter visibility must agree", [parameterisedEven, parameterisedOdd {inductiveType = Pi Explicit (sort 0) (sort 0)}]),
            ("joint parameters require equal domains", "cannot unify", [parameterisedEven, parameterisedOdd {inductiveType = Pi Implicit natural (sort 0)}]),
            ("joint families require compatible result universes", "inconsistent universe constraints", [evenDeclaration, oddDeclaration {inductiveType = sort 1}]),
            ("joint families require one universe vector", "shared universe parameters", [evenDeclaration, oddDeclaration {inductiveUniverses = 1}]),
            ("joint recursive dispatch requireth canonical recursor names", "canonical identities", [evenDeclaration, oddDeclaration {inductiveEliminator = symbol "odd_induction"}]),
            ("a recursive sibling cannot change shared parameters", "cannot unify", [parameterisedEven {inductiveConstructors = [(symbol "from_odd", Pi Implicit (sort 0) (Pi Explicit (Apply Implicit oddFamily natural) (Apply Implicit evenFamily (Local 1))))]}, parameterisedOdd]),
            ("joint family signatures cannot depend on sibling values", "signatures cannot depend on their group", [evenDeclaration {inductiveType = Pi Explicit oddFamily (sort 0)}, oddDeclaration])
          ]
      ]
  where
    evenFamily = global "even" []
    oddFamily = global "odd" []
    mutualDeclarations = [evenDeclaration, oddDeclaration]
    evenDeclaration = mutual "even" 0 (sort 0) [("zero_even", evenFamily), ("from_odd", Pi Explicit oddFamily evenFamily)]
    oddDeclaration = mutual "odd" 0 (sort 0) [("from_even", Pi Explicit evenFamily oddFamily)]
    parameterisedEven = parameterised "even" "odd" "from_odd"
    parameterisedOdd = parameterised "odd" "even" "from_even"
    parameterised owner peer constructor =
      mutual owner 1 (Pi Implicit (sort 0) (sort 0)) [(constructor, Pi Implicit (sort 0) (Pi Explicit (Apply Implicit (global peer []) (Local 0)) (Apply Implicit (global owner []) (Local 1))))]
    mutual name parameters annotation constructors =
      InductiveDeclaration (symbol name) (inductionSymbol (symbol name)) parameters 0 [] annotation [(symbol constructor, ty) | (constructor, ty) <- constructors]

-- a sum of naturals, which haskell reckoneth without the kernel.
data Reckoning = Nought | After Reckoning | Plus Reckoning Reckoning | Times Reckoning Reckoning | Twice Reckoning
  deriving stock (Show)

reckoned :: Reckoning -> Integer
reckoned = \case
  Nought -> 0
  After a -> reckoned a + 1
  Plus a b -> reckoned a + reckoned b
  Times a b -> reckoned a * reckoned b
  Twice a -> 2 * reckoned a

-- `add`, `multiply`, and `twice` are definitions, so conversion meeteth them
-- folded and must choose what to unfold.
reckoningTerm :: Reckoning -> Term
reckoningTerm = \case
  Nought -> zero
  After a -> successor (reckoningTerm a)
  Plus a b -> apply Explicit (global "add" []) [reckoningTerm a, reckoningTerm b]
  Times a b -> apply Explicit (global "multiply" []) [reckoningTerm a, reckoningTerm b]
  Twice a -> Apply Explicit (global "twice" []) (reckoningTerm a)

-- conversion is asked through a predicate `P` that nothing unfoldeth: `P a`
-- is `P b` exactly when `a` is `b`. two sums are asked bare, the other way
-- about, and as two named definitions; each answer is haskell's.
conversionTest :: Test
conversionTest =
  propertyTest "conversion agreeth with arithmetic, whichever way and however folded" $
    QuickCheck.forAll pairs \(a, b) ->
      let named = do
            start <- arithmetic
            foldM (\current (label, sum') -> define current (symbol label) (Just natural) (reckoningTerm sum')) start [("left", a), ("right", b)]
          answers = [named >>= \environment -> same environment left right | (left, right) <- [(reckoningTerm a, reckoningTerm b), (reckoningTerm b, reckoningTerm a), (global "left" [], global "right" [])]]
          expected answer
            | reckoned a == reckoned b = isRight answer
            | otherwise = either ("cannot unify" `isInfixOf`) (const False) answer
       in QuickCheck.counterexample (show (map (either id (const "same")) answers)) (all expected answers)
  where
    predicate = Pi Explicit natural (sort 0)
    same environment left right = check environment (Lambda Explicit predicate (Lambda Explicit (Apply Explicit (Local 0) left) (Local 0))) (Pi Explicit predicate (Pi Explicit (Apply Explicit (Local 0) left) (Apply Explicit (Local 1) right)))
    binary = Pi Explicit natural (Pi Explicit natural natural)
    recursion step = Lambda Explicit natural (Lambda Explicit natural step)
    arithmetic = do
      start <- naturalEnvironment
      foldM
        (\current (label, annotation, body) -> define current (symbol label) (Just annotation) body)
        start
        [ ("add", binary, recursion (naturalInduction naturalMotive (Local 0) successorMethod (Local 1))),
          ("multiply", binary, recursion (naturalInduction naturalMotive zero (Lambda Explicit natural (Lambda Explicit natural (apply Explicit (global "add" []) [Local 2, Local 0]))) (Local 1))),
          ("twice", Pi Explicit natural natural, Lambda Explicit natural (apply Explicit (global "add" []) [Local 0, Local 0]))
        ]
    numeral count = iterate After Nought !! count
    sums :: Int -> QuickCheck.Gen Reckoning
    sums size
      | size <= 0 = numeral <$> QuickCheck.choose (0, 3)
      | otherwise = QuickCheck.oneof [numeral <$> QuickCheck.choose (0, 3), After <$> smaller, Twice <$> smaller, Plus <$> smaller <*> smaller, Times <$> smaller <*> smaller]
      where
        smaller = sums (size - 1)
    -- an unrelated sum is seldom equal, so half the pairs are made equal or
    -- one apart.
    pairs = do
      a <- sums 3
      b <- QuickCheck.oneof [sums 3, pure (numeral (fromInteger (reckoned a))), pure (After (numeral (fromInteger (reckoned a)))), pure (Plus Nought a), pure (Times a (numeral 1))]
      pure (a, b)

-- a path constructor's method is a path between the point methods' ends.
higherTests :: [Test]
higherTests =
  [ expectEq "induction on a path constructor at a point is its method there" (normalise' (PathLambda (PathApply loop (Local 0) base base))) $
      normalise' (PathLambda (apply Explicit (global "circle_induction" [level 0]) [Lambda Explicit circle circle, base, loop, PathApply loop (Local 0) base base])),
    rejectAll "a path constructor's ends are built from constructors and recursive fields" ["built from constructors, recursive fields, and their paths"] $
      naturalEnvironment >>= \environment -> defineInductive environment (circleWith [("base", circle), ("loop", Pi Explicit (Pi Explicit natural circle) (Path circle (Apply Explicit (Local 0) zero) base))]),
    rejectAll "a path constructor's ends name only earlier constructors" ["unknown definition"] $
      defineInductive emptyEnvironment (circleWith [("loop", Path circle base base), ("base", circle)])
  ]
  where
    circle = global "circle" []
    base = global "base" []
    loop = global "loop" []
    normalise' term = defineInductive emptyEnvironment (circleWith [("base", circle), ("loop", Path circle base base)]) >>= \environment -> normalise environment term
    circleWith constructors = InductiveDeclaration (symbol "circle") (symbol "circle_induction") 0 0 [] (sort 0) [(symbol name, ty) | (name, ty) <- constructors]

naturalEnvironment :: Either String Environment
naturalEnvironment = defineInductive emptyEnvironment naturalDeclaration

naturalDeclaration :: InductiveDeclaration
naturalDeclaration = InductiveDeclaration (symbol "natural") (symbol "natural_induction") 0 0 [] (sort 0) [(symbol "zero", natural), (symbol "next", Pi Explicit natural natural)]

natural, zero, two, naturalMotive, successorMethod :: Term
natural = global "natural" []
zero = global "zero" []
two = successor (successor zero)
naturalMotive = Lambda Explicit natural natural
successorMethod = Lambda Explicit natural (Lambda Explicit natural (successor (Local 0)))

successor :: Term -> Term
successor = Apply Explicit (global "next" [])

naturalInduction :: Term -> Term -> Term -> Term -> Term
naturalInduction motive initial method value = apply Explicit (global "natural_induction" [level 0]) [motive, initial, method, value]

vectorEnvironment :: Either String Environment
vectorEnvironment = naturalEnvironment >>= (`defineInductive` vectorDeclaration)

vectorDeclaration :: InductiveDeclaration
vectorDeclaration =
  InductiveDeclaration
    (symbol "vector")
    (symbol "vector_induction")
    1
    1
    []
    (Pi Implicit (Sort (LParam 0)) (Pi Explicit natural (Sort (LParam 0))))
    [ (symbol "vector_empty", Pi Implicit (Sort (LParam 0)) (vectorAt (LParam 0) (Local 0) zero)),
      ( symbol "vector_cons",
        Pi Implicit (Sort (LParam 0))
          $ Pi Explicit natural
          $ Pi Explicit (Local 1)
          $ Pi Explicit (vectorAt (LParam 0) (Local 2) (Local 1))
          $ vectorAt (LParam 0) (Local 3) (successor (Local 2))
      )
    ]

vectorAt :: Level -> Term -> Term -> Term
vectorAt universe element = Apply Explicit (Apply Implicit (global "vector" [universe]) element)

vector :: Term -> Term -> Term
vector = vectorAt (level 0)

vectorEmpty, vectorOne, vectorReconstruction :: Term
vectorEmpty = Apply Implicit (global "vector_empty" [level 0]) natural
vectorOne = vectorCons zero zero vectorEmpty
vectorReconstruction =
  let motive = Lambda Explicit natural (Lambda Explicit (vector natural (Local 0)) (vector natural (Local 1)))
      method =
        Lambda Explicit natural
          $ Lambda Explicit natural
          $ Lambda Explicit (vector natural (Local 1))
          $ Lambda Explicit (vector natural (Local 2))
          $ vectorCons (Local 3) (Local 2) (Local 0)
   in apply Explicit (Apply Implicit (global "vector_induction" [level 0, level 0]) natural) [motive, vectorEmpty, method, successor zero, vectorOne]

vectorCons :: Term -> Term -> Term -> Term
vectorCons index first rest = apply Explicit (Apply Implicit (global "vector_cons" [level 0]) natural) [index, first, rest]

identityEnvironment :: Either String Environment
identityEnvironment = naturalEnvironment >>= (`defineInductive` identityDeclaration)

identityDeclaration :: InductiveDeclaration
identityDeclaration =
  InductiveDeclaration
    (symbol "identity")
    (symbol "identity_induction")
    2
    1
    []
    (Pi Implicit (Sort (LParam 0)) (Pi Explicit (Local 0) (Pi Explicit (Local 1) (Sort (LParam 0)))))
    [(symbol "reflexivity", Pi Implicit (Sort (LParam 0)) (Pi Implicit (Local 0) (identityAt (LParam 0) (Local 1) (Local 0) (Local 0))))]

identityAt :: Level -> Term -> Term -> Term -> Term
identityAt universe ty left right = apply Explicit (Apply Implicit (global "identity" [universe]) ty) [left, right]

identity :: Term -> Term -> Term -> Term
identity = identityAt (level 0)

reflexivity, transport, transportedIdentity :: Term
reflexivity = apply Implicit (global "reflexivity" [level 0]) [natural, zero]
transport =
  Lambda Explicit (Pi Explicit natural (sort 0))
    $ Lambda Explicit (Apply Explicit (Local 0) zero)
    $ let motive = Lambda Explicit natural (Lambda Explicit (identity natural zero (Local 0)) (Apply Explicit (Local 3) (Local 1)))
       in apply Explicit (apply Implicit (global "identity_induction" [level 0, level 0]) [natural, zero]) [motive, Local 0, zero, reflexivity]
transportedIdentity = Lambda Explicit (Pi Explicit natural (sort 0)) (Lambda Explicit (Apply Explicit (Local 0) zero) (Local 0))

bad :: Term
bad = global "bad" []

-- a container of two uniform parameters.
pairEnvironment :: Either String Environment
pairEnvironment = naturalEnvironment >>= (`defineInductive` InductiveDeclaration (symbol "pair") (symbol "pair_induction") 2 0 [] (Pi Explicit (sort 0) (Pi Explicit (sort 0) (sort 0))) [(symbol "pair_make", Pi Implicit (sort 0) (Pi Implicit (sort 0) (Pi Explicit (Local 1) (Pi Explicit (Local 1) (apply Explicit (global "pair" []) [Local 3, Local 2])))))])

-- a family of one uniform parameter and one constructor.
boxDeclaration :: Term -> InductiveDeclaration
boxDeclaration constructor = InductiveDeclaration (symbol "box") (symbol "box_induction") 1 0 [] (Pi Implicit (sort 0) (sort 0)) [(symbol "box_make", constructor)]

badDeclaration :: Term -> InductiveDeclaration
badDeclaration field = InductiveDeclaration (symbol "bad") (symbol "bad_induction") 0 0 [] (sort 0) [(symbol "bad_make", Pi Explicit field bad)]

apply :: Plicity -> Term -> [Term] -> Term
apply plicity = foldl (Apply plicity)

-- `witness A` holdeth a value of `A`; a `box` holdeth a type and a
-- witness of it.
boxEnvironment :: Either String Environment
boxEnvironment = do
  start <- naturalEnvironment
  witnesses <- defineInductive start (InductiveDeclaration (symbol "witness") (symbol "witness_induction") 1 0 [] (Pi Explicit (sort 0) (sort 0)) [(symbol "witness_make", Pi Implicit (sort 0) (Pi Explicit (Local 0) (Apply Explicit (global "witness" []) (Local 1))))])
  defineInductive witnesses (InductiveDeclaration (symbol "box") (symbol "box_induction") 0 0 [] (sort 1) [(symbol "put", Pi Explicit (sort 0) (Pi Explicit (Apply Explicit (global "witness" []) (Local 0)) box))])

-- `slow` reacheth `zero` after 2^60 steps. `boxes_at` nameth it only under a
-- binder in its step, which checking never evaluateth and quoting doth.
boxDefinitions :: [(String, Term, Term)]
boxDefinitions =
  [ ("double", Pi Explicit natural natural, Lambda Explicit natural (naturalInduction naturalMotive zero (Lambda Explicit natural (Lambda Explicit natural (successor (successor (Local 0))))) (Local 0))),
    ("boxes_at", Pi Explicit natural box, boxesAt slow)
  ]

slow :: Term
slow = naturalInduction naturalMotive zero (Lambda Explicit natural (Lambda Explicit natural (Local 0))) (iterate (Apply Explicit (global "double" [])) (successor zero) !! 60)

boxesAt :: Term -> Term
boxesAt value = Lambda Explicit natural (apply Explicit (global "natural_induction" [level 1]) [Lambda Explicit natural box, holding natural zero, Lambda Explicit natural (Lambda Explicit box (holding later (Lambda Explicit natural value))), Local 0])
  where
    holding ty field = apply Explicit (global "put" []) [ty, apply Explicit (Apply Implicit (global "witness_make" []) ty) [field]]
    later = Pi Explicit natural natural

-- as 'boxDefinitions', with `slow` named, so a folded quotation keepeth it.
namedBoxDefinitions :: [(String, Term, Term)]
namedBoxDefinitions = [definition | definition@("double", _, _) <- boxDefinitions] ++ [("slow", natural, slow), ("boxes_at", Pi Explicit natural box, boxesAt (global "slow" []))]

box :: Term
box = global "box" []

global :: String -> [Level] -> Term
global name = Global (symbol name)

symbol :: String -> SymbolId
symbol = SymbolId RootModule
