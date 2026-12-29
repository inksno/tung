-- source examples are checked again by the independent dependent kernel.
module Test.Source (group) where

import Data.Either (isLeft)
import Data.List (sortOn)
import Data.Map.Strict qualified as Map
import Test.Compile (bringNatural, compileProject, compileSource, naturalModule)
import Test.Harness (Test, expectEq)
import Test.Support
import Tung (SourceSpan (..))
import Tung.Core
import Tung.Source (DependencyKind (..), Hole (..), ProofDependency (..), SourceProgram, auditDependencies, auditName, auditProof, auditType, axiomAssumptions, inferSourceExpression, normaliseSourceExpression, parseSource, recoverSnapshotHoles, sorryAssumptions, sourceDefinitions, sourceEnvironment, sourceHoles, sourceSnapshot, typeOfName, verifyProof)

group :: IO [Test]
group = do
  library <- loadLibrary ["equal.tung"]
  pure (elaborationTests ++ shadowingTests ++ implicitInferenceTests ++ delayedComputationTests ++ assumptionTests ++ inspectTests library ++ proofAuditTests ++ recoveryTests ++ rejectionTests ++ writtenLevelTests)

shadowingTests :: [Test]
shadowingTests =
  [ normalisesTo label (compile source) actual expected
  | (label, source, actual, expected) <-
      [ ("a header binder may share its declaration's name", "let identity:[identity:ℤ; ℤ] ^ identity", "+1 identity", "+1"),
        ("a lambda binder may share its declaration's name", "let identity: [@A: *; A; A] ^ {identity ^ identity}", "+1 identity", "+1"),
        ("a local binding hides its enclosing declaration's name", "let value ^ (let value ^ +1 yield value)", "value", "+1"),
        ("a case variable may share its declaration's name", "let predecessor:[ℕ; ℕ] ^ {0 ^ 0, predecessor next ^ predecessor}", "2 predecessor", "1"),
        ("a local function's binder is not a recursive reference", "let outer:[ℤ; ℤ] ^ {x ^ (let inner ^ {inner ^ inner} yield x inner)}", "+1 outer", "+1"),
        ("capture surviveth fields and lets", "bundle box: * { value: ℤ } let keep: [ℤ; string; ℤ] ^ {x ^ (let stored ^ comatch box { value ^ x } yield {y ^ stored.value})}", "+1 keep 'ignored'", "+1"),
        ("a product parameter may share its alias's name", "let endo ^ [endo:*; endo; endo]", "endo", "[A:*; A; A]")
      ]
  ]

elaborationTests :: [Test]
elaborationTests =
  [ rejectContaining "identity requireth an explicit import" "unknown name '='" (compileSource sourceModule "let proof:0 = 0 ^ reflect"),
    expectEq "definitions retain their source identities" (Right [SymbolId sourceModule "alias", SymbolId sourceModule "identity"]) $ do
      program <- compileSource sourceModule (aliasSource ++ identitySource)
      pure (map fst (sourceDefinitions program)),
    accepts "source definitions carry kernel-checked judgements" (compile (aliasSource ++ identitySource) >>= validateDefinitions),
    expectEq "a source universe inhabiteth a larger universe" (Right True) $ do
      result <- inferIn "" "*"
      pure case (inferredTerm result, inferredType result) of
        (Sort lower, Sort upper) -> universeEntails (inferredConstraints result) (LevelEqual (LSucc lower) upper)
        _ -> False,
    normal "application substituteth the supplied type" identitySource "* identity *" (Sort LZero),
    accepts "each global use receiveth fresh universe arguments" (checkedIn identitySource "[A:*; x:A; A] identity identity"),
    normal "type aliases use the same application syntax" aliasSource "* alias" (Sort LZero),
    normal "a named type may annotate an ordinary function" "let identity_type ^ [A:*; x:A; A] let identity:identity_type ^ {A ^ {x ^ x}}" "identity" explicitIdentity,
    normal "an anonymous function is checked against its product" "let identity:[A:*; A; A] ^ {x ^ x}" "identity" explicitIdentity,
    normal "a lambda with typed binders inferreth its type" "let identity ^ {A:*, x:A ^ x}" "identity" explicitIdentity,
    normal "a lambda binder may be implicit" "let identity ^ {@A:*, x:A ^ x}" "identity" (Lambda Implicit (Sort LZero) (Lambda Explicit (Local 0) (Local 0))),
    normal "function is an ordinary name" "let function:[A:*; x:A; A] ^ x" "function" explicitIdentity,
    normal "a local definition preserveth the outer type binding" "let local:[A:*; x:A; A] ^ (let y:A ^ x yield y)" "local" explicitIdentity,
    normal "a local type alias preserveth its surrounding implicit binder" "let identity:[@A:*; x:A; A] ^ (let B ^ A yield x)" "identity" (Lambda Implicit (Sort LZero) (Lambda Explicit (Local 0) (Local 0))),
    expectEq "lexical shadowing preserveth local capture beneath a binder" (Right [nested 1, nested 0]) $ do
      program <- compile "let keep:[A:*; x:A; [A; A]] ^ (let y:A ^ x yield {x ^ y}) let shadow:[A:*; x:A; [A; A]] ^ {x ^ x}"
      mapM (fmap eraseLevels . normaliseSourceExpression program) ["keep", "shadow"],
    normal "an anonymous slot still shifteth surrounding binders" "let first:[A:*; x:A; _:A; A] ^ x" "first" (Lambda Explicit (Sort LZero) (Lambda Explicit (Local 0) (Lambda Explicit (Local 1) (Local 1)))),
    normal "explicit implicit types may follow value arguments" "let identity:[@A:*; x:A; A] ^ x" "* identity @*" (Sort LZero),
    normal "implicit arguments may be ordinary values" "let choose:[A:*; @x:A; A] ^ x" "* choose @*" (Sort LZero),
    normal "implicit arguments select declaration order" (aliasSource ++ "let constant:[@A:*; @B:*; x:A; _:B; A] ^ x") "* constant alias @* @([*; *])" (Sort LZero)
  ]
  where
    nested index = Lambda Explicit (Sort LZero) (Lambda Explicit (Local 0) (Lambda Explicit (Local 1) (Local index)))

implicitInferenceTests :: [Test]
implicitInferenceTests =
  [ normal "an explicit value determineth its omitted type argument" implicitIdentitySource "* identity" (Sort LZero),
    normal "an expected type specialiseth an omitted argument" (implicitIdentitySource ++ "let specialised:[*; *] ^ identity") "specialised" (Lambda Explicit (Sort LZero) (Local 0)),
    expectEq "unspecialised functions retain their implicit product" (Right implicitIdentityType) $ do
      result <- inferIn implicitIdentitySource "identity"
      pure (eraseLevels (inferredType result)),
    normal "higher-rank arguments retain their polymorphism" (implicitIdentitySource ++ "let Id ^ [@A:*; A; A] let pass:[f:Id; Id] ^ f") "identity pass" implicitIdentity,
    normal "a higher-rank lambda can be checked and passed" "let Id ^ [@A:*; A; A] let run:[f:Id; x:*; *] ^ x f" "{@A ^ {x ^ x}} run *" (Sort LZero),
    normal "checking introduceth an omitted implicit lambda binder" "let Id ^ [@A:*; A; A] let run:[f:Id; x:*; *] ^ x f" "{x ^ x} run *" (Sort LZero),
    normal "a neutral family determineth an omitted value" "let forward:[A:*; F:[A; *]; @x:A; value:x F; x F] ^ value let handler:[A:*; F:[A; *]; x:A; value:x F; x F] ^ A forward F value" "handler" familyIdentity,
    normal "local aliases do not duplicate an inference spine" (implicitIdentitySource ++ "let through:[A:*; x:A; A] ^ (let y ^ x yield y identity)") "through" explicitIdentity,
    normal "family inference solveth a pattern beneath a binder" "let family_id:[A:*; @F:[A; *]; [x:A; x F; x F]] ^ {x ^ {v ^ v}} let handler:[A:*; G:[A; *]; [x:A; x G; x G]] ^ A family_id" "handler" familyIdentity,
    normal "a later pattern solution dischargeth a delayed family equation" "let accept:[@F:[*; *]; x:*; v:x F; w:[y:*; y F; y F]; x F] ^ v let handler:[v:*; w:[y:*; *; *]; *] ^ * accept v w" "handler" (Lambda Explicit (Sort LZero) (Lambda Explicit (Pi Explicit (Sort LZero) (Pi Explicit (Sort LZero) (Sort LZero))) (Local 1))),
    -- with no other progress, `* ?F = * G` splitteth by first-order
    -- approximation into `?F = G`, as dependent.md specifieth.
    accepts "first-order approximation determineth a family from agreement at one argument" (compile "let pass:[@F:[*; *]; v:* F; * F] ^ v let good:[G:[*; *]; v:* G; * G] ^ v pass"),
    rejectContaining "a discarded implicit argument cannot be guessed" "a type is still unknown" (inferIn "let erase:[@A:*; x:*; *] ^ x" "* erase"),
    rejectContaining "one inferred type cannot same distinct rigid types" "cannot unify v1 with v0" (compile "let hath_≍:[@A:*; x:A; y:A; A] ^ x let bad:[A:*; B:*; x:A; y:B; A] ^ x hath_≍ y"),
    rejectContaining "self-application cannot infer a recursive argument type" "occurs check" (compile "let omega ^ {x ^ x x}"),
    rejectContaining "inferred domains cannot capture later binders" "a type is still unknown" (compile "let bad ^ {y ^ ({x ^ y}:[x:*; x])}")
  ]

delayedComputationTests :: [Test]
delayedComputationTests =
  [ accepts "conversion resumeth after a dictionary is selected" $
      compile "class provided:[A:*; *] { get:A } bizen:ℤ provided { get ^ +2 } let proof:(get @ℤ) = +2 ^ reflect",
    accepts "a solution typed by an unselected dictionary waiteth for instance search" $
      compile
        """
        type box:[A:*; *] {boxed:[A; A box]}
        let hath_≍:[@A:*; a:A; A] ^ a
        class mapping:[F:[*; *]; *] { over:[@A:*; @B:*; A F; [A; B]; B F] }
        bizen:box mapping { (a boxed) over f ^ (a f) boxed }
        let proof:[@A:*; b:A box; (b over hath_≍) = b] ^ match b {a boxed ^ reflect}
        """,
    normalisesTo "same eliminator results do not equate their delayed inputs" (compile (choices ++ "let answer ^ reflect accept right_evidence left_evidence")) "answer" "right",
    normalisesTo "native computation resumeth after its input is inferred" (compile (arithmetic "+3" ++ "let answer ^ reflect accept two")) "answer" "+2",
    rejectContaining "a postponed computed equation must still hold" "cannot unify" $
      compile (arithmetic "+4" ++ "let answer ^ reflect accept two")
  ]
  where
    choices =
      """
      type choice:* {left:choice, right:choice}
      type evidence:[x:choice; *] {left_evidence:left evidence, right_evidence:right evidence}
      let erase:[x:choice; choice] ^ match x {left ^ left, right ^ left}
      let accept:[@x:choice; @y:choice; _:(x erase) = (y erase); _:x evidence; _:y evidence; choice] ^ x

      """
    arithmetic expected =
      """
      let hath_+:[ℤ; ℤ; ℤ] ^ 'add_integer' foreign
      type amount:[n:ℤ; *] {two:+2 amount}

      """
        ++ "let accept:[@n:ℤ; _:(n hath_+ +1) = "
        ++ expected
        ++ "; _:n amount; ℤ] ^ n "

-- an `axiom` is a listed constant without a body, distinct from `sorry`.
assumptionTests :: [Test]
assumptionTests =
  [ expectEq "an axiom is listed and is not a sorry" (Right (["excluded: [two; two]"], [])) do
      program <- compile (twoSource ++ "axiom excluded: [p: two; two] show let uses: two ^ yea excluded")
      pure (axiomAssumptions program, sorryAssumptions program),
    normalisesTo "an axiom never unfoldeth" (compile (twoSource ++ "axiom excluded: [p: two; two] let uses: two ^ yea excluded")) "uses" "yea excluded",
    rejectContaining "an axiom annotation must be a type" "annotation is not a type" (compile (twoSource ++ "axiom wrong: yea")),
    rejectContaining "an axiom cannot enter a let block" "axiom assumptions must be top-level" (compile (twoSource ++ "let value ^ (let first ^ yea axiom inner: two yield first)")),
    rejectContaining "an axiom name is declared once" "repeat" (compile (twoSource ++ "axiom yea: two"))
  ]
  where
    twoSource = "type two: * { yea: two, nay: two } "

-- branch equations come from an ordinary dependent library function.
inspectTests :: Library -> [Test]
inspectTests library =
  [ normalisesTo
      "inspect retaineth computed branch equations and reduceth"
      (compile "let remembered:[b:two;two] ^ (b flip) inspect @two @{_ ^ two} {yea, known ^ (let k:(b flip) = yea ^ known yield nay), nay, known ^ (let k:(b flip) = nay ^ known yield yea)}" >>= validateDefinitions)
      "yea remembered"
      "yea",
    rejectContaining "inspect's equation nameth only its own branch" "cannot unify yea with nay" (compile "let wrong:[b:two;two] ^ b inspect @two @{_ ^ two} {yea,known ^ (let k:b = nay ^ known yield nay), nay,_ ^ yea}"),
    normalisesTo "inspect inferreth a result with a written motive" (compile "let swap ^ {b:two ^ b inspect @two @{_ ^ two} {yea,known ^ nay, nay,known ^ yea}}") "yea swap" "nay",
    normalisesAll
      "inspect supporteth dependent and outer-dependent results"
      ( compile
          """
          let choice:[b:two;*] ^ match b {yea ^ ℕ, nay ^ string}
          let dependent:[b:two;b choice] ^ b inspect {yea,known ^ 0, nay,known ^ 'x'}
          let retained:[b:two;b = b] ^ (b flip) inspect @two @{_ ^ b = b} {yea,known ^ reflect, nay,known ^ reflect}
          """
      )
      [("yea dependent", "0"), ("nay dependent", "'x'"), ("yea retained", "(reflect:yea = yea)")]
  ]
  where
    compile source = compileWith library "inspect.tung" ("bring equal.tung type two:* {yea:two, nay:two} let flip:[b:two;two] ^ match b {yea ^ nay, nay ^ yea} " ++ source)

proofAuditTests :: [Test]
proofAuditTests =
  [ expectEq "a proved private declaration ignoreth unrelated assumptions" (Right ("proved", "0 equal~= 0", [], Right ())) do
      program <- compile "axiom unused:ℕ let unfinished:ℕ ^ sorry let proved:0 = 0 ^ reflect"
      audited <- auditProof program "proved"
      pure (auditName audited, auditType audited, auditDependencies audited, verifyProof program True (Just []) audited),
    expectEq "dictionary proofs retain their axiom and obey an exact policy" (Right ([(SymbolId sourceModule "assumed", AxiomDependency)], [Right (), Right (), Left "axiom is not allowed: assumed"])) do
      program <- compile dictionaryProof
      audited <- auditProof program "proved"
      pure (dependencies audited, [verifyProof program True policy audited | policy <- [Nothing, Just ["assumed"], Just []]]),
    rejectContaining "an axiom policy rejecteth an unknown name" "unknown name 'missing'" do
      program <- compile "let proved:0 = 0 ^ reflect"
      auditProof program "proved" >>= verifyProof program True (Just ["missing"]),
    rejectContaining "an axiom policy rejecteth a name that is no axiom" "is not an axiom" do
      program <- compile "let proved:0 = 0 ^ reflect"
      auditProof program "proved" >>= verifyProof program True (Just ["proved"]),
    expectEq "a sorry only in an assumption's type preventeth strict certification" (Right (expectedTypeDependencies, [Left "unfinished proof: sorry", Right ()])) do
      program <- compile "axiom unfinished:(sorry:*)"
      audited <- auditProof program "unfinished"
      pure (dependencies audited, [verifyProof program strict Nothing audited | strict <- [True, False]]),
    expectEq "a host model's sorry preventeth certification and retaineth host trust" (Right (expectedHostDependencies, Left "unfinished proof: sorry")) do
      program <- compileProject naturalModule ("bring equal.tung " ++ hostModel) (Map.singleton "equal.tung" equalitySource)
      audited <- auditProof program "selected"
      pure (dependencies audited, verifyProof program True Nothing audited),
    expectEq "an inductive field retaineth its private type assumption" (Right [(SymbolId sourceModule "hidden", AxiomDependency)]) do
      program <- compile "axiom hidden:* type box:* { pack:[hidden;box] } let proved:[x:box;x = x] ^ reflect"
      dependencies <$> auditProof program "proved",
    expectEq "native computation in a proof type retaineth its trusted operation" (Right [(SymbolId sourceModule "add", HostDependency "add_natural")]) do
      program <- compile "let add:[ℕ;ℕ;ℕ] ^ 'add_natural' foreign let proved:(0 add 0) = 0 ^ reflect"
      dependencies <$> auditProof program "proved",
    expectEq "a reduced named type alias retaineth its source assumption" (Right [(SymbolId sourceModule "hidden", AxiomDependency)]) do
      program <-
        compile
          """
          axiom hidden:ℕ
          let ignore:[ℕ;*] ^ {_ ^ ℕ}
          let annotation:* ^ hidden ignore
          let proved:annotation ^ 0
          """
      dependencies <$> auditProof program "proved"
  ]
  where
    dependencies = sortOn fst . map (\ProofDependency {dependencySymbol, dependencyKind} -> (dependencySymbol, dependencyKind)) . auditDependencies
    expectedTypeDependencies = sortOn fst [(SymbolId sourceModule "unfinished", AxiomDependency), (SymbolId PrimitiveModule "sorry", SorryDependency)]
    -- a model is trusted only in its catalogued library file.
    naturalModule = SourceModule "number/natural.tung"
    expectedHostDependencies = sortOn fst [(SymbolId naturalModule "add", HostDependency "add_natural"), (SymbolId PrimitiveModule "sorry", SorryDependency)]
    dictionaryProof =
      """
      class law:[A:*;*] { rule:[x:A;x = x] }
      axiom assumed:[n:ℕ;n = n]
      bizen:ℕ law { rule ^ assumed }
      let proved:0 = 0 ^ 0 rule
      """
    hostModel =
      """
      let add:[ℕ;ℕ;ℕ] ^ 'add_natural' foreign {a, 0 ^ sorry {_:ℕ ^ a}, a, b next ^ (a add b) next}
      let selected:[ℕ;ℕ;ℕ] ^ add
      """

recoveryTests :: [Test]
recoveryTests =
  [ expectEq
      "goals survive an unrelated type error while proof checking stayeth strict"
      (True, [("A", [("A", "*"), ("x", "A")]), ("string", [("t", "string")])])
      (isLeft (compile typeFailure >>= (`auditProof` "proved")), goals typeFailure),
    expectEq
      "complete declarations retain goals on both sides of a parse error"
      (True, [("ℕ", [("n", "ℕ")]), ("string", [("t", "string")])])
      (isLeft (parseSource parseFailure), goals parseFailure),
    expectEq "a failed definition retaineth an earlier local goal without defining its name" [("ℕ", [("x", "ℕ")]), ("string", [])] $
      goals
        """
        let broken:[x:ℕ;ℕ] ^ (let unfinished:ℕ ^ sorry let invalid:ℕ ^ 'wrong' yield unfinished)
        let blocked:0 broken = 0 ^ sorry
        let independent:string ^ sorry
        """,
    expectEq
      "failed shadowing cannot expose a primitive to direct or transitive dependants"
      (replicate 3 [("ℤ", [("n", "ℤ")])])
      [ goals (failed ++ " let blocked:[n:float;float] ^ sorry let alias:* ^ float let transitive:[n:alias;alias] ^ sorry let independent:[n:ℤ;ℤ] ^ sorry")
      | failed <- ["let float:* ^ 'wrong'", "axiom float:+1", "let float:* ^ A let A:* ^ float"]
      ],
    expectEq "a failed bizen retaineth an earlier member's goal without supplying a dictionary" [("ℕ", [("x", "ℕ")]), ("string", [])] $
      goals
        """
        class pair:[A:*;*] { first:[A;A], second:A }
        bizen:ℕ pair { x first ^ sorry, second ^ 'wrong' }
        let blocked:(0 first) = 0 ^ sorry
        let independent:string ^ sorry
        """,
    -- only `sorry` maketh a goal, so a source without one is not checked
    -- again to be refused: `slow` would take a million million steps.
    expectEq "a refused source without `sorry` is not checked again for goals" [] $
      goals
        """
        let broken:ℕ ^ 'wrong'
        let count:[ℕ;ℕ] ^ {0 ^ 0, n next ^ n count}
        let slow:(1000000000000 count) = 0 ^ reflect
        """,
    expectEq "a final yield retaineth its goal beside a declaration error" [("ℕ", [])] $
      goals "let broken:ℕ ^ 'wrong' yield (sorry:ℕ)",
    expectEq "a checked final yield retaineth its goal" (Right [("ℕ", [])]) $
      map (\Hole {holeGoal, holeContext} -> (holeGoal, holeContext)) . sourceHoles <$> compile "yield (sorry:ℕ)",
    expectEq "a rejected bizen candidate cannot poison a later recovered goal" [("ℕ", [("x", "ℕ"), ("selected", "ℕ")])] $
      goals
        """
        class related:[A:*;B:*;*] { choose:[A;A] }
        bizen:[@A:*;A related string] { x choose ^ x }
        bizen:ℕ related ℕ { x choose ^ x }
        let wanted:[ℕ;ℕ] ^ choose @ℕ @string
        let proof:[x:ℕ;ℕ] ^ (let selected:ℕ ^ x wanted yield sorry)
        let broken:ℕ ^ 'wrong'
        """
  ]
  where
    goals = map (\Hole {holeGoal, holeContext} -> (holeGoal, holeContext)) . sortOn (fmap spanStart . holeSpan) . (\source -> recoverSnapshotHoles Map.empty RootModule (sourceSnapshot (bringNatural (equalitySource ++ source))) (Map.map sourceSnapshot naturalModule))
    typeFailure =
      """
      let before:[@A:*;x:A;A] ^ sorry
      let broken:ℕ ^ 'wrong'
      let after:[t:string;string] ^ sorry
      let proved:0 = 0 ^ reflect
      """
    parseFailure =
      """
      let before:[n:ℕ;ℕ] ^ sorry
      let broken:[ℕ;;ℕ] ^ 0
      let after:[t:string;string] ^ sorry
      """

rejectionTests :: [Test]
rejectionTests =
  [ rejectContaining "unknown names are rejected" "unknown name 'missing'" (compile "let unknown ^ missing"),
    rejectContaining "a binder annotation cannot see its own binder" "needs a type annotation" (compile "let loop ^ {loop:loop ^ loop}"),
    rejectContaining "self-application is rejected before normalisation" "application requireth a function" (compile "let omega ^ {x:* ^ x x}"),
    rejectContaining "a product domain must itself be a type" "annotation is not a type" (compile "let bad:[x:{y:* ^ y}; *] ^ *"),
    rejectContaining "a type cannot inhabit itself" "cannot unify * with v0" (compile "let bad:[u:*; u] ^ u"),
    rejectContaining "anonymous slots create no accessible binding" "`_` discardeth an input and is not a term" (compile "let bad:[A:*; _:A; A] ^ _"),
    accepts "a bare `@` leaveth an implicit input to inference" (compile "let one:[@A:*; @B:*; a:A; b:B; A] ^ a let skipped:[A:*; B:*; a:A; b:B; A] ^ a one @ @B b let ended:[A:*; a:A; A] ^ a one @A @ a"),
    -- the first `one` skippeth `@A` and taketh `B` as its written input.
    rejectContaining "`@ B` is a skip and then an input" "cannot unify" (compile "let one:[@A:*; a:A; b:A; A] ^ a let bad:[A:*; B:*; a:A; b:A; A] ^ a one @ B"),
    rejectContaining "`@_` skippeth no input" "a bare `@` leaveth an implicit one to inference or search" (compile "let one:[@A:*; a:A; A] ^ a let bad:[A:*; a:A; A] ^ a one @_"),
    rejectContaining "a skipped input that nothing determineth is an error" "unknown" (compile "let one:[@A:*; @B:*; a:A; A] ^ a let bad:[A:*; a:A; A] ^ a one @A @"),
    rejectContaining "a function discardeth an implicit input by name" "an input is discarded by '@_'" (compile "let bad:[@A:*; a:A; A] ^ {@, a ^ a}"),
    rejectContaining "local names do not escape their scope" "unknown name 'inside'" (compile "let local ^ (let inside ^ * yield inside) let outside ^ inside"),
    rejectContaining "a shadowing value cannot be resolved as the former type" "annotation is not a type" (compile "let bad:[@A:*; x:A; A] ^ (let A ^ x let y:A ^ x yield y)"),
    -- a top-level let is never generalised over its holes.
    rejectContaining "a let whose type is undetermined is rejected" "write the polymorphic parameters" (compile "let unknown ^ {x ^ x}"),
    accepts "a let's omitted result is inferred" (compile "let identity: [@A: *; x: A;] ^ x let same: [A: *; A; A] ^ {x ^ x identity}"),
    rejectContaining "`_` is no result" "`_` discardeth an input" (compile "let identity: [a: *; _] ^ a"),
    rejectContaining "an inferred slot type without a use is rejected" "write the polymorphic parameters" (compile "let identity: [x:;] ^ x"),
    -- `?f x` is pruned to `?f`, so the type function is solved.
    expectEq "a hole drops a local that its solution cannot see" (Right "[@A: * @u; @B: [* @u; * @v]; A B; A B]") $
      compile "let lift:[@a:*; @f:[*; *]; x: a f; a f] ^ x let twice:[@a:*; @f:[*; *]; x: a f; a f] ^ (x lift) lift" >>= (`typeOfName` "twice"),
    -- a shown signature nameth each free level, skipping `u`, which nameth a
    -- value here; a type that storeth a universe lieth one above it.
    expectEq "a signature nameth each free universe level" (Right ["* @(v + 1)", "[* @v; * @w; * @v]", "* @(v + 1)", "[* @v; * @(w + 1)]"]) $
      compile "let u: * ^ * let pair: [*; *; *] ^ {a, b ^ a} type wrap: [*] { wrap_of: [A: *; wrap] } let higher: [*; *] ^ {_ ^ [A: *; A]}"
        >>= \program -> traverse (typeOfName program) ["u", "pair", "wrap", "higher"],
    accepts "reflect proveth an equation that holdeth by computation" $
      compile "let one: ℕ ^ 1 let checked: one = 1 ^ reflect",
    rejectContaining "reflect cannot prove unequal values" "cannot unify 1 with 2" $
      compile "let wrong: 1 = 2 ^ reflect",
    expectEq "goals keep definitions folded unless they reach a constructor or variable" (Right ["(b app c) = (b app c)", "(first cons (leftover app (b app c))) = (first cons ((leftover app b) app c))"]) $
      map holeGoal . reverse . sourceHoles
        <$> compile
          """
          type lst:[A:*; *] { nil:A lst, cons:[A; A lst; A lst] }
          let app:[@A:*; l:A lst; r:A lst; A lst] ^ match l { nil ^ r, x cons leftover ^ x cons (leftover app r) }
          let assoc:[@A:*; a:A lst; b:A lst; c:A lst; (a app (b app c)) = ((a app b) app c)] ^
            match a { nil ^ sorry, first cons leftover ^ sorry }
          """,
    expectEq "a declared type is stored as written, and an alias of a type former unfoldeth" (Right ["[a: natural~ℕ; (a twice) equal~= (a add a)]", "[natural~ℕ; natural~ℕ]"]) do
      program <-
        compile
          """
          let endo:[A:*; *] ^ [A; A]
          let add:[a:ℕ; b:ℕ; ℕ] ^ match b { 0 ^ a, b′ next ^ (a add b′) next }
          let twice:[n:ℕ; ℕ] ^ n add n
          let doubled:[n:ℕ; (n twice) = (n add n)] ^ reflect
          let step: ℕ endo ^ {n ^ n twice}
          """
      traverse (typeOfName program) ["doubled", "step"],
    -- `e` dependeth on `n`, so the match reverteth it; each method's domain
    -- is the goal at a constructor, which keepeth `twice` folded.
    expectEq "a match's reverted inputs keep definitions folded" (Right 1) $ do
      program <-
        compile
          """
          let add:[a:ℕ; b:ℕ; ℕ] ^ match b { 0 ^ a, b′ next ^ (a add b′) next }
          let twice:[n:ℕ; ℕ] ^ n add n
          let kept:[n:ℕ; e:(n twice) = (n twice); (n twice) = (n twice)] ^ match n { 0 ^ e, m next ^ e }
          """
      pure (length [() | (symbol, result) <- sourceDefinitions program, symbolName symbol == "kept", Global name _ <- subterms (inferredTerm result), symbolName name == "recur ℕ"]),
    expectEq "a case function's input domains keep definitions folded" (Right 1) $ do
      program <-
        compile
          """
          let add:[a:ℕ; b:ℕ; ℕ] ^ match b { 0 ^ a, b′ next ^ (a add b′) next }
          let twice:[n:ℕ; ℕ] ^ n add n
          let given:[n:ℕ; f:[m:ℕ; (m twice) = (m twice); ℕ]; ℕ] ^ n f reflect
          let kept:[n:ℕ; ℕ] ^ n given { 0, _ ^ 0, m next, _ ^ m }
          """
      pure (length [() | (symbol, result) <- sourceDefinitions program, symbolName symbol == "kept", Global name _ <- subterms (inferredTerm result), symbolName name == "recur ℕ"]),
    expectEq "a constructor's field keepeth definitions folded" (Right "[@a: natural~ℕ; (a twice) equal~= (a twice); a kept]") $ do
      program <-
        compile
          """
          let add:[a:ℕ; b:ℕ; ℕ] ^ match b { 0 ^ a, b′ next ^ (a add b′) next }
          let twice:[n:ℕ; ℕ] ^ n add n
          type kept: [n: ℕ; *] { keep: [e: (n twice) = (n twice); n kept] }
          """
      typeOfName program "keep",
    -- `?m twice = b twice` fixeth `?m` as `b` by the inputs; unfolded, `twice`
    -- hideth `?m` under a stuck match and the hole stayeth unknown.
    accepts "two applications of one definition are unified by their inputs before unfolding" $
      compile
        """
        let add:[a:ℕ; b:ℕ; ℕ] ^ match b { 0 ^ a, b′ next ^ (a add b′) next }
        let twice:[n:ℕ; ℕ] ^ n add n
        let proof_of:[@m:ℕ; e:(m twice) = (m twice); ℕ] ^ m
        let chosen:[b:ℕ; e:(b twice) = (b twice); (e proof_of) = b] ^ reflect
        """,
    -- the goal fixeth `r` before the input is checked; from the input,
    -- abstracting `?r a a` in `a = a` would give `{_, b ^ b = b}`, which the
    -- goal's relation is not.
    accepts "a result that nameth an omitted family learneth it from the goal first" $
      compile
        """
        type kept: [A: *; r: [A; A; *]; *] { keep: [A kept r] }
        let make: [@A: *; @r: [A; A; *]; x: A; p: [a: A; a r a]; A kept r] ^ keep
        let reflexive: [a: ℕ; a = a] ^ reflect
        let made: ℕ kept {a, b ^ a = b} ^ 0 make {a ^ a reflexive}
        """,
    -- each unfolding of `grow` copieth the pair its inputs already failed
    -- on; compared afresh, thirty of them would take 2³⁰ steps.
    rejectContaining "a pair found unequal is not compared again" "cannot unify v0 with v1" $
      let grown local = iterate (\inner -> "(" ++ inner ++ " grow)") local !! 30
       in compile
            ( "type tree: * { leaf: tree, node: [l: tree; r: tree; tree] }\n"
                ++ "let grow: [t: tree; tree] ^ t node t\n"
                ++ ("let same: [a: tree; b: tree; " ++ grown "a" ++ " = " ++ grown "b" ++ "] ^ reflect")
            ),
    accepts "an eta-expanded local index is matched as the local" $
      compile "let use:[f:[ℕ; ℕ]; g:[ℕ; ℕ]; e:{n ^ n f} = {n ^ n g}; f = g] ^ match e { reflect ^ reflect }",
    rejectContaining "a lambda that is no eta-expanded local is no index variable" "each index of an indexed family" $
      compile "let use:[f:[ℕ; ℕ]; g:[ℕ; ℕ]; e:{n ^ n f} = {n ^ (n g) next}; f = g] ^ match e { reflect ^ reflect }",
    expectEq "goals show fields, chained fields, and calls through fields" (Right ["p.age = p.age", "h.child.age = h.child.age", "(x f).age = (x f).age", "(x h.run y) = (x h.run y)"]) $
      map holeGoal . reverse . sourceHoles
        <$> compile
          """
          bundle person:* { age:ℤ }
          bundle holder:* { child:person, run:[ℤ; ℤ; ℤ] }
          let plain:[p:person; p.age = p.age] ^ sorry
          let chained:[h:holder; h.child.age = h.child.age] ^ sorry
          let applied:[f:[ℤ; person]; x:ℤ; (x f).age = (x f).age] ^ sorry
          let called:[h:holder; x:ℤ; y:ℤ; (x h.run y) = (x h.run y)] ^ sorry
          """,
    expectEq "dependent field types and goal contexts retain their names" (Right ("[a: packed; a.value equal~= a.value]", "[a: packed; a.value equal~= a.value]", [("p.value = p.value", [("p", "packed"), ("q", "p.value = p.value")])])) do
      program <-
        compile
          """
          bundle packed:* { value:ℤ, sure:value = value }
          let inferred ^ {p:packed ^ p.sure}
          let unfinished:[p:packed; q:p.value = p.value; p.value = p.value] ^ sorry
          """
      ty <- typeOfName program "inferred"
      audited <- auditProof program "inferred"
      pure (ty, auditType audited, [(holeGoal, holeContext) | Hole {holeGoal, holeContext} <- sourceHoles program]),
    expectEq "field goals use receiver syntax for imported types" (Right ["p.age = p.age"]) $
      map holeGoal . sourceHoles
        <$> compileProject
          sourceModule
          (equalitySource ++ "bring people.tung other let proof:[p:other~person; p.age = p.age] ^ sorry")
          (Map.singleton "people.tung" "show bundle person:* { age:ℤ }"),
    expectEq "a sorry recordeth its goal and named context" (Right [("A", [("A", "*"), ("b", "A box"), ("a", "A")])]) $
      map (\Hole {holeGoal, holeContext} -> (holeGoal, holeContext)) . sourceHoles
        <$> compile "type box:[A:*; *] {boxed:[A; A box]} let unbox:[@A:*; b:A box; A] ^ match b { a boxed ^ sorry }",
    expectEq "matching a proof rewriteth its index" (Right "[@A: * @u; @a, @b: A; a equal~= b; b equal~= a]") $
      compile "let symmetry: [@A: *; @x: A; @y: A; p: x = y; y = x] ^ match p { reflect ^ reflect }" >>= (`typeOfName` "symmetry"),
    expectEq "a constructor slot after implicit slots matcheth its input" (Right "[@A: * @u; @a, @b: A; a equal~= b; b equal~= a]") $
      compile "let symmetry: [@A: *; @x: A; @y: A; reflect: x = y; y = x] ^ reflect" >>= (`typeOfName` "symmetry")
  ]

identitySource, implicitIdentitySource, aliasSource :: String
identitySource = "let identity:[A:*; x:A; A] ^ x "
implicitIdentitySource = "let identity:[@A:*; x:A; A] ^ x "
aliasSource = "let alias:[A:*; *] ^ A "

explicitIdentity, implicitIdentity, implicitIdentityType, familyIdentity :: Term
explicitIdentity = Lambda Explicit (Sort LZero) (Lambda Explicit (Local 0) (Local 0))
implicitIdentity = Lambda Implicit (Sort LZero) (Lambda Explicit (Local 0) (Local 0))
implicitIdentityType = Pi Implicit (Sort LZero) (Pi Explicit (Local 0) (Local 1))
familyIdentity = Lambda Explicit (Sort LZero) (Lambda Explicit (Pi Explicit (Local 0) (Sort LZero)) (Lambda Explicit (Local 1) (Lambda Explicit (Apply Explicit (Local 1) (Local 0)) (Local 0))))

sourceModule :: ModuleId
sourceModule = SourceModule "example.tung"

compile :: String -> Either String SourceProgram
compile = compileWithEquality "example.tung"

-- `* @u` writeth a level, a universe parameter of its declaration that
-- inference neither lowereth nor equateth with another, as lean's are.
writtenLevelTests :: [Test]
writtenLevelTests =
  [ -- inferred, `raise` would take the least sort `u`, and `types` `[* @0; * @0]`.
    expectEq "a written level is a parameter that inference keepeth" (Right [(2, Pi Explicit (Sort (LParam 0)) (Sort (LMax (LParam 0) (LParam 1)))), (1, Sort (LSucc (LParam 0)))]) do
      program <- compile (raise ++ " let raised ^ raise let types ^ [* @u; * @u]")
      pure [(inferredUniverses result, inferredType result) | name <- ["raised", "types"], (symbol, result) <- sourceDefinitions program, symbolName symbol == name],
    -- a free inferred level taketh a name after the written ones.
    expectEq "a signature nameth its written levels" (Right ["[* @u; * @(u ⊔ v)]", "* @((u + 1) ⊔ (v + 1))", "[@A: * @u; @B: * @v; A; B; A]"]) do
      program <- compile (raise ++ " let above: * @((u ⊔ v) + 1) ^ [* @u; * @v] let first: [@A: * @u; @B: *; A; B; A] ^ {a, _ ^ a}")
      traverse (typeOfName program) ["raise", "above", "first"],
    -- a level that others bound below is their least combination; one that a
    -- written level boundeth above cannot be named and taketh its least value.
    expectEq "a bounded inferred level showeth its least value" (Right ["[A: * @u; [A; A; * @v]; * @(u ⊔ v)]", "[* @w; * @0; * @w]"]) do
      program <- compile "type related: [A: *; relation: [A; A; *]; *] { make: [a: A; b: A; a relation b; A related relation] } type box: [A: * @w; B: *; * @w] { put: [A; B; A box B] }"
      traverse (typeOfName program) ["related", "box"],
    accepts "a raise putteth a type in a higher universe" (compile (raise ++ " type unit: * { only: unit } let raised: * @1 ^ unit raise let small: * @0 ^ unit")),
    rejectContaining "a written level holdeth for every level" "needeth u = v" (compile "let same: [A: * @u; * @v] ^ A"),
    rejectContaining "a field cannot pin a written level" "needeth u ≤ 0" (compile "type small: [A: * @u; * @0] { make: [A; A small] }"),
    rejectContaining "a level name is fresh" "'u' nameth a value" (compile "let bad: [u: *; * @u] ^ u"),
    rejectContaining "a level is named in its declaration's type" "the level 'w' is not written" (compile "let bad: * @1 ^ * @w"),
    rejectContaining "a written level is built from names, numbers, + n, and ⊔" "a written level is" (compile "let bad: * @(u + u) ^ *"),
    -- these numbers are 2^63 and 2^64 + 1, which no machine word holdeth.
    rejectContaining "a written level is small" "at most 32" (compile "let bad: * @9223372036854775808 ^ *"),
    rejectContaining "a written level's step doth not wrap" "at most 32" (compile "let bad: * @(u + 18446744073709551617) ^ *"),
    rejectContaining "a written universe is applied in parentheses" "`*` taketh one written level" (compile "let bad: * @u @v ^ *")
  ]
  where
    raise = "type raise: [A: * @u; * @(u ⊔ v)] { make: [A; A raise] }"

inferIn :: String -> String -> Either String Inferred
inferIn source expression = compile source >>= (`inferSourceExpression` expression)

checkedIn :: String -> String -> Either String ()
checkedIn source expression = do
  program <- compile source
  result <- inferSourceExpression program expression
  validate (sourceEnvironment program) result

normal :: String -> String -> String -> Term -> Test
normal label source expression expected = expectEq label (Right expected) $ do
  program <- compile source
  eraseLevels <$> normaliseSourceExpression program expression
