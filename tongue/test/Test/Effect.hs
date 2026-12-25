-- effects, trusted host bindings, text literals, and the dependent runner.
module Test.Effect (group) where

import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Test.Compile (compileProject, naturalModule)
import Test.Harness (Test, expectEq)
import Test.Support
import Tung.Core
import Tung.Run (ioHost, renderRuntime, runYield)
import Tung.Source (inferSourceExpression, normaliseSourceExpression, parseSource, sourceEnvironment)

group :: IO [Test]
group = do
  example <- fixtureSource "effect_loop.tung"
  library <- loadLibrary ["_foreign.tung", "mockingbird.tung", "finite/one.tung", "type/option.tung", "logic/and.tung"]
  pure (hostSchemaTests ++ yieldTests ++ tests library example)

-- public erasure requireth a complete, validated typing judgement.
yieldTests :: [Test]
yieldTests =
  [ do
      program <- either fail pure (compileAs "yield.tung" "")
      host <- ioHost []
      let integer = Global (SymbolId PrimitiveModule "ℤ") []
          literal = Literal (SymbolId PrimitiveModule "ℤ") (IntegerValue 7)
          wrong = Inferred 0 [] (Apply Explicit (Lambda Explicit (Sort LZero) (Local 0)) literal) integer
      checked <- either fail pure (infer (sourceEnvironment program) literal)
      actual <- traverse (runYield host program) [checked, wrong]
      first <- either fail pure (compileAs "yield.tung" "let value ^ +7")
      second <- either fail pure (compileAs "yield.tung" "let value ^ 'other'")
      borrowed <- either fail pure (inferSourceExpression first "value")
      transferred <- traverse (\owner -> runYield host owner borrowed) [first, second]
      expectEq
        "yield validateth its judgement in the supplied environment before erasure"
        [Right "+7", Left "cannot unify normal forms", Right "+7", Left "cannot unify normal forms"]
        (map (fmap renderRuntime) (actual ++ transferred))
  ]

tests :: Library -> String -> [Test]
tests library example =
  [ expectEq "the effect example writeth, repeateth, and readeth through the host" (Right (Right 0, "tung tung \nwhat is thy name? hail, sumi!\n")) $
      run example ["sumi"],
    expectEq "a host effect reporteth an absent line as none" (Right (Right 0, "tung tung \nwhat is thy name? nobody\n")) $
      run example [],
    expectEq "a fast effect loopeth until input endeth" (Right (Right 0, "a\nb\n")) $
      run (withoutMain example ++ "let main:𝟙 effect ^ echo ") ["a", "b"],
    expectEq "building an effect performeth nothing; only main is executed" (Right (Right 0, "")) $
      run (prelude ++ "let unused:𝟙 effect ^ 'never' write let main:𝟙 effect ^ only effect_pure ") [],
    expectEq "a bind continuation is inspected after the preceding host action" (Right (Left "reached sorry", "before")) $
      run (prelude ++ "let main:𝟙 effect ^ ('before' write) effect_bind (sorry:[𝟙; 𝟙 effect]) ") [],
    expectEq "a performed effect computeth every result field before its continuation" (Right (Left "reached sorry", "")) $
      run
        ( prelude
            ++ """
               type box: * { box_of: [nested: ℤ option; box] }
               let main:𝟙 effect ^
                 ((((sorry:ℤ) some) box_of) effect_pure) effect_bind {_ ^ 'never' write}

               """
        )
        [],
    -- each call's inputs are evaluated when it is performed, so the count
    -- holdeth no chain of pending additions.
    expectEq "a fast function carrieth a value between rounds" (Right (Right 0, "20000")) $
      run
        ( prelude
            ++ """
               let plus:[ℤ; ℤ; ℤ] ^ 'add_integer' foreign
               fast count:[whole: ℤ; 𝟙 effect] ^ read effect_bind {
                 none ^ (whole integer_to_string) write,
                 _ some ^ (whole plus +1) count
               }
               let main:𝟙 effect ^ +0 count

               """
        )
        (replicate 20000 ""),
    expectEq "a fast main may name itself" (Right (Right 0, "a\n")) $
      run (prelude ++ "fast main:𝟙 effect ^ read effect_bind {none ^ only effect_pure, line some ^ (line write) effect_bind {_ ^ ('\\n' write) effect_bind {_ ^ main}}} ") ["a"],
    expectEq "mockingbird's sage is a fast fixed point that loopeth until input endeth" (Right (Right 0, "a\nb\n")) $
      run (prelude ++ "bring mockingbird.tung let main:𝟙 effect ^ {loop ^ read effect_bind {none ^ only effect_pure, line some ^ (line write) effect_bind {_ ^ ('\\n' write) effect_bind {_ ^ loop}}}} sage ") ["a", "b"],
    expectEq "a fast declaration may be universe-polymorphic" (Right (Right 0, "xx")) $
      run
        ( prelude
            ++ """
               fast twice:[@A: *; n: 𝟙 option; step: A effect; A effect] ^ match n {
                 none ^ step,
                 _ some ^ step effect_bind {_ ^ none twice step}
               }
               let main:𝟙 effect ^ (only some) twice ('x' write)

               """
        )
        [],
    expectEq "a fast call doth not unfold during checking" (Right False) $ do
      program <- compile (prelude ++ "fast turn:𝟙 effect ^ (only effect_pure) effect_bind {_ ^ turn} ")
      left <- normaliseSourceExpression program "turn"
      right <- normaliseSourceExpression program "(only effect_pure) effect_bind {_ ^ turn}"
      pure (eraseLevels left == eraseLevels right),
    rejectContaining "a fast type endeth in an effect, so it cannot inhabit an empty type" "must end in an effect" $
      compile (prelude ++ "type none_at_all:* {} fast absurd:none_at_all ^ absurd "),
    rejectContaining "a fast function's result is an effect" "must end in an effect" $
      compile (prelude ++ "fast forever:[𝟙; 𝟙] ^ {x ^ x forever} "),
    rejectContaining "a looping effect let is pointed to fast" "'echo' needs a structurally decreasing input; an effect that loopeth without bound is a fast declaration" $
      compile (prelude ++ "let echo:𝟙 effect ^ read effect_bind {none ^ only effect_pure, _ some ^ echo} "),
    rejectContaining "a fast declaration nameth itself" "one that doth not is a let" $
      compile (prelude ++ "fast still:𝟙 effect ^ only effect_pure "),
    rejectContaining "a fast declaration requireth an annotation" "requireth a type annotation" $
      parseSource "fast echo ^ echo ",
    rejectContaining "a fast declaration cannot bind a host key" "a foreign binding is a let, not fast" $
      parseSource "fast write:[string; 𝟙 effect] ^ 'write' foreign ",
    rejectContaining "fast declarations cannot enter a let block" "must be top-level" $
      parseSource "let value ^ (fast again:𝟙 effect ^ again yield *) ",
    expectEq "binding a pure effect doth not reduce during checking" (Right False) $ do
      program <- compile prelude
      left <- normaliseSourceExpression program "(only effect_pure) effect_bind {x ^ x effect_pure}"
      right <- normaliseSourceExpression program "only effect_pure"
      pure (eraseLevels left == eraseLevels right),
    expectEq "same string literals convert and different ones do not" (Right [True, False]) $ do
      program <- compile (prelude ++ "type same:[@A:*; x:A; [A; *]] { refl:(x same @A x) } ")
      pure [either (const False) (const True) (inferSourceExpression program source) | source <- ["(refl : 'a' same 'a')", "(refl : 'a' same 'b')"]],
    expectEq "a string literal hath the primitive string type" (Right True) $ do
      program <- compile prelude
      literal <- inferSourceExpression program "'hello'"
      text <- normaliseSourceExpression program "string"
      pure (eraseLevels (inferredType literal) == eraseLevels text),
    rejectContaining "an unknown host key is rejected" "unknown host key 'launch'" $
      compile "let launch:* ^ 'launch' foreign ",
    rejectContaining "a host type must match its catalogue signature" "requireth a different type" $
      compile "let pure:[@A:*; A; A] ^ 'effect_pure' foreign ",
    rejectContaining "an effect operation cannot use a different effect type" "requireth a different type" $
      compile "type _box:[A:*; *] { box:[A; A _box] } let pure:[@A:*; A; A _box] ^ 'effect_pure' foreign ",
    rejectContaining "host data is identified by its declaration" "requireth a different type" $
      compile "type 𝟙:* { only:𝟙 } let write:[string; 𝟙 effect] ^ 'write' foreign ",
    rejectContaining "one host key cannot be bound twice" "already bound" $
      compile (prelude ++ "let other:[string; 𝟙 effect] ^ 'write' foreign "),
    -- a model is the binding's body: checked against its annotation, with
    -- calls of its own name as structural recursion, for a pure operation.
    rejectContaining "a model is checked against the binding's type" "cannot unify" $
      compile "let plus:[ℕ; ℕ; ℕ] ^ 'add_natural' foreign {a, b ^ +1} ",
    -- a model that differed from the native operation on one literal would
    -- prove `𝟘`, so each is checked against the operation's equations, in
    -- whatever file it standeth. the library's own models check with it.
    accepts "any file may give a model that computeth as the host doth" $
      compileAlone (prelude ++ "let plus:[ℕ; ℕ; ℕ] ^ 'add_natural' foreign {a, 0 ^ a, a, b next ^ (a plus b) next} "),
    rejectContaining "a model of the library's file must compute as the host doth" "equation 1" $
      compileWith library "number/natural.tung" (concat (Map.elems naturalModule) ++ " let plus:[ℕ; ℕ; ℕ] ^ 'add_natural' foreign {a, _ ^ a} "),
    rejectContaining "a model that differeth on one literal is rejected" "equation 1" $
      compileAlone (prelude ++ "let plus:[ℕ; ℕ; ℕ] ^ 'add_natural' foreign {a, 0 ^ a, 7, 1 ^ 9, a, b next ^ (a plus b) next} "),
    rejectContaining "a sign's model is checked at zero" "equation 0" $
      compile "bring number/natural.tung let minus:[ℤ; ℤ] ^ 'negate_integer' foreign {n nonnegative ^ n next_negative, n next_negative ^ (n next) nonnegative} ",
    rejectContaining "a model whose equations name another operation needeth it bound" "needeth host key 'add_natural' bound first" $
      compileAlone "let times:[ℕ; ℕ; ℕ] ^ 'multiply_natural' foreign {_, _ ^ 0} ",
    rejectContaining "an operation without equations hath no model" "may have no model" $
      compileAlone "let shown:[ℕ; string] ^ 'natural_to_string' foreign {_ ^ ''} ",
    rejectContaining "only a pure operation hath a model" "cannot have a model" $
      compile "let wrap:[@A:*; a: A; A effect] ^ 'effect_pure' foreign sorry ",
    rejectContaining "without a model, a foreign annotation cannot bind inputs" "cannot bind inputs" $
      parseSource "let plus:[m: ℕ; n: ℕ; ℕ] ^ 'add_natural' foreign ",
    rejectContaining "a foreign binding requireth an annotation" "requireth a type annotation" $
      parseSource "let effect ^ 'effect' foreign ",
    rejectContaining "foreign cannot appear inside an expression" "only an annotated top-level let" $
      parseSource "let value:* ^ ('effect' foreign) ",
    rejectContaining "foreign bindings cannot enter a let block" "must be top-level" $
      parseSource "let value ^ (let write:[string; 𝟙 effect] ^ 'write' foreign yield *) ",
    rejectContaining "a family cannot hide negative recursion inside an effect" "direct saturated family application" $
      compile (prelude ++ "type bad:* { make:[[bad; 𝟙] effect; bad] } "),
    rejectContaining "main requireth a unit effect type" "main requireth a unit effect type" $
      run (prelude ++ "let main:(string option) effect ^ read ") [],
    rejectContaining "a runnable program requireth main" "requireth a top-level main" $
      run prelude []
  ]
  where
    compile = compileWith library "effect_example.tung"
    -- beside a file of `ℕ` that bindeth no host key.
    compileAlone = compileWith (withModules (Map.toList naturalModule) library) "effect_example.tung"
    -- a simulated host readeth queued lines and recordeth written text.
    run source inputs = compile source >>= (`runSimulated` inputs)

-- the expected identities alone cannot establish a host data representation.
hostSchemaTests :: [Test]
hostSchemaTests =
  [ malformed
      "an empty canonical truth type cannot receive a host result"
      truthBinding
      [("finite/two.tung", "show type 𝟚:* {} ")],
    rejectContaining "a data family cannot counterfeit an opaque task handle" "requireth a different type" $
      compileProject
        (SourceModule "host_schema.tung")
        "bring type/task.tung let fork:[@A:*; A effect; (A task) effect] ^ 'fork' foreign"
        (Map.singleton "type/task.tung" "show type task:[A:*; *] { done:[A; A task] }"),
    malformed
      "a canonical option requireth its named constructors"
      """
      bring type/option.tung
      let read:(string option) effect ^ 'read' foreign

      """
      [("type/option.tung", "show type option:[A:*; *] { absent:A option, present:[A; A option] } ")],
    malformed
      "a canonical list requireth its element field type"
      """
      bring collection/list.tung
      let to_string:[unicode list; string] ^ 'list_to_string' foreign

      """
      [("collection/list.tung", wrongList)],
    malformed
      "nested host schemas validate their stored data"
      """
      bring web/request.tung
      bring web/response.tung
      let serve:[ℕ; [request; response effect]; string effect] ^ 'serve' foreign

      """
      [ ( "web/request.tung",
          """
          bring collection/table.tung
          show bundle request:* { method:string, target:string, headers:string table string, body:string }

          """
        ),
        ( "web/response.tung",
          """
          bring collection/table.tung
          show bundle response:* { status:ℕ, headers:string table string, body:string }

          """
        ),
        ( "collection/table.tung",
          """
          bring collection/list.tung
          bring logic/and.tung
          show type table:[A:*; B:*; *] { from_list:[(A ∧ B) list; A table B] }

          """
        ),
        ("logic/and.tung", "show type ∧:[A:*; B:*; *] { ⸴:[A; B; A ∧ B] } "),
        ("collection/list.tung", wrongList)
      ],
    malformed
      "a host bundle's fields keep their catalogued order"
      """
      bring collection/list.tung
      bring logic/or.tung
      bring process/outcome.tung
      let run:[string; string list; (string ∨ process_outcome) effect] ^ 'run_process' foreign

      """
      [ ("process/outcome.tung", "show bundle process_outcome:* { status:ℤ, errors:string, output:string } "),
        ("collection/list.tung", "show type list:[A:*; *] { empty:A list, ‥:[A; A list; A list] } "),
        ("logic/or.tung", "show type ∨:[A:*; B:*; *] { inject₀:[A; A ∨ B], inject₁:[B; A ∨ B] } ")
      ],
    normalisesTo "canonical host constructors may be reordered" (compileProject (SourceModule "host_schema.tung") truthBinding (Map.singleton "finite/two.tung" "show type 𝟚:* { nay:𝟚, yea:𝟚 } ")) "+0 same +0" "yea"
  ]
  where
    truthBinding =
      """
      bring finite/two.tung
      let same:[ℤ; ℤ; 𝟚] ^ 'equal_integer' foreign

      """
    wrongList = "show type list:[A:*; *] { empty:A list, ‥:[ℤ; A list; A list] } "
    malformed label source modules = rejectContaining label "requireth its catalogued constructors" (compileProject (SourceModule "host_schema.tung") source (Map.fromList modules))

-- main is the example's final declaration.
withoutMain :: String -> String
withoutMain = unlines . takeWhile (not . isPrefixOf "let main:") . lines

-- the library's host bindings, unit, and option.
prelude :: String
prelude = "bring _foreign.tung bring finite/one.tung bring type/option.tung "
