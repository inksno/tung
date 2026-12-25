-- bare and qualified lookup, ambiguity, exports, shadowing, and bundle access.
module Test.Name (group) where

import Data.Map.Strict qualified as Map
import Test.Compile (compileProject, compileSource)
import Test.Harness (Test, expectEq, integerSource, typeErrWith, typeOkWith)
import Test.Support (rejectContaining)
import Tung (ModuleId (..))
import Tung.Source (typeOfName)

group :: IO [Test]
group = pure (resolutionCases ++ [lookupCase])

resolutionCases :: [Test]
resolutionCases =
  [ typeOkWith "unique imported value may be bare" "bring left.tung let ok:ℤ ^ foo" leftOnly,
    typeErrWith "unknown qualified namespace" "unknown name 'right~foo'" "bring left.tung let bad ^ right~foo" leftOnly,
    typeErrWith "bare imported types are ambiguous" "ambiguous name '_box' is shown by right~_box and left~_box" "bring left.tung bring right.tung let bad:_box ^ left~box" both,
    typeErrWith "private values stay hidden when qualified" "unknown name 'public~hidden'" "bring public.tung let bad ^ public~hidden" publicOnly,
    typeErrWith "private types stay hidden when qualified" "unknown name 'private_type~secret'" "bring private_type.tung let bad:private_type~secret ^ +1" privateType,
    typeOkWith "qualified lookup remaineth distinct from field access" "bring public.tung bundle holder: * { visible: string } let public ^ comatch holder { visible ^ 'field' } let qualified:ℤ ^ public~visible let field:string ^ public.visible" publicOnly,
    typeOkWith "a qualified name can be re-exported" "bring middle.tung let bare:ℤ ^ value let qualified:ℤ ^ middle~value" reexported,
    typeErrWith "an ordinary use doth not re-export" "unknown name 'value'" "bring closed.tung let bad ^ value" notReexported,
    typeErrWith "an unknown re-export is rejected" "cannot show unknown name 'missing'" "show missing" Map.empty,
    typeErrWith "an ambiguous bare re-export is rejected" "ambiguous name 'foo' is shown by right~foo and left~foo" "bring left.tung bring right.tung show foo" both,
    typeErrWith "bare imported type aliases are ambiguous" "ambiguous name 'token' is shown by string_type~token and integer_type~token" "bring integer_type.tung bring string_type.tung let id:[x: token; token] ^ x" aliasImports,
    typeOkWith "qualification resolveth type alias ambiguity" "bring integer_type.tung bring string_type.tung let integer_id:[x: integer_type~token; integer_type~token] ^ x let string_id:[x: string_type~token; string_type~token] ^ x" aliasImports,
    typeErrWith "an ambiguous type re-export is rejected" "ambiguous name 'token' is shown by string_type~token and integer_type~token" "bring integer_type.tung bring string_type.tung show token" aliasImports,
    typeOkWith "one show publisheth a type and its constructor" "bring data_middle.tung let ok:ℤ _box ^ +1 box" dataReexport,
    typeOkWith "a class export carrieth methods and bizen evidence" "bring identity.tung let ok:ℤ ^ +1 identity" identityExport,
    typeOkWith "show re-exporteth a class" "bring identity_middle.tung let ok:ℤ ^ +1 identity" classReexport,
    typeOkWith "constructor pattern is exhaustive after re-export" "bring data_middle.tung let unbox:[ℤ _box; ℤ] ^ { x box ^ x }" dataReexport,
    typeOkWith "dotted filename preserveth its short default alias" "bring a.extra.tung let ok:ℤ ^ a~foo" dottedFileImport,
    typeOkWith "a dotted directory doth not alter the default basename alias" "bring pkg.one/query.tung let ok:ℤ ^ query~foo" dottedDirectoryImport
  ]
    -- `ℕ` is a library type: its names are brought, qualified, and shadowed
    -- as any other's, though the compiler keepeth its literals.
    ++ [ typeOkWith "a natural's constructor and another type's are told apart by qualification" (chains ++ "let up:[ℕ; ℕ] ^ natural~next let on:[chain; chain] ^ chain~next let count:[chain; ℕ] ^ {end ^ 0, c chain~next ^ (c count) natural~next} let below:[ℕ; ℕ] ^ {0 ^ 0, n natural~next ^ n}") withChain,
         typeErrWith "a natural's constructor hath no precedence over another's" "ambiguous name 'next' is shown by" (chains ++ "let up:[ℕ; ℕ] ^ next") withChain,
         typeErrWith "another type's constructor doth not match a natural" "the match is not exhaustive: missing natural~next" (chains ++ "let below:[ℕ; ℕ] ^ {0 ^ 0, n chain~next ^ n}") withChain,
         typeErrWith "the natural type must be brought" "unknown name 'ℕ'" "# number/natural.tung is not brought\nlet bad:ℕ ^ 0" Map.empty,
         typeErrWith "a natural's constructor must be brought" "unknown name 'next'" "let bad ^ 0 next" Map.empty,
         typeOkWith "a literal needeth no bring" "let three ^ 3" Map.empty
       ]
    ++ [ rejectContaining label "must be declared as the compiler knoweth it" (compileSource (SourceModule "number/natural.tung") source)
       | (label, source) <-
           [ ("the natural type cannot be declared with another constructor", "type ℕ: * { zero: ℕ, next: [ℕ; ℕ], other: ℕ }"),
             ("the natural type cannot be declared with its constructors changed about", "type ℕ: * { next: [ℕ; ℕ], zero: ℕ }")
           ]
       ]
  where
    chains = "bring chain.tung bring number/natural.tung "
    withChain = Map.fromList [("chain.tung", "show type chain: * { end: chain, next: [chain; chain] }")]
    leftOnly = Map.fromList [("left.tung", moduleSource 1)]
    both = Map.fromList [("left.tung", moduleSource 1), ("right.tung", moduleSource 2)]
    publicOnly = Map.fromList [("public.tung", "let hidden ^ +0 show let visible ^ +1")]
    privateType = Map.fromList [("private_type.tung", "let secret:* ^ ℤ")]
    reexported =
      Map.fromList
        [ ("base.tung", "show let value ^ +1"),
          ("middle.tung", "bring base.tung show base~value")
        ]
    notReexported =
      Map.fromList
        [ ("base.tung", "show let value ^ +1"),
          ("closed.tung", "bring base.tung")
        ]
    dataReexport =
      Map.fromList
        [ ("data_base.tung", "show type _box: [a:*; *] { box: [a; a _box] }"),
          ("data_middle.tung", "bring data_base.tung show data_base~_box, data_base~box")
        ]
    identityExport =
      Map.fromList
        [ ("identity.tung", "show class hath_identity:[a:*; *] { identity:[a; a] } bizen:ℤ hath_identity { x identity ^ x }")
        ]
    classReexport =
      Map.fromList
        [ ("identity_base.tung", "show class hath_identity:[a:*; *] { identity:[a; a] } bizen:ℤ hath_identity { x identity ^ x }"),
          ("identity_middle.tung", "bring identity_base.tung show identity_base~hath_identity, identity_base~identity")
        ]
    aliasImports =
      Map.fromList
        [ ("integer_type.tung", "show let token:* ^ ℤ"),
          ("string_type.tung", "show let token:* ^ string")
        ]
    dottedFileImport = Map.singleton "a.extra.tung" (moduleSource 1)
    dottedDirectoryImport = Map.singleton "pkg.one/query.tung" (moduleSource 1)

moduleSource :: Int -> String
moduleSource value = "show type _box: * { box: _box } show let foo:ℤ ^ " ++ integerSource value

lookupCase :: Test
lookupCase = expectEq "lookup imported value" (Right "ℤ") (compileProject (SourceModule "main.tung") "bring left.tung" imports >>= (`typeOfName` "foo"))
  where
    imports = Map.fromList [("left.tung", moduleSource 1)]
