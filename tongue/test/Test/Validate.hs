-- structural reuse across scopes and duplicate labels, binders, operations, and members.
module Test.Validate (group) where

import Data.Map.Strict qualified as Map
import Test.Harness (Test, checkSource, expectEq, expectFailure)
import Tung.Source (snapshotImportPaths, sourceSnapshot)

group :: IO [Test]
group =
  pure $
    map (uncurry validationOk) accepted
      ++ map (\(name, expected, source) -> validationErr name expected source) rejected

accepted :: [(String, String)]
accepted =
  [ ("distinct declarations", "type _pair: * { pair: _pair } class hath_≍:[a:*; *] { let same:[a; a] }"),
    ("explicit aliases override colliding defaults", "bring collection/list.tung data_list bring syntax/list.tung syntax_list"),
    ("explicit aliases distinguish extension-sharing paths", "bring a.tung one bring a.extra.tung two"),
    ("explicit aliases distinguish dotted directories", "bring pkg.one/query.tung one bring pkg.two/query.tung two"),
    ("field names may repeat in separate types", "type first: * { first_of: [x: ℤ; first] } type second: * { second_of: [x: ℤ; second] }")
  ]

rejected :: [(String, String, String)]
rejected =
  [ ("a top-level declaration hath a name", "a top-level let requireth a name", "let _ ≔ +1"),
    ("colliding default use aliases", "bring namespace 'list' nameth both 'collection/list.tung' and 'syntax/list.tung'", "bring collection/list.tung bring syntax/list.tung"),
    ("duplicate class declarations", "top-level name repeateth 'hath_≍'", "show class hath_≍:[a:*; *] {} class hath_≍:[a:*; *] {}"),
    ("type alias and data declarations share a namespace", "top-level name repeateth 'hath_≍'", "type hath_≍: * {} let hath_≍:* ≔ ℤ"),
    ("a class and its member share a namespace", "top-level name repeateth 'hath_≍'", "class hath_≍:[a:*; *] { let hath_≍:[a; a] }"),
    ("a type and its constructor share a namespace", "top-level name repeateth 'hath_≍'", "type hath_≍: * { hath_≍: hath_≍ }"),
    ("a class and a let share a namespace", "top-level name repeateth 'hath_≍'", "class hath_≍:[a:*; *] {} let hath_≍ ≔ +1"),
    ("extension-sharing paths retain colliding default aliases", "bring namespace 'a' nameth both 'a.tung' and 'a.extra.tung'", "bring a.tung bring a.extra.tung"),
    ("duplicate type alias parameter", "'a' is bound twice in one row", "let bad:[a:*; a:*; *] ≔ a"),
    ("duplicate constructor", "top-level name repeateth 'hath_≍'", "type bad: * { hath_≍: bad, hath_≍: bad }"),
    ("duplicate class member", "top-level name repeateth 'op'", "class bad:[a:*; *] { let op:[a; a] let op:[a; a] }"),
    ("a law and a member share one namespace", "top-level name repeateth 'hath_≍'", "bring is.tung class bad:[a:*; *] { let hath_≍:[a; a] let hath_≍:[x: a; (x hath_≍) = x] }"),
    ("duplicate bizen member", "bizen member repeateth 'op'", "bizen:ℤ bad { let op: [x:;] ≔ x let op: [y:;] ≔ y }")
  ]

validationOk :: String -> String -> Test
validationOk name = validationCase name Nothing

validationErr :: String -> String -> String -> Test
validationErr name expected = validationCase name (Just expected)

-- a `bring` path that nothing provideth is an empty module here.
validationCase :: String -> Maybe String -> String -> Test
validationCase name expected source =
  let imports = Map.fromList [(path, "") | path <- snapshotImportPaths (sourceSnapshot source)]
      result = checkSource False source (Map.difference imports libraryPaths)
   in maybe (expectEq name "type ok" result) (\fragment -> expectFailure name "type error:" fragment result) expected
  where
    libraryPaths = Map.fromList [(path, ()) | path <- ["collection/list.tung", "often.tung", "is.tung"]]
