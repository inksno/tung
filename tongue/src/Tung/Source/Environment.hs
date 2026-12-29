-- | checked module state, visible names, exports, and class registries. import
-- aliases change visibility, while kernel identities remain fixed.
--
-- a newly checked module's own bodies, metadata, checking references, names,
-- and registries are interned through `Tung.Identity.internSymbols`, and
-- recorded results share those bodies; imported definitions are not walked
-- again. `sourceHoles` returneth a checked module's goals.
module Tung.Source.Environment
  ( SourceProgram (..),
    sourceEnvironment,
    sourceExports,
    sourceHoles,
    sourceNames,
    Hole (..),
    Report (..),
    Names (..),
    NameBinding (..),
    ClassInfo (..),
    ClassUse (..),
    requiredName,
    lookupName,
    resolveVisible,
    bindingSymbol,
    BundleField (..),
    bundleFields,
    fieldAccessor,
    displayName,
    briefName,
    insertName,
    withoutName,
    bindLocal,
    ambiguousName,
    repeated,
    symbolOf,
    mergeClass,
    registerClass,
    registerInstance,
    exportIntroduced,
    exportNames,
    reexportNames,
    typeOfName,
    renderTermIn,
    renderSignature,
    sorryAssumptions,
    axiomAssumptions,
    sourceDefinitions,
    sourceGlobal,
    globals,
    internProgram,
    internNames,
  )
where

import Control.Monad (foldM, forM_)
import Control.Monad.Trans.State.Strict (evalStateT)
import Data.Foldable (fold)
import Data.Functor.Identity (Identity (..))
import Data.List (intercalate, isPrefixOf, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import GHC.Generics (Generic)
import Tung.Core.Check qualified as K
import Tung.Core.Normalise qualified as N
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (ModuleId (..), SymbolId (..), inducedFamily, internSymbols, lastQualifiedSegment, modelledHost, recordFields, recordParents)
import Tung.Source.Error qualified as Error
import Tung.Source.Level (leastParameters, parameterLevel)
import Tung.Source.Render (renderTermLevelled, renderTermWith)
import Tung.Token (SourceFailure, SourceSpan)

data SourceProgram = SourceProgram
  { programEnvironment :: K.Environment,
    checkedDefinitions :: [(SymbolId, K.Inferred)],
    -- visible names: local definitions, qualified imports, and unambiguous
    -- bare imports. local definitions shadow bare imports.
    globalNames :: Names,
    localNames :: Set.Set String,
    programExports :: Names,
    -- the goal and named context of each `sorry` in this module, newest first.
    programHoles :: [Hole],
    -- resolved source references survive computation during elaboration.
    programReferences :: Map.Map SymbolId (Set.Set SymbolId),
    -- each written name that checking resolved to a global, by its span,
    -- and whether the global nameth a type.
    programNames :: [(SourceSpan, SymbolId, Bool)],
    -- the level names the declaration being checked writeth, as `* @u`, each
    -- with the universe parameter it is; empty between declarations.
    programLevels :: Map.Map String Int,
    -- each checked definition's written level names, by universe parameter
    -- index, for display; a definition without them is absent.
    programLevelNames :: Map.Map SymbolId [String]
  }
  deriving stock (Eq, Show, Generic)

-- only this module's new definitions are walked. imported definition bodies
-- and map subtrees remain shared with their checked modules.
internProgram :: Globals -> SourceProgram -> SourceProgram
internProgram imported program@SourceProgram {..} =
  program
    { programEnvironment = K.Environment (Map.union own imported),
      checkedDefinitions = [(intern symbol, checked symbol) | (symbol, _) <- checkedDefinitions],
      globalNames = internNames intern globalNames,
      programExports = internNames intern programExports,
      programReferences = Map.union (Map.mapKeysMonotonic intern (Map.map (Set.mapMonotonic intern) ownReferences)) inheritedReferences,
      programLevelNames = Map.mapKeys intern programLevelNames
    }
  where
    definitions = globals programEnvironment
    intern = internSymbols definitions
    own = Map.map (mapDefinitionSymbols intern) (Map.difference definitions imported)
    ownReferences = Map.restrictKeys programReferences (Map.keysSet own)
    inheritedReferences = Map.withoutKeys programReferences (Map.keysSet own)
    -- recorded source definitions are this module's transparent constants
    -- and fixpoints. reuse their rewritten trees rather than retaining and
    -- walking them twice.
    checked symbol = case own Map.! symbol of
      Definition {definitionUniverses, definitionConstraints, definitionType, definitionBody}
        | Just term <- sourceBody definitionBody -> K.Inferred definitionUniverses definitionConstraints term definitionType
      _ -> error "recorded source definition hath no body"

-- the supplied interner preserveth identity and therefore map ordering.
-- visible names retain their spelling; only resolved identities are shared.
internNames :: (SymbolId -> SymbolId) -> Names -> Names
internNames intern Names {nameTable, nameClasses} =
  Names (Map.map binding nameTable) (Map.mapKeysMonotonic intern (Map.map registry nameClasses))
  where
    binding = \case
      FreshName symbol universes -> FreshName (intern symbol) universes
      FixedName symbol levels -> FixedName (intern symbol) levels
      ambiguous@AmbiguousName {} -> ambiguous
      inherited@InheritedName {} -> inherited
    registry info@ClassInfo {..} =
      info
        { classParents = map intern classParents,
          classInstances = map intern classInstances,
          classInherited = map intern classInherited,
          classFallbacks = map intern classFallbacks,
          classRequirements = map use classRequirements,
          classHoldings = map use classHoldings
        }
    use (ClassUse used positions) = ClassUse (binding used) positions

-- public accessors are ordinary functions. an exported record selector would
-- let callers replace a checked environment even with its constructor hidden.
sourceEnvironment :: SourceProgram -> K.Environment
sourceEnvironment = programEnvironment

sourceExports :: SourceProgram -> Names
sourceExports = programExports

sourceHoles :: SourceProgram -> [Hole]
sourceHoles = programHoles

sourceNames :: SourceProgram -> [(SourceSpan, SymbolId, Bool)]
sourceNames = programNames

-- what checking a declaration reporteth beside its result, whether it
-- succeeded or not: the goal of each `sorry` and each resolved written name.
data Report = Report
  { reportHoles :: [Hole],
    reportNames :: [(SourceSpan, SymbolId, Bool)]
  }
  deriving stock (Eq, Show)

instance Semigroup Report where
  Report holes names <> Report moreHoles moreNames = Report (holes ++ moreHoles) (names ++ moreNames)

instance Monoid Report where
  mempty = Report [] []

data Hole = Hole
  { holeSpan :: Maybe SourceSpan,
    holeGoal :: String,
    -- named locals, outermost first, with their types.
    holeContext :: [(String, String)]
  }
  deriving stock (Eq, Show, Generic)

data NameBinding
  = FreshName SymbolId Int
  | FixedName SymbolId [Level]
  | -- a bare name shown by several imports; qualification selecteth one.
    AmbiguousName [String]
  | -- while a bundle is checked, a parent's field: the parent's marked input,
    -- the fields read from it in turn, and what the name meant before.
    InheritedName String [String] (Maybe NameBinding)
  deriving stock (Eq, Show, Generic)

-- visible names and the instances registered for each class family. every
-- class hath an entry, so membership also identifieth dictionary types.
data Names = Names
  { nameTable :: Map.Map String NameBinding,
    nameClasses :: Map.Map SymbolId ClassInfo
  }
  deriving stock (Eq, Show, Generic)

-- a class is a one-constructor family. its first fields hold its parents (see
-- `Tung.Source.Parent`); then cometh one explicit field per member, in
-- declaration order.
data ClassInfo = ClassInfo
  { classMembers :: [String],
    -- parent classes, which an instance's dictionary also needeth.
    classParents :: [SymbolId],
    -- for each parent, how the dictionary holdeth it: whole, as one field, or
    -- merged, as the pieces that no earlier parent hath. a piece is the fields
    -- to read in turn from the parent's own dictionary.
    classPieces :: [Maybe [[Int]]],
    -- registered instances, oldest first. they outrank inherited instances.
    classInstances :: [SymbolId],
    -- instances that project this class from a child class's dictionary.
    classInherited :: [SymbolId],
    -- for each class parameter, whether instance search findeth it (`* out`)
    -- rather than requiring it known, as lean's `outParam` doth.
    classOutputs :: [Bool],
    -- instances written `bizen fallback`, tried only for a goal whose
    -- inputs stay unknown, as lean's `default_instance` is.
    classFallbacks :: [SymbolId],
    -- the header's requirements, and every ancestor, near or far, where each
    -- argument is one of the class's explicit parameters.
    classRequirements :: [ClassUse],
    classHoldings :: [ClassUse]
  }
  deriving stock (Eq, Show, Generic)

-- a class applied to some of another's explicit parameters, by position.
data ClassUse = ClassUse NameBinding [Int]
  deriving stock (Eq, Show, Generic)

-- the name that a requirement bound for a slot's class calleth its own class
-- by, since the module need not see that class.
requiredName :: SymbolId -> String
requiredName symbol = "#class " ++ show symbol

mergeClass :: ClassInfo -> ClassInfo -> ClassInfo
mergeClass left right =
  left
    { classInstances = nub (classInstances left ++ classInstances right),
      classInherited = nub (classInherited left ++ classInherited right),
      classFallbacks = nub (classFallbacks left ++ classFallbacks right)
    }

-- instances are global, so registration also exporteth them wherever the
-- class itself is visible to importers.
registerInstance :: Bool -> Bool -> SymbolId -> SymbolId -> SourceProgram -> SourceProgram
registerInstance inherited fallback family instanceSymbol program@SourceProgram {globalNames, programExports} =
  program {globalNames = add globalNames, programExports = add programExports}
  where
    add names = names {nameClasses = Map.adjust register family (nameClasses names)}
    register info
      | inherited = info {classInherited = nub (classInherited info ++ [instanceSymbol])}
      | otherwise =
          info
            { classInstances = nub (classInstances info ++ [instanceSymbol]),
              classFallbacks = [instanceSymbol | fallback] ++ classFallbacks info
            }

lookupName :: String -> Names -> Maybe NameBinding
lookupName name Names {nameTable, nameClasses} = case name of
  '#' : 'c' : 'l' : 'a' : 's' : 's' : ' ' : _ ->
    listToMaybe [binding | ClassInfo {classRequirements} <- Map.elems nameClasses, ClassUse binding _ <- classRequirements, fmap requiredName (bindingSymbol binding) == Just name]
  _ -> Map.lookup name nameTable

resolveVisible :: String -> Names -> Either String SymbolId
resolveVisible name names = case lookupName name names of
  Just (AmbiguousName modules) -> Left (ambiguousName name modules)
  binding -> maybe (Left ("unknown name '" ++ name ++ "'")) Right (binding >>= bindingSymbol)

-- the hidden accessor of a bundle's field.
fieldAccessor :: SymbolId -> String -> SymbolId
fieldAccessor family field = family {symbolName = symbolName family ++ "." ++ field}

-- a name that `value.name` reacheth on a bundle, with the fields to read in
-- turn, and whether it holdeth a parent whole.
data BundleField = BundleField {fieldName :: String, fieldPath :: [String], fieldHoldsParent :: Bool}

-- a bundle's own fields, each parent among them and followed by what it
-- reacheth itself.
bundleFields :: Globals -> SymbolId -> Maybe [BundleField]
bundleFields definitions family = do
  Definition {definitionBody = TypeConstructor InductiveInfo {inductiveConstructorInfo = [(constructor, _)]}} <- Map.lookup family definitions
  fields <- recordFields constructor
  let parents = recordParents constructor
      through name
        | name `elem` parents,
          Just Definition {definitionType} <- Map.lookup (fieldAccessor family name) definitions,
          (Global parent _, _) <- termSpine (snd (termTelescope definitionType)) =
            [field {fieldPath = name : fieldPath field} | field <- fold (bundleFields definitions parent)]
        | otherwise = []
  pure (concat [BundleField name [name] (name `elem` parents) : through name | name <- fields])

-- imported identities print through a visible qualified alias; local and
-- primitive identities retain their bare names. aliases never change equality.
displayName :: Names -> SymbolId -> String
displayName = spelling False

-- goals prefer a visible bare name; an identity without one printeth as
-- 'displayName' doth.
briefName :: Names -> SymbolId -> String
briefName = spelling True

spelling :: Bool -> Names -> SymbolId -> String
spelling bare names identity
  | Just family <- inducedFamily identity = "recur " ++ spelling bare names family
  | Just host <- modelledHost identity = spelling bare names host
  | otherwise = fromMaybe (symbolName identity) (listToMaybe ([name | bare, name <- visible, '~' `notElem` name] ++ [name | name <- visible, '~' `elem` name]))
  where
    visible = [name | (name, binding) <- Map.toList (nameTable names), bindingSymbol binding == Just identity]

insertName :: String -> NameBinding -> Names -> Names
insertName name binding names = names {nameTable = Map.insert name binding (nameTable names)}

withoutName :: String -> Names -> Names
withoutName name names = names {nameTable = Map.delete name (nameTable names)}

bindingSymbol :: NameBinding -> Maybe SymbolId
bindingSymbol (FreshName identity _) = Just identity
bindingSymbol (FixedName identity _) = Just identity
bindingSymbol (AmbiguousName _) = Nothing
bindingSymbol InheritedName {} = Nothing

ambiguousName :: String -> [String] -> String
ambiguousName name modules = "ambiguous name '" ++ name ++ "' is shown by " ++ intercalate " and " [space ++ "~" ++ name | space <- modules] ++ "; qualify it"

bindLocal :: String -> NameBinding -> SourceProgram -> SourceProgram
bindLocal name binding program@SourceProgram {..} =
  program {globalNames = insertName name binding globalNames, localNames = Set.insert name localNames}

-- types, classes, constructors, members, and definitions share one namespace.
repeated :: Set.Set String -> [String] -> Either SourceFailure ()
repeated declared names =
  forM_ (take 1 [name | (index, name) <- zip [0 :: Int ..] names, name `Set.member` declared || name `elem` take index names]) \name ->
    Error.failure ("top-level name repeateth '" ++ name ++ "'")

symbolOf :: String -> SourceProgram -> Either SourceFailure SymbolId
symbolOf name SourceProgram {globalNames} = case lookupName name globalNames of
  Just (FreshName symbol _) -> pure symbol
  _ -> Error.failure ("missing generated name '" ++ name ++ "'")

registerClass :: SymbolId -> ClassInfo -> Names -> Names
registerClass symbol info names = names {nameClasses = Map.insertWith keep symbol info (nameClasses names)}
  where
    keep _ existing = existing

-- a shown declaration exporteth the names and class metadata it introduceth.
exportIntroduced :: SourceProgram -> SourceProgram -> SourceProgram
exportIntroduced before after = exportNames (Set.difference (localNames after) (localNames before)) after

-- group insertion exporteth only the names of its individually shown members.
exportNames :: Set.Set String -> SourceProgram -> SourceProgram
exportNames introduced after@SourceProgram {globalNames, programExports} =
  let exported = Map.restrictKeys (nameTable globalNames) introduced
      shownClasses = Map.restrictKeys (nameClasses globalNames) (Set.fromList (mapMaybe bindingSymbol (Map.elems exported)))
   in after {programExports = programExports {nameTable = Map.union exported (nameTable programExports), nameClasses = Map.unionWith mergeClass (nameClasses programExports) shownClasses}}

-- re-exported names keep their identities and class registries. a qualified
-- source name is shown under its last segment.
reexportNames :: SourceProgram -> [String] -> Either SourceFailure SourceProgram
reexportNames = foldM reexport
  where
    reexport current@SourceProgram {globalNames, programExports} name = case lookupName name globalNames of
      Just (AmbiguousName namespaces) -> Error.failure (ambiguousName name namespaces)
      Just binding
        | Just identity <- bindingSymbol binding ->
            pure
              current
                { programExports =
                    programExports
                      { nameTable = Map.insert (lastQualifiedSegment name) binding (nameTable programExports),
                        nameClasses = maybe id (Map.insertWith mergeClass identity) (Map.lookup identity (nameClasses globalNames)) (nameClasses programExports)
                      }
                }
      _ -> Error.failure ("cannot show unknown name '" ++ name ++ "'")

-- the module's shown declarations, bizens, and `main` that depend on
-- `sorry`, directly or through any definition their bodies use; a bizen with a
-- law proved by `sorry` is one. a host binding is a program, not an
-- assumption.
sorryAssumptions :: SourceProgram -> [String]
sorryAssumptions program@SourceProgram {..} =
  [describe symbol | (symbol, _) <- reverse checkedDefinitions, reported symbol, assumes symbol]
  where
    definitions = globals programEnvironment
    -- definitions may refer to themselves, so the search walketh backwards
    -- from `sorry` through the users of each definition.
    users = Map.fromListWith (++) [(used, [user]) | (user, Definition {definitionBody}) <- Map.toList definitions, Just term <- [sourceBody definitionBody], used <- nub [symbol | Global symbol _ <- subterms term]]
    reach seen [] = seen
    reach seen (symbol : rest)
      | symbol `Set.member` seen = reach seen rest
      | otherwise = reach (Set.insert symbol seen) (Map.findWithDefault [] symbol users ++ rest)
    assuming = reach Set.empty [SymbolId PrimitiveModule "sorry"]
    assumes symbol = symbol `Set.member` assuming
    shown = Set.fromList (mapMaybe bindingSymbol (Map.elems (nameTable programExports)))
    reported symbol = symbol `Set.member` shown || isInstance symbol || symbolName symbol == "main"
    isInstance symbol = "#instance_" `isPrefixOf` symbolName symbol
    describe symbol
      | isInstance symbol = "bizen " ++ maybe "?" (renderClosed program . definitionType) (Map.lookup symbol definitions)
      | otherwise = displayName globalNames symbol

-- the module's own `axiom` assumptions, each with its type.
axiomAssumptions :: SourceProgram -> [String]
axiomAssumptions program@SourceProgram {..} =
  [ name ++ ": " ++ renderClosed program definitionType
  | name <- Set.toList localNames,
    Just symbol <- [lookupName name globalNames >>= bindingSymbol],
    Just Definition {definitionType, definitionBody = Assumption} <- [Map.lookup symbol (globals programEnvironment)]
  ]

-- partially apply the globals and names once to share the accessor index
-- across a batch of goals or proof dependencies. failed or unnamed projections
-- keep their core spelling; display never changeth a typing result.
renderTermIn :: Globals -> (SymbolId -> String) -> K.Context -> [String] -> Term -> String
renderTermIn definitions display = renderTermInWith (renderTermWith display) definitions

renderTermInWith :: ([String] -> Term -> String) -> Globals -> K.Context -> [String] -> Term -> String
renderTermInWith shown definitions = \context names term -> shown names (walk (Just context) term)
  where
    accessors =
      Map.fromList
        [ ((symbol {symbolName = family}, index), symbol)
        | (symbol, Definition {definitionBody = Transparent body}) <- Map.toList definitions,
          (family, '.' : field) <- [break (== '.') (symbolName symbol)],
          not (null family),
          not (null field),
          Field index (Local 0) <- [result body]
        ]
    result (Lambda _ _ body) = result body
    result term = term
    typed = either (const Nothing) Just . (`evalStateT` U.universes [])
    walk context = \case
      Pi plicity domain codomain -> Pi plicity (walk context domain) (walk (under context domain) codomain)
      Lambda plicity domain body -> Lambda plicity (walk context domain) (walk (under context domain) body)
      Let annotation value body ->
        let inner = do
              current <- context
              ty <- typed (K.evaluate definitions current annotation)
              evaluated <- typed (K.evaluate definitions current value)
              pure (K.Context (evaluated : K.contextValues current) (ty : K.contextTypes current))
         in Let (walk context annotation) (walk context value) (walk inner body)
      Field index value ->
        let receiver = walk context value
         in fromMaybe (Field index receiver) do
              current <- context
              ty <- typed (K.inferTerm definitions current value)
              N.VConstant family levels arguments <- either (const Nothing) Just (N.forceWith (N.closed definitions) ty)
              accessor <- Map.lookup (family, index) accessors
              arguments' <- traverse (either (const Nothing) Just . N.quoteFoldedWith (N.closed definitions) (K.contextDepth current) . snd) arguments
              pure (Apply Explicit (foldl (Apply Implicit) (Global accessor levels) arguments') receiver)
      term -> runIdentity (mapChildren (\_ -> Identity . walk context) term)
    -- the context is forced only at a projection, so ordinary display doth
    -- not evaluate binder domains or build the accessor index.
    under context domain = do
      current <- context
      K.bind current <$> typed (K.evaluate definitions current domain)

-- a closed term in the program's display names.
renderClosed :: SourceProgram -> Term -> String
renderClosed SourceProgram {..} = renderTermIn (globals programEnvironment) (displayName globalNames) K.emptyContext []

-- a definition's type as source writeth it. hover and `--name` show it. a
-- written level showeth by its name, as `* @u`. an inferred level that may
-- stay free taketh a fresh name in order of first occurrence, as
-- `[@A: * @u; A; A]`, so the signature written back keepeth each level its
-- source `*` left polymorphic. any other inferred level showeth as its least
-- value over the named ones, as `* @(u ⊔ v)`, or as a number when none is
-- named, and a universe with no least level as `*`, which is what source
-- would write.
renderSignature :: SourceProgram -> SymbolId -> Definition -> String
renderSignature SourceProgram {..} symbol Definition {definitionUniverses, definitionConstraints, definitionType} =
  renderTermInWith (renderTermLevelled (displayName globalNames) universe) (globals programEnvironment) K.emptyContext [] definitionType
  where
    written = Map.findWithDefault [] symbol programLevelNames
    inferred = [length written .. definitionUniverses - 1]
    -- an inferred level is free when, held with the written ones and those
    -- freed before it, every other inferred level hath a least value under
    -- which each constraint holdeth for every value of the held ones.
    free = foldl (\chosen index -> if fst (lowered (index : chosen)) then index : chosen else chosen) [] ordered
    ordered = nub [index | level <- termLevels definitionType, LParam index <- Set.toList (levelAtoms level), index >= length written]
    names = Map.fromList (zip [0 ..] written ++ zip (reverse free) (filter available fresh))
    -- up to three levels are `u`, `v`, and `w`; more are numbered from `u₀`.
    fresh = [[letter] | length free <= 3, letter <- "uvw"] ++ ['u' : map subscript (show index) | index <- [0 :: Int ..]]
    subscript digit = "₀₁₂₃₄₅₆₇₈₉" !! (fromEnum digit - fromEnum '0')
    -- a level name is fresh: it nameth no visible value.
    available name = name `notElem` written && isNothing (lookupName name globalNames)
    universe level = maybe "*" (("* @" ++) . levelText names) (least level)
    least level
      | null written && null free = Just (raiseLevel (toInteger (parameterLevel (leastParameters definitionUniverses definitionConstraints) level)) LZero)
      | otherwise =
          let shown = U.normaliseLevel (mapLevelAtoms (snd (lowered free)) level)
           in if any hole (Set.toList (levelAtoms shown)) then Nothing else Just shown
    -- with the given inferred levels held, each other one at its least value,
    -- and whether every constraint without an unlowered level then holdeth.
    lowered held =
      let holes = Set.fromList [index | index <- inferred, index `notElem` held]
          opened = \case
            LParam index | Set.member index holes -> LMeta index
            atom -> atom
          values = U.leastHoles holes (map (mapConstraint (mapLevelAtoms opened)) definitionConstraints)
          substitute = \case
            LParam index | Set.member index holes -> Map.findWithDefault (LMeta index) index values
            atom -> atom
          closed = map (mapConstraint (U.normaliseLevel . mapLevelAtoms substitute)) definitionConstraints
       in (all U.trivial (filter (not . any (any hole . Set.toList . levelAtoms) . constraintLevels) closed), substitute)
    hole = \case
      LMeta _ -> True
      _ -> False

-- a level as `* @` writeth it: a name, a number, `(u + n)`, or `(a ⊔ b)`.
levelText :: Map.Map Int String -> Level -> String
levelText names level = case [term atom offset | (atom, offset) <- Map.toList kept] of
  [] -> "0"
  first : rest -> foldl (\left right -> "(" ++ left ++ " ⊔ " ++ right ++ ")") first rest
  where
    terms = \case
      LSucc inner -> [(atom, offset + 1) | (atom, offset) <- terms inner]
      LMax left right -> terms left ++ terms right
      atom -> [(atom, 0 :: Int)]
    greatest = Map.fromListWith max (terms level)
    -- zero is shown only when no named level reacheth it.
    kept = case Map.lookup LZero greatest of
      Just offset | any (>= offset) (Map.elems (Map.delete LZero greatest)) -> Map.delete LZero greatest
      _ -> greatest
    term atom offset = case (atom, offset) of
      (LZero, _) -> show offset
      (_, 0) -> name atom
      _ -> "(" ++ name atom ++ " + " ++ show offset ++ ")"
    name = \case
      LParam index | Just found <- Map.lookup index names -> found
      _ -> "?"

-- the checked body of a source `let` or `fast` declaration.
sourceBody :: DefinitionBody -> Maybe Term
sourceBody = \case
  Transparent term -> Just term
  Fixpoint _ term -> Just term
  _ -> Nothing

typeOfName :: SourceProgram -> String -> Either String String
typeOfName program@SourceProgram {..} name = do
  symbol <- resolveVisible name globalNames
  maybe (Left ("unknown name '" ++ name ++ "'")) (Right . renderSignature program symbol) (Map.lookup symbol (globals programEnvironment))

sourceDefinitions :: SourceProgram -> [(SymbolId, K.Inferred)]
sourceDefinitions = reverse . checkedDefinitions

-- top-level names resolve after every declaration hath been checked.
sourceGlobal :: SourceProgram -> String -> Maybe SymbolId
sourceGlobal SourceProgram {globalNames} name = lookupName name globalNames >>= bindingSymbol

globals :: K.Environment -> Globals
globals (K.Environment definitions) = definitions
