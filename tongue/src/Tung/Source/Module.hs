-- | import graphs, namespace assembly, and declaration scheduling. declaration
-- checking is supplied by elaboration; this module doth not inspect
-- metavariables, normalise terms, or select instances.
--
-- dependencies are computed once per declaration, source spans travel with
-- declarations, and cached environments merge only after shared definitions
-- agree. a definition that reached both sides through one import is one object
-- and is not walked. imported modules are checked side by side, each beginning
-- when those it bringeth are done, and are taken in the order of the brings,
-- so the outcome and the first failure are the same on any number of cores.
-- strongly connected declarations are grouped: all-type
-- components are checked atomically, other cycles rejected, and
-- `Tung.Core.Inductive` owneth the joint and nested certificates.
module Tung.Source.Module
  ( compileProject,
    compileImports,
    recoverModule,
    moduleEnvironment,
  )
where

import Control.Applicative ((<|>))
import Control.Monad (foldM, foldM_, forM, forM_)
import Data.Bifunctor (first)
import Data.Foldable (fold)
import Data.Graph (SCC (..), flattenSCC, stronglyConnComp)
import Data.List (intercalate, nub, sortOn)
import Data.Map.Lazy qualified as Lazy
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import GHC.Conc (par)
import Tung.Core.Check qualified as K
import Tung.Core.Host qualified as H
import Tung.Core.Syntax (Definition (..), Plicity (..), Term (..))
import Tung.Identity (ModuleId (..), SymbolId (..), inducedFamily, lastQualifiedSegment, parentMark, shared)
import Tung.Identity qualified as Identity
import Tung.Source.Dictionary (Member (..), membersOf)
import Tung.Source.Environment
import Tung.Source.Error (CompileFailure (..), FailureKind (..))
import Tung.Source.Error qualified as Error
import Tung.Source.Have (shareInputs)
import Tung.Source.Instance (sameInstance)
import Tung.Source.Parse (SourceSnapshot (..))
import Tung.Source.Syntax
import Tung.Token (SourceFailure, SourceSpan)

-- the only connection to elaboration. a successful declaration group returneth
-- an updated module, and beside it the kernel's verdict on each definition;
-- `compileModule` requireth every one, and import loading cannot bypass it.
type CheckDeclarations = ModuleId -> SourceProgram -> [(Maybe SourceSpan, Declaration)] -> (Either SourceFailure SourceProgram, [Error.Verdict])

parsed :: SourceSnapshot -> Either CompileFailure ([(Maybe SourceSpan, Declaration)], Maybe Expression)
parsed = Error.compilationFailure ParseFailure . snapshotProgram

-- a root may yield an expression. its checking and execution belong to the
-- source facade, after every reachable declaration hath been checked.
compileProject :: CheckDeclarations -> Map.Map String SourceProgram -> ModuleId -> SourceSnapshot -> Map.Map String SourceSnapshot -> Either CompileFailure (SourceProgram, Maybe Expression)
compileProject check compiled owner source modules = do
  (declarations, yielded) <- parsed source
  done <- compileImportsAt check compiled modules (importEdges declarations)
  program <- compileModule check owner declarations done >>= good
  pure (program, yielded)

-- precompiled modules are authoritative and are never reloaded. every other
-- reached module is compiled once, with its dependencies available first.
compileImports :: CheckDeclarations -> Map.Map String SourceProgram -> Map.Map String SourceSnapshot -> [String] -> Either CompileFailure (Map.Map String SourceProgram)
compileImports check compiled modules = compileImportsAt check compiled modules . map (Nothing,)

compileImportsAt :: CheckDeclarations -> Map.Map String SourceProgram -> Map.Map String SourceSnapshot -> [(Maybe SourceSpan, String)] -> Either CompileFailure (Map.Map String SourceProgram)
compileImportsAt check compiled modules edges = foldM (compileImport []) compiled edges
  where
    -- the results are taken in the order of the brings, so the first failure
    -- is the same however many modules are checked at once.
    compileImport stack done (span, path)
      | Map.member path done = pure done
      | path `elem` stack = refuse span ("bring cycle: " ++ intercalate " -> " (reverse (path : stack)))
      | otherwise = do
          -- an absent source and a cycle are faults in the importing module,
          -- so neither may acquire the missing or repeated module's path.
          imported <- bring span path modules
          inModule path do
            (declarations, _) <- parsed imported
            done' <- foldM (compileImport (path : stack)) done (importEdges declarations)
            program <- fromMaybe (refuse span "a bring was not scheduled") (Map.lookup path scheduled) >>= good
            pure (Map.insert path program done')
    -- the innermost existing module keepeth its path; outer modules extend the
    -- message without changing the owner or source span.
    inModule path = first (\failure -> failure {failurePath = failurePath failure <|> Just path, failureText = "in bring '" ++ path ++ "': " ++ failureText failure})
    -- each reached module's check, begun beside the others as soon as a core
    -- is free: one that needeth another's result waiteth for it alone, and not
    -- for the kernel's verdict on it, which `compileImport` requireth. a
    -- module that a cycle or an absent source hindereth is left out.
    scheduled = foldl' schedule (Map.map (pure . (,pure ())) compiled) (stronglyConnComp [((path, declarations), path, map snd (importEdges declarations)) | (path, declarations) <- Map.toList (foldl' reach Map.empty (map snd edges))])
    schedule known = \case
      AcyclicSCC (path, declarations)
        | Just imports <- traverse (\(_, imported) -> (imported,) <$> Map.lookup imported known) (importEdges declarations) ->
            let program = traverse (\(imported, result) -> (imported,) . fst <$> result) imports >>= fmap (first (settled (SourceModule path))) . compileModule check (SourceModule path) declarations . Map.fromList
             in program `par` Lazy.insert path program known
      _ -> known
    reach seen path
      | Map.member path compiled || Map.member path seen = seen
      | Just (Right (declarations, _)) <- parsed <$> Map.lookup path modules = foldl' reach (Map.insert path declarations seen) (map snd (importEdges declarations))
      | otherwise = seen

-- a check failure at an import or declaration of the module being compiled.
refuse :: Maybe SourceSpan -> String -> Either CompileFailure a
refuse span message = Left (CompileFailure CheckFailure Nothing span message [])

-- an absent source is a fault in the importing module.
bring :: Maybe SourceSpan -> String -> Map.Map String a -> Either CompileFailure a
bring span path = maybe (refuse span ("missing bring '" ++ path ++ "'")) Right . Map.lookup path

importEdges :: [(Maybe SourceSpan, Declaration)] -> [(Maybe SourceSpan, String)]
importEdges declarations = [(span, importPath) | (span, ImportDeclaration {importPath}) <- declarations]

-- a module and apart from it the kernel's verdict on its definitions, which
-- `good` requireth. a declaration is elaborated without waiting for the
-- verdict on those before it, and the first failure in order is told.
compileModule :: CheckDeclarations -> ModuleId -> [(Maybe SourceSpan, Declaration)] -> Map.Map String SourceProgram -> Either CompileFailure (SourceProgram, Either CompileFailure ())
compileModule check owner declarations compiled = do
  initial <- moduleEnvironment declarations compiled
  sharing <- first (\(span, message) -> CompileFailure CheckFailure Nothing span message []) (shareInputs (globalNames initial) declarations)
  batches <- orderDeclarations initial sharing
  let insert (program, verdict) batch =
        let (result, verdicts) = check owner program batch
            verdict' = verdict *> Error.compilationFailure CheckFailure (sequence_ verdicts)
         in case Error.compilationFailure CheckFailure result of
              Left failure -> verdict' *> Left failure
              Right next -> Right (next, verdict')
  first (internProgram (globals (sourceEnvironment initial))) <$> foldM insert (initial, pure ()) batches

good :: (a, Either e ()) -> Either e a
good (result, verdict) = result <$ verdict

-- a diagnostic pass useth only fully checked imports and declaration groups.
-- rejected groups and every group depending on them are skipped atomically.
-- this partial environment is private to recovery and cannot be audited or run.
recoverModule :: (ModuleId -> SourceProgram -> [(Maybe SourceSpan, Declaration)] -> (Either SourceFailure SourceProgram, Report)) -> ModuleId -> [(Maybe SourceSpan, Declaration)] -> Map.Map String SourceProgram -> Maybe (SourceProgram, Report)
recoverModule check owner declarations compiled = do
  let available = [entry | entry@(_, declaration) <- declarations, case declaration of ImportDeclaration {importPath} -> Map.member importPath compiled; _ -> True]
  initial <- either (const Nothing) Just (moduleEnvironment available compiled)
  sharing <- either (const Nothing) Just (shareInputs (globalNames initial) available)
  groups <- either (const Nothing) Just (declarationGroups initial sharing)
  let step (program, chunks, rejected) DeclarationGroup {..} =
        case groupFailure of
          Nothing
            | Set.disjoint groupRequired rejected ->
                let (result, found) = check owner program groupEntries
                 in case result of
                      Right next -> (next, found : chunks, rejected)
                      Left _ -> (hide groupEntries program, found : chunks, Set.union rejected groupIndices)
          _ -> (hide groupEntries program, chunks, Set.union rejected groupIndices)
      hide entries program = program {globalNames = (globalNames program) {nameTable = foldr Map.delete (nameTable (globalNames program)) (concatMap (defines . snd) entries)}}
      (program, chunks, _) = foldl step (initial, [], Set.empty) groups
  pure (program, mconcat (reverse chunks))

moduleEnvironment :: [(Maybe SourceSpan, Declaration)] -> Map.Map String SourceProgram -> Either CompileFailure SourceProgram
moduleEnvironment declarations compiled = do
  imports <- forM [(span, path, alias) | (span, ImportDeclaration path alias) <- declarations] \(span, path, alias) ->
    (span,Identity.importAlias path alias,path,) <$> bring span path compiled
  -- every namespace nameth one module, including when an import is repeated.
  foldM_ claimNamespace Map.empty imports
  definitions <- foldM mergeGlobals H.primitiveDefinitions imports
  let qualified = Map.fromList [(space ++ "~" ++ name, binding) | (_, space, _, program) <- imports, (name, binding) <- Map.toList (nameTable (sourceExports program))]
      -- provenance is the visible import namespace, not the defining module.
      -- re-exports preserve identities but may arrive under different aliases.
      alternatives = Map.fromListWith (++) [(name, [(binding, space)]) | (_, space, _, program) <- imports, (name, binding) <- Map.toList (nameTable (sourceExports program))]
      resolve bindings = case nub (map fst bindings) of
        [binding] -> binding
        _ -> AmbiguousName (nub (map snd bindings))
      -- instances are global: every imported registry is merged.
      instances = Map.unionsWith mergeClass [nameClasses (sourceExports program) | (_, _, _, program) <- imports]
      -- imported and local names shadow primitive types; `#` primitives stay internal.
      primitives = Map.fromList [(symbolName symbol, FreshName symbol (definitionUniverses definition)) | (symbol, definition) <- Map.toList H.primitiveDefinitions, symbolModule symbol == PrimitiveModule, symbol /= H.sorrySymbol, isNothing (inducedFamily symbol), take 1 (symbolName symbol) /= "#"]
      references = Map.unionsWith Set.union [programReferences program | (_, _, _, program) <- imports]
      levelNames = Map.unions [programLevelNames program | (_, _, _, program) <- imports]
  -- bizens of one pattern from two imports would make selection depend on
  -- bring order. registration compareth only the bizens a module seeth, so
  -- those from different modules are compared again here.
  forM_ (Map.toList instances) \(family, ClassInfo {classInstances}) ->
    forM_ (take 1 [(left, right) | (index, left) <- zip [0 :: Int ..] classInstances, right <- drop (index + 1) classInstances, symbolModule left /= symbolModule right, sameInstance (K.Environment definitions) left right]) \(left, right) ->
      refuse Nothing ("bizens of class '" ++ symbolName family ++ "' from " ++ owner left ++ " and " ++ owner right ++ " have the same type")
  pure (SourceProgram (K.Environment definitions) [] (Names (Map.unions [qualified, Map.map resolve alternatives, primitives]) instances) Set.empty (Names Map.empty instances) [] references [] Map.empty levelNames)
  where
    owner symbol = case symbolModule symbol of
      SourceModule path -> "'" ++ path ++ "'"
      _ -> "this module"
    -- cached modules may have been checked independently. shared identities
    -- must retain the same definitions, including transitive dependencies.
    mergeGlobals definitions (span, _, path, program) =
      let imported = globals (sourceEnvironment program)
          -- a definition that reached both maps through one import is one
          -- object, so only independently loaded copies are walked.
          conflicts = Map.keys (Map.filter id (Map.intersectionWith (\left right -> not (shared left right) && left /= right) definitions imported))
       in -- a family conflicteth with its eliminator; the family is named.
          case filter (isNothing . inducedFamily) conflicts ++ conflicts of
            symbol : _ -> refuse span ("conflicting definition of '" ++ symbolName symbol ++ "' in bring '" ++ path ++ "'")
            [] -> pure (Map.union definitions imported)
    claimNamespace claimed (span, space, path, _) = case Map.lookup space claimed of
      Just other | path /= other -> refuse span ("bring namespace '" ++ space ++ "' nameth both '" ++ other ++ "' and '" ++ path ++ "'")
      _ -> pure (Map.insert space path claimed)

-- declarations are checked in dependency order, so source order doth not
-- matter. a declaration followeth the declarations whose names it useth, and a
-- let or bizen that useth a class member, or an imported name whose type
-- requireth the class, followeth the module's bizens of that class. a cycle of types is
-- checked together, as is a cycle of lets whose types name none of them;
-- every other cycle is rejected.
-- among ready groups, source order winneth, as it doth within each group.
data DeclarationGroup = DeclarationGroup
  { groupIndices :: Set.Set Int,
    groupEntries :: [(Maybe SourceSpan, Declaration)],
    groupRequired :: Set.Set Int,
    groupFailure :: Maybe CompileFailure
  }

orderDeclarations :: SourceProgram -> [(Maybe SourceSpan, Declaration)] -> Either CompileFailure [[(Maybe SourceSpan, Declaration)]]
orderDeclarations program declarations = declarationGroups program declarations >>= traverse (\DeclarationGroup {..} -> maybe (Right groupEntries) Left groupFailure)

declarationGroups :: SourceProgram -> [(Maybe SourceSpan, Declaration)] -> Either CompileFailure [DeclarationGroup]
declarationGroups program located = go (sortOn (Set.findMin . groupIndices) (map group components))
  where
    instances = nameClasses (globalNames program)
    importedMembers = Map.fromList [(member, symbolName family) | (family, ClassInfo {classMembers}) <- Map.toList instances, member <- classMembers]
    importedParents = Map.fromList [(symbolName family, map symbolName classParents) | (family, ClassInfo {classParents}) <- Map.toList instances]
    declarations = map snd located
    -- each declaration's hard and soft dependencies are computed once and
    -- carried with it.
    scheduled = [(index, entry, without index hard, without index soft) | (index, entry@(_, declaration)) <- zip [0 :: Int ..] located, let (hard, soft) = dependencies index declaration]
    without index = Set.delete index . Set.fromList
    components = concatMap relax (strongly scheduled)
    strongly nodes = stronglyConnComp [(node, index, Set.toList (hard <> soft)) | node@(index, _, hard, soft) <- nodes]
    -- a cycle that a soft wait closeth is ordered again by its hard edges and
    -- the soft edges that leave it: its members meet each such use with their
    -- own requirements, so they need not wait for the module's bizens.
    relax component = case component of
      CyclicSCC nodes
        | not (all (inductive . entryOf) nodes),
          let inside = Set.fromList [index | (index, _, _, _) <- nodes],
          relaxed <- strongly [(index, entry, hard, soft `Set.difference` inside) | (index, entry, hard, soft) <- nodes],
          length relaxed > 1 ->
            relaxed
      _ -> [component]
    entryOf (_, entry, _, _) = entry
    inductive (_, declaration) = case unshown declaration of InductiveDeclaration {} -> True; _ -> False
    -- a let that calleth itself alone is an ordinary recursive let.
    mutualLets entries =
      let names = Set.fromList [declarationName | Declaration {declarationName} <- map (unshown . snd) entries]
          plain = \case
            Declaration {declarationFixpoint = False, declarationAnnotation} -> all (Set.disjoint names . freeNames (`Set.member` constructors) Set.empty) declarationAnnotation
            _ -> False
       in all (plain . unshown . snd) entries
    group component =
      let nodes = sortOn (\(index, _, _, _) -> index) (flattenSCC component)
          indices = Set.fromList [index | (index, _, _, _) <- nodes]
          entries = map entryOf nodes
          required = Set.unions [hard <> soft | (_, _, hard, soft) <- nodes] `Set.difference` indices
          failure = case component of
            CyclicSCC _ | not (all inductive entries || mutualLets entries) -> Just (cycleError entries)
            _ -> Nothing
       in DeclarationGroup indices entries required failure
    go [] = pure []
    go remaining =
      let pending = Set.unions (map groupIndices remaining)
          ready = Set.disjoint pending . groupRequired
       in case break ready remaining of
            (before, found : after) -> (found :) <$> go (before ++ after)
            (_, []) -> Left (cycleError (concatMap groupEntries remaining))
    cycleError entries =
      CompileFailure CheckFailure Nothing (fst =<< listToMaybe entries) ("declaration cycle: " ++ intercalate " -> " (map (label . snd) entries)) []
    label declaration = case defines declaration of
      name : _ -> name
      [] -> maybe "declaration" ("bizen " ++) (instanceClass declaration)
    indexed = zip [0 ..] declarations
    -- a module's own let of a member's name shadoweth the member.
    shadowed = Set.fromList [declarationName | Declaration {declarationName} <- map unshown declarations]
    definers = Map.fromList [(name, index) | (index, declaration) <- indexed, name <- defines declaration]
    members = Map.union (Map.fromList [(member, classDeclarationName) | ClassDeclaration {classDeclarationName, classDeclarationMembers} <- map unshown declarations, ClassMember member _ <- classDeclarationMembers]) importedMembers
    instancesOf = Map.fromListWith (++) [(className, [index]) | (index, declaration@InstanceDeclaration {}) <- indexed, Just className <- [instanceClass declaration]]
    -- class laws and member types use the class's own dictionary, and data
    -- declarations use no dictionary, so only lets and bizens wait for bizens.
    -- a member's use, or a use of an imported name that requireth a class, waiteth for
    -- the module's bizens of that class, except a bizen that itself needeth
    -- this declaration by name, as a helper proof used by its own class's
    -- bizen; that bizen cannot be the one it useth.
    -- waiting for bizens is soft: it giveth way inside a cycle it closeth.
    dependencies index declaration =
      let usesInstances = case unshown declaration of
            Declaration {} -> True
            InstanceDeclaration {} -> True
            _ -> False
       in ( nameDependencies Map.! index
              ++ [instanceIndex | Just className <- [instanceClass declaration], ancestor <- ancestors className, instanceIndex <- Map.findWithDefault [] ancestor instancesOf],
            [instanceIndex | usesInstances, name <- mentioned declaration, className <- classesUsedBy name, instanceIndex <- Map.findWithDefault [] className instancesOf, not (reaches instanceIndex index)]
          )
    classesUsedBy name =
      [className | Set.notMember name shadowed, Just className <- [Map.lookup name members]] ++ requiredClasses name
    -- the classes of an imported global's anonymous implicit slots, from its
    -- checked type. a local name is already ordered by each use, and its
    -- requirements are often met by the caller's own requirements.
    requiredClasses name
      | Map.member name definers = []
      | otherwise = case bindingSymbol =<< lookupName name (globalNames program) of
          Just symbol | Just Definition {definitionType} <- Map.lookup symbol (globals (programEnvironment program)) -> checkedRequirements definitionType
          _ -> []
    checkedRequirements = \case
      Pi Implicit domain codomain -> [symbolName family | Just family <- [checkedHead domain], Map.member family instances] ++ checkedRequirements codomain
      Pi _ _ codomain -> checkedRequirements codomain
      _ -> []
    checkedHead = \case
      Apply _ function _ -> checkedHead function
      Global symbol _ -> Just symbol
      _ -> Nothing
    nameDependencies = Map.fromList [(index, [definer | name <- mentioned declaration, Just definer <- [Map.lookup name definers]]) | (index, declaration) <- indexed]
    -- whether one declaration needeth another through names alone.
    reaches from target = go' Set.empty [from]
      where
        go' _ [] = False
        go' seen (current : rest)
          | current == target = True
          | current `Set.member` seen = go' seen rest
          | otherwise = go' (Set.insert current seen) (Map.findWithDefault [] current nameDependencies ++ rest)
    -- a bizen's dictionary needeth bizens of every ancestor class.
    parentsOf = Map.union (Map.fromList [(classDeclarationName, [name | needed <- classDeclarationParents ++ [parameterType | Parameter {parameterName = Nothing, parameterType} <- classDeclarationParameters], Just name <- [lastQualifiedSegment <$> headName needed]]) | ClassDeclaration {..} <- map unshown declarations]) importedParents
    ancestors className = go' Set.empty (Map.findWithDefault [] className parentsOf)
      where
        go' _ [] = []
        go' seen (parent : rest)
          | parent `Set.member` seen = go' seen rest
          | otherwise = parent : go' (Set.insert parent seen) (Map.findWithDefault [] parent parentsOf ++ rest)
    constructors = Set.fromList [constructorName constructor | InductiveDeclaration {inductiveConstructors} <- map unshown declarations, constructor <- inductiveConstructors]
    mentioned declaration = Set.toList . Set.unions . map (freeNames (`Set.member` constructors) Set.empty) $ case unshown declaration of
      Declaration {..} -> maybe [] pure declarationAnnotation ++ [declarationBody]
      HostDeclaration {hostAnnotation, hostModel} -> hostAnnotation : maybe [] pure hostModel
      AssumptionDeclaration {assumptionAnnotation} -> [assumptionAnnotation]
      InductiveDeclaration {..} -> inductiveSignature : map (constructorType inductiveSignature) inductiveConstructors
      ClassDeclaration {..} -> map parameterType classDeclarationParameters ++ classDeclarationParents ++ [ty | ClassMember _ ty <- classDeclarationMembers]
      InstanceDeclaration {..} -> [instanceType, Comatch Nothing instanceMembers]
      _ -> []
    -- a bundle's fields see its parameters and, after its parents, the
    -- fields of those, so none of these nameth another declaration.
    constructorType signature constructor@ConstructorDeclaration {constructorAnnotation} = case (constructorRecord constructor, constructorAnnotation) of
      (Just fields, Product _ result) ->
        let (parents, own) = span (isJust . parentOf) fields
            inputs = case signature of
              Product parameters _ -> parameters
              _ -> []
            inherited = [Parameter Explicit (Just field) Inferred | parent <- mapMaybe parentOf parents, field <- fieldsOf Set.empty parent]
         in Product (inputs ++ parents ++ inherited ++ own) result
      _ -> constructorAnnotation
    parentOf = \case
      Parameter {parameterName = Just (mark : _), parameterType} | mark == parentMark -> headName parameterType
      _ -> Nothing
    fieldsOf seen name
      | Set.member name seen = []
      | Just fields <- Map.lookup name records =
          concat [maybe (maybe [] pure (parameterName field)) (fieldsOf (Set.insert name seen)) (parentOf field) | field <- fields]
      | otherwise = [memberName | Just symbol <- [bindingSymbol =<< lookupName name (globalNames program)], Member {memberName, memberHoldsParent = False} <- fold (membersOf (globals (programEnvironment program)) (globalNames program) symbol)]
    records = Map.fromList [(inductiveName, fields) | InductiveDeclaration {inductiveName, inductiveConstructors = [constructor]} <- map unshown declarations, Just fields <- [constructorRecord constructor]]
    instanceClass InstanceDeclaration {instanceType} = lastQualifiedSegment <$> written instanceType
      where
        written = \case
          Product _ result -> written result
          other -> headName other
    instanceClass _ = Nothing

defines :: Declaration -> [String]
defines declaration =
  map fst (declaredNames declaration)
