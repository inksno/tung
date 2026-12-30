-- | the inputs that a module's declarations share. `have R ring` standeth
-- among a module's declarations, and each later one whose header nameth `R`
-- gaineth the slot `@: R ring` before its own; `have @A, @B: *` giveth plain
-- implicit names alike. the pass runneth before declarations are ordered and
-- checked, so no later stage knoweth a `have`: a header that taketh one is the
-- header with the slot written out.
--
-- - only a header counteth, never a body, so what a declaration taketh is seen
--   where its type is read. a bundle's header is its signature, parents, and
--   fields; a constructor's is its own type, less what its family bindeth.
-- - a requirement is taken when the header nameth each of its variables: its
--   bare-name arguments that no visible name is.
-- - a requirement that the header writeth itself, or giveth by a class that
--   inheriteth it, is not taken, nor is one that a later `have` giveth so.
-- - a class taketh none, as its header bindeth no input that is not written.
module Tung.Source.Have (shareInputs) where

import Data.Bifunctor (first)
import Data.List (nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing, mapMaybe, maybeToList)
import Data.Set qualified as Set
import Tung.Core.Syntax (Plicity (..))
import Tung.Identity (SymbolId (..), lastQualifiedSegment)
import Tung.Source.Environment
import Tung.Source.Syntax
import Tung.Token (SourceSpan)

-- the declarations without their `have`s, each header with the slots it
-- taketh; or the first wrong `have`, at its place.
shareInputs :: Names -> [(Maybe SourceSpan, Declaration)] -> Either (Maybe SourceSpan, String) [(Maybe SourceSpan, Declaration)]
shareInputs names located = go [] located
  where
    declarations = map (unshown . snd) located
    declared = Set.fromList (map fst (concatMap declaredNames declarations))
    known name = Set.member name declared || isJust (lookupName name names)

    -- the shared slots so far, the first first.
    go _ [] = Right []
    go slots ((span, declaration) : rest) = case declaration of
      HaveDeclaration parameters -> do
        mapM_ (first (span,) . sound) parameters
        go (slots ++ parameters) rest
      _ -> ((span, share slots declaration) :) <$> go slots rest

    sound parameter@Parameter {parameterName, parameterType}
      | isJust parameterName = Right ()
      | not (maybe False (`Map.member` parents) (appliedName parameterType)) = Left "have requireth a class applied to names, as in 'have R ring', or implicit names, as in 'have @A: *'"
      | null (variables parameter) = Left "a requirement shared by have nameth no input: each of its names is already visible"
      | otherwise = Right ()

    -- the names that a slot leaveth its header to bind, or bindeth itself.
    variables Parameter {parameterName, parameterType} = case parameterName of
      Just name -> [name]
      Nothing -> filter (not . known) (bareArguments parameterType)

    share slots = \case
      ShownDeclaration declaration -> ShownDeclaration (share slots declaration)
      Declaration {declarationAnnotation = Just annotation, ..} ->
        let taken = takenBy slots annotation
         in Declaration {declarationAnnotation = Just (prepend taken annotation), declarationBody = prependBinders taken annotation declarationBody, ..}
      HostDeclaration {..} ->
        let taken = takenBy slots hostAnnotation
         in HostDeclaration {hostAnnotation = prepend taken hostAnnotation, hostModel = prependBinders taken hostAnnotation <$> hostModel, ..}
      AssumptionDeclaration name annotation -> AssumptionDeclaration name (prepend (takenBy slots annotation) annotation)
      InstanceDeclaration {..} -> InstanceDeclaration {instanceType = prepend (takenBy slots instanceType) instanceType, ..}
      InductiveDeclaration {..}
        | [constructor] <- inductiveConstructors,
          Just fields <- constructorRecord constructor ->
            let signature = prepend (takenBy slots (prepend (parametersOf inductiveSignature ++ fields) Universe)) inductiveSignature
             in InductiveDeclaration {inductiveSignature = signature, inductiveConstructors = [rebuiltRecord inductiveName signature constructor], ..}
        | otherwise ->
            let signature = prepend (takenBy slots inductiveSignature) inductiveSignature
                bound = Set.fromList (concatMap (\parameter -> maybeToList (parameterName parameter) ++ requirementVariables parameter) (parametersOf signature))
                constructor given@ConstructorDeclaration {constructorAnnotation} =
                  given {constructorAnnotation = prepend (takenBy [slot | slot <- slots, Set.disjoint bound (Set.fromList (variables slot))] constructorAnnotation) constructorAnnotation}
             in InductiveDeclaration {inductiveSignature = signature, inductiveConstructors = map constructor inductiveConstructors, ..}
      declaration -> declaration

    requirementVariables parameter
      | isNothing (parameterName parameter) && parameterPlicity parameter /= Explicit = variables parameter
      | otherwise = []

    takenBy slots header = later (filter wantedSlot slots)
      where
        wanted = close (freeNames (const False) Set.empty header)
        -- a name's own type may name others.
        close found =
          let next = Set.unions (found : [freeNames (const False) Set.empty parameterType | Parameter {parameterName = Just name, parameterType} <- slots, Set.member name found])
           in if next == found then found else close next
        wantedSlot = all (`Set.member` wanted) . variables
        written = [parameterType | Parameter {parameterPlicity, parameterType} <- parametersOf header, parameterPlicity /= Explicit]
        later = \case
          [] -> []
          slot : rest
            | any (`gives` slot) (written ++ map parameterType rest) -> later rest
            | Just name <- parameterName slot, name `elem` mapMaybe parameterName rest -> later rest
            | otherwise -> slot : later rest

    -- whether a requirement giveth a slot's: its class, or one that inheriteth
    -- it, applied to the same names.
    gives ty slot@Parameter {parameterName = Nothing, parameterType}
      | Just giver <- appliedName ty,
        Just wantedClass <- appliedName parameterType =
          Set.member wantedClass (ancestors giver) && all (`elem` bareArguments ty) (variables slot)
    gives _ _ = False

    parents =
      Map.union
        (Map.fromList [(classDeclarationName, mapMaybe appliedName classDeclarationParents) | ClassDeclaration {..} <- declarations])
        (Map.fromList [(symbolName family, map symbolName classParents) | (family, ClassInfo {classParents}) <- Map.toList (nameClasses names)])
    ancestors name = reach Set.empty [name]
    reach seen = \case
      [] -> seen
      name : rest
        | Set.member name seen -> reach seen rest
        | otherwise -> reach (Set.insert name seen) (Map.findWithDefault [] name parents ++ rest)

bareArguments :: Expression -> [String]
bareArguments = \case
  Application _ arguments -> nub [name | Argument _ (Name name) <- arguments, name /= "_"]
  _ -> []

parametersOf :: Expression -> [Parameter]
parametersOf = \case
  Product parameters _ -> parameters
  _ -> []

prepend :: [Parameter] -> Expression -> Expression
prepend [] annotation = annotation
prepend slots annotation = case annotation of
  Located span inner -> Located span (prepend slots inner)
  Product parameters result -> Product (slots ++ parameters) result
  _ -> Product slots annotation

-- the body's binders for the slots its header gained. they join the lambda
-- that the parser lowered the header's own slots to, whose first binder is
-- implicit, named, or a pattern's hidden name.
prependBinders :: [Parameter] -> Expression -> Expression -> Expression
prependBinders [] _ body = body
prependBinders slots annotation body = case body of
  Lambda binders inner | lowered binders -> Lambda (gained ++ binders) inner
  _ -> Lambda gained body
  where
    gained = [Binder parameterPlicity parameterName Nothing | Parameter {parameterPlicity, parameterName} <- slots]
    lowered binders = case parametersOf annotation of
      Parameter {parameterPlicity = Explicit, parameterName = Nothing} : _ | Binder {binderName = Just ('#' : _)} : _ <- binders -> True
      Parameter {parameterPlicity = Explicit, parameterName = Nothing} : _ -> False
      _ : _ -> True
      [] -> False
