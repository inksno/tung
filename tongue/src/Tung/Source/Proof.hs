-- | assumption auditing over checked declarations. imports and cached interfaces
-- carry the core graph and resolved checking references, so no source-level
-- name search is needed.
--
-- `Unify` collecteth the references, `Elaborate` returneth them with each
-- checked result, `Declaration` attacheth them to inserted symbols, and
-- `Module` and `Cache` preserve them across imports. `auditProof` traverseth
-- them beside checked types and bodies; `verifyProof` applieth the axiom
-- policy and, when strict, refuseth `sorry`. `Tung.Diagnostic.proofReport`
-- rendereth one report for `--name` and the editor, whose `proof` command is
-- always strict. auditing addeth no kernel typing or conversion rule.
module Tung.Source.Proof
  ( DependencyKind (..),
    ProofDependency (..),
    ProofAudit,
    auditName,
    auditType,
    auditDependencies,
    auditProof,
    verifyProof,
    auditVerified,
  )
where

import Control.Monad (unless)
import Data.List (intercalate, sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (maybeToList)
import Data.Set qualified as Set
import Tung.Core.Syntax
import Tung.Identity (ModuleId (..), SymbolId (..))
import Tung.Source.Environment

data DependencyKind = SorryDependency | AxiomDependency | HostDependency String
  deriving stock (Eq, Ord, Show)

data ProofDependency = ProofDependency
  { dependencySymbol :: SymbolId,
    dependencyName :: String,
    dependencyType :: String,
    dependencyKind :: DependencyKind
  }
  deriving stock (Eq, Show)

-- construction stayeth private, including record labels: callers cannot
-- certify an unfinished declaration by replacing its dependency list.
data ProofAudit = ProofAudit String String [ProofDependency]
  deriving stock (Eq, Show)

auditName :: ProofAudit -> String
auditName (ProofAudit name _ _) = name

auditType :: ProofAudit -> String
auditType (ProofAudit _ ty _) = ty

auditDependencies :: ProofAudit -> [ProofDependency]
auditDependencies (ProofAudit _ _ dependencies) = dependencies

-- the closure is deliberately syntactic: unused imported declarations are
-- excluded, but a referenced dictionary retaineth every field, and an
-- inductive family retaineth its whole checked group and computation rules.
-- checking references retain inputs erased by normalisation. inspecting both
-- types and bodies also findeth holes hidden in annotations.
auditProof :: SourceProgram -> String -> Either String ProofAudit
auditProof program@SourceProgram {globalNames} name = do
  symbol <- resolveVisible name globalNames
  definition <- findDefinition symbol
  reached <- walk Set.empty [symbol]
  let dependencies =
        [ ProofDependency identity (label identity) (render identity entry) kind
        | identity <- Set.toList reached,
          Just entry <- [Map.lookup identity definitions],
          Just kind <- [dependency (definitionBody entry)]
        ]
  pure (ProofAudit name (render symbol definition) (sortOn ordering dependencies))
  where
    definitions = globals (sourceEnvironment program)
    visible = Set.fromList [symbol | binding <- Map.elems (nameTable globalNames), Just symbol <- [bindingSymbol binding]]
    render = renderSignature program
    findDefinition symbol = maybe (Left ("missing checked definition '" ++ label symbol ++ "'")) Right (Map.lookup symbol definitions)
    walk seen [] = Right seen
    walk seen (symbol : rest)
      | Set.member symbol seen = walk seen rest
      | otherwise = do
          definition <- findDefinition symbol
          walk (Set.insert symbol seen) (definitionReferences definition ++ Set.toList (Map.findWithDefault Set.empty symbol (programReferences program)) ++ rest)
    dependency = \case
      Assumption -> Just AxiomDependency
      Host "sorry" _ -> Just SorryDependency
      Host key _ -> Just (HostDependency key)
      _ -> Nothing
    -- private transitive names need provenance even when a visible name in
    -- another module hath the same spelling. aliases resolve by identity.
    label symbol
      | Set.member symbol visible = displayName globalNames symbol
      | otherwise = case symbolModule symbol of
          SourceModule path -> path ++ "::" ++ symbolName symbol
          _ -> symbolName symbol
    ordering ProofDependency {..} = (dependencyKind, dependencyName, symbolModule dependencySymbol, symbolName dependencySymbol)

-- `sorry` is a failure only when `strict`. a missing policy alloweth named
-- axioms. an explicit policy is resolved in the root namespace, then compared
-- by nominal identity, never by basename. host operations are reported trust
-- dependencies, not unfinished proofs.
verifyProof :: SourceProgram -> Bool -> Maybe [String] -> ProofAudit -> Either String ()
verifyProof program strict allowed audited = do
  permitted <- traverse (fmap Set.fromList . traverse allow) allowed
  let problems =
        [ case dependencyKind of
            SorryDependency -> "unfinished proof: " ++ dependencyName
            _ -> "axiom is not allowed: " ++ dependencyName
        | ProofDependency {..} <- auditDependencies audited,
          case dependencyKind of
            SorryDependency -> strict
            AxiomDependency -> maybe False (Set.notMember dependencySymbol) permitted
            HostDependency _ -> False
        ]
  unless (null problems) (Left (intercalate "\n" problems))
  where
    allow name = do
      symbol <- resolveVisible name (globalNames program)
      case Map.lookup symbol (globals (sourceEnvironment program)) of
        Just Definition {definitionBody = Assumption} -> Right symbol
        _ -> Left ("allowed name '" ++ name ++ "' is not an axiom")

-- a name's audit, and whether it verifieth under an axiom policy that may
-- have failed to load. such a failure faileth verification but keepeth the
-- audit, so its dependencies are still reported.
auditVerified :: SourceProgram -> Bool -> Either String (Maybe [String]) -> String -> Either String (ProofAudit, Either String ())
auditVerified program strict policy name = do
  audit <- auditProof program name
  pure (audit, policy >>= \allowed -> verifyProof program strict allowed audit)

definitionReferences :: Definition -> [SymbolId]
definitionReferences Definition {definitionType, definitionBody} = termReferences definitionType ++ body definitionBody
  where
    body = \case
      Transparent term -> termReferences term
      Fixpoint _ term -> termReferences term
      Host _ model -> maybeToList model
      TypeConstructor info -> metadata info
      EliminationTarget info term -> termReferences term ++ metadata info
      DataConstructor family _ -> [family]
      Eliminator family -> [family]
      Assumption -> []
    metadata InductiveInfo {..} =
      inductiveFamilies
        ++ concat [constructor : concat [termReferences ty ++ maybeToList recursive | (_, ty, recursive) <- fields] | (constructor, fields) <- inductiveConstructorInfo]
        ++ concatMap termReferences inductiveRules
