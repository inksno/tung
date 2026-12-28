{-# LANGUAGE ViewPatterns #-}

-- | a finished environment built again through the kernel, trusting nothing
-- but the primitives. elaboration, a cached interface, or lines read by
-- `Tung.Core.Read` may give any definitions at all; each is refused here
-- unless the kernel maketh the very same one from what it claimeth.
--
-- a definition is tried after all that it nameth, in an environment of the
-- accepted ones alone, so one that nameth a refused definition is refused as
-- well. a family is declared again with its group and constructors, and its
-- metadata, computation rules, and recursors must equal those the declaration
-- giveth: no rule is taken on its word.
module Tung.Core.Replay (replay) where

import Control.Monad (unless)
import Control.Monad.Trans.State.Strict (evalStateT)
import Data.Foldable (toList)
import Data.Graph (stronglyConnComp)
import Data.Map.Strict qualified as Map
import Data.Traversable (mapAccumL)
import Tung.Core.Check qualified as K
import Tung.Core.Host qualified as H
import Tung.Core.Inductive qualified as I
import Tung.Core.Syntax
import Tung.Core.Universe qualified as U
import Tung.Identity (SymbolId, inductionSymbol)

-- | each definition with the kernel's verdict, in the order they were tried.
replay :: K.Environment -> [(SymbolId, Either String ())]
replay (K.Environment given) = concat (snd (mapAccumL component H.primitiveDefinitions (stronglyConnComp nodes)))
  where
    nodes = [((name, definition), name, definitionReferences definition) | (name, definition) <- Map.toList given]
    -- the primitives are known already, so each hath only to agree.
    component accepted (toList -> members)
      | all ((`Map.member` accepted) . fst) members = verdicts accepted members (Right accepted)
      | family : _ <- [info | (_, Definition {definitionBody = TypeConstructor info}) <- members] = verdicts accepted members (declareAgain given accepted family)
      | [member@(name, definition)] <- members, isFixpoint definition || name `notElem` definitionReferences definition = verdicts accepted members (rebuild accepted member)
      | otherwise = verdicts accepted members (Left "a definition reacheth itself")
    isFixpoint = \case
      Definition {definitionBody = Fixpoint {}} -> True
      _ -> False
    verdicts accepted members built =
      let outcomes = [(name, built >>= agree name definition) | (name, definition) <- members]
       in (either (const accepted) (const (either (const accepted) id built)) (traverse snd outcomes), outcomes)
    agree name definition globals = case Map.lookup name globals of
      Just made | made == definition -> pure ()
      _ -> Left "a definition is not what its declaration maketh"

rebuild :: Globals -> (SymbolId, Definition) -> Either String Globals
rebuild accepted (name, Definition {..}) =
  opened <$> case definitionBody of
    Transparent term -> K.defineInferred environment name (claim term)
    Fixpoint _ term -> H.defineFixpoint environment name (claim term)
    Host key model -> signature >>= H.defineHost environment name key model
    Assumption -> signature >>= K.assume environment name
    _ -> Left "a constructor, recursor, or nested target cometh only with its family"
  where
    environment = K.Environment accepted
    opened (K.Environment globals) = globals
    claim term = K.Inferred definitionUniverses definitionConstraints term definitionType
    -- a bare type's universe is not recorded, so it is inferred first.
    signature = do
      K.rejectMetas definitionType
      universes <- maybe (Left "inconsistent universe constraints") pure (U.satisfy definitionConstraints)
      level <- evalStateT (K.checkType accepted K.emptyContext definitionType) universes
      pure (K.Inferred definitionUniverses definitionConstraints definitionType (Sort level))

-- a group declared again from its families' types and their constructors'.
declareAgain :: Globals -> Globals -> InductiveInfo -> Either String Globals
declareAgain given accepted InductiveInfo {inductiveFamilies} = do
  declarations <- concat <$> traverse declaration inductiveFamilies
  unless (all ((`Map.notMember` accepted) . I.inductiveName) declarations) (Left "duplicate inductive declaration name")
  K.Environment made <- I.defineInductives (K.Environment accepted) declarations
  pure made
  where
    found name = maybe (Left "unknown definition") pure (Map.lookup name given)
    declaration family =
      found family >>= \case
        Definition {definitionBody = TypeConstructor InductiveInfo {inductiveParameterCount, inductiveConstructorInfo}, ..} -> do
          constructors <- traverse (\(name, _) -> (\Definition {definitionType = annotation} -> (name, annotation)) <$> found name) inductiveConstructorInfo
          pure [I.InductiveDeclaration family (inductionSymbol family) inductiveParameterCount definitionUniverses definitionConstraints definitionType constructors]
        -- a nested target is made again by the families that nest it.
        Definition {definitionBody = EliminationTarget {}} -> pure []
        _ -> Left "an inductive group nameth what is no family"
