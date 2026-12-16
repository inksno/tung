-- | checked dependent core. source expressions enter through
-- 'Tung.Source'; raw evaluation and scoped checking remain private.
module Tung.Core
  ( Level (..),
    Constraint (..),
    Plicity (..),
    Term (..),
    HostLiteral (..),
    children,
    subterms,
    mapChildren,
    SymbolId (..),
    ModuleId (..),
    inductionSymbol,
    Environment,
    emptyEnvironment,
    Inferred (..),
    infer,
    check,
    define,
    validate,
    normalise,
    InductiveDeclaration (..),
    defineInductive,
    defineInductives,
    inferInductive,
    inferInductives,
    universeNormalise,
    universeSatisfiable,
    universeEntails,
    universeConflict,
    universeLeast,
  )
where

import Tung.Core.Check
import Tung.Core.Inductive
import Tung.Core.Syntax (HostLiteral (..), children, mapChildren, subterms)
import Tung.Identity (inductionSymbol)
