-- | checked dependent core. source expressions enter through
-- 'Tung.Source'; raw evaluation and scoped checking remain private.
module Tung.Core
  ( Level (..),
    Constraint (..),
    Plicity (..),
    Term (..),
    GlueCase (..),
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
    replay,
    InductiveDeclaration (..),
    defineInductive,
    defineInductives,
    inferInductive,
    inferInductives,
    universeNormalise,
    universeSatisfiable,
    universeSatisfiableInTurn,
    universeEntails,
  )
where

import Tung.Core.Check
import Tung.Core.Inductive
import Tung.Core.Replay (replay)
import Tung.Core.Syntax (GlueCase (..), HostLiteral (..), children, mapChildren, subterms)
import Tung.Identity (inductionSymbol)
