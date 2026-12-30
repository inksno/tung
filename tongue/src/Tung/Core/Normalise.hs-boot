-- what the kan rules use of evaluation, which useth them in turn.
module Tung.Core.Normalise where

import Tung.Core.Interval qualified as I
import Tung.Core.Syntax
import Tung.Core.Value

evaluateAt :: Normaliser -> [Level] -> [Value] -> Term -> Value

evaluateGlued :: Normaliser -> [Value] -> Term -> Value

instantiateWith :: Normaliser -> Closure -> Value -> Value

applyValueWith :: Normaliser -> Plicity -> Value -> Value -> Value

applyGluedSpine :: Normaliser -> Value -> [(Plicity, Value)] -> Value

forceWith :: Normaliser -> Value -> Value

field :: Normaliser -> Int -> Value -> Value

reduceNeutral :: Normaliser -> Neutral -> Value

pathApplyWith :: Normaliser -> Value -> I.Point -> Value -> Value -> Value
