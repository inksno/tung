-- what the kan rules use of evaluation, which useth them in turn.
module Tung.Core.Normalise where

import Tung.Core.Interval qualified as I
import Tung.Core.Syntax
import Tung.Core.Value

evaluateWith :: Normaliser -> [Value] -> Term -> Either String Value

evaluateGlued :: Normaliser -> [Value] -> Term -> Either String Value

instantiateWith :: Normaliser -> Closure -> Value -> Either String Value

applyValueWith :: Normaliser -> Plicity -> Value -> Value -> Either String Value

applyGluedSpine :: Normaliser -> Value -> [(Plicity, Value)] -> Either String Value

forceWith :: Normaliser -> Value -> Either String Value

field :: Normaliser -> Int -> Value -> Either String Value

reduceNeutral :: Normaliser -> Neutral -> Either String Value

pathApplyWith :: Normaliser -> Value -> I.Point -> Value -> Value -> Either String Value
