-- | Probability operations for inference.
--
-- The quantified-Step/CPS representation and all pure and effectful primitives
-- live in "Circuit.Prob". This module remains as the inference-facing import;
-- there is no separate Kleisli implementation or orphan instance family.
module Circuit.Inference.Prob (module Circuit.Prob) where

import Circuit.Prob
