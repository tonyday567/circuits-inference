-- | Effectful samplers as @Prob IO@ morphisms.
module Circuit.Inference.Sampler
  ( -- * Primitive weighted morphisms
    bernoulli,
    uniformDiscrete,

    -- * Recursive trace samplers
    geometric,
    geometricBody,
    sample,
  )
where

import Circuit.Prob (Prob, fromWeighted, liftCPS, probCPS, runProb, traceE)
import System.Random (randomRIO)

-- | Bernoulli weighted morphism with success probability @p@.
--
-- This enumerates both continuation branches; it does not itself perform a
-- random draw. Actual sampling is supplied by bodies such as 'geometricBody'.
bernoulli :: Double -> Prob IO Double () Bool
bernoulli p = fromWeighted [(True, p), (False, 1 - p)]

-- | Discrete uniform weighted morphism over a finite list.
uniformDiscrete :: [a] -> Prob IO Double () a
uniformDiscrete xs =
  let n = length xs
      w = 1 / fromIntegral n
   in fromWeighted [(x, w) | x <- xs]

-- | Extract a single sample by using the output itself as the scalar.
sample :: Prob IO b () b -> IO b
sample s = runProb s (\(_, b) -> pure b) ((), ())

-- | Geometric distribution counting failures before the first success.
--
-- Implemented as a terminating 'traceE' over an effectful Bernoulli body.
-- Each recursive iteration performs an 'IO' sample, so the trace is productive
-- and returns a value with probability 1 (for @0 < p <= 1@).
geometric :: Double -> Prob IO Int () Int
geometric p = traceE (geometricBody p)

-- | Body of the geometric sampler.
--
-- Input: @Left ()@ on first call, @Right n@ on recursive calls where @n@ is
-- the current failure count. Output: @Right k@ terminates with final count
-- @k@; @Left k@ continues with count @k@.
geometricBody ::
  Double ->
  Prob IO Int (Either () Int) (Either Int Int)
geometricBody p = probCPS $ \(x, e) -> do
  u <- liftCPS (randomRIO (0, 1) :: IO Double)
  let out = case e of
        -- Left value escapes as the final output; Right value feeds back.
        -- State counts failures so far, so the first failure advances to 1.
        Left () -> if u < p then Left 0 else Right 1
        Right n -> if u < p then Left n else Right (n + 1)
  pure (x, out)
