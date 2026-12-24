-- Positive (Phase 36): at the point of R40 the core of the family 19/20 with the weight G = 2 of the stop tiers
-- m + 1, m + 2 is nonnegative.
import EnzymeLoadingLean.S139DeadAlg
open EL.S139
theorem positive : decide ((0 : ℤ) ≤ coreP 1 48 (49 * 42 - 1 * 7) 42 7 2 (brP 1 48 7 42 7 0 1)) = true := by
  decide +kernel
