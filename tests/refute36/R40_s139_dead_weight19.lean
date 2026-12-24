-- Refutation (Phase 36): the weight G of the second chain is needed: for the start family 19/20 (lead W - n₀ + 1,
-- second n₀, shifted stop) the core with G = 1 is negative at c = 1, n₀ = 7, W = 48 (the Dom bound).
import EnzymeLoadingLean.S139DeadAlg
open EL.S139
theorem refute : ¬ decide ((0 : ℤ) ≤ coreP 1 48 (49 * 42 - 1 * 7) 42 7 1 (brP 1 48 7 42 7 0 1)) = true := by
  decide +kernel
