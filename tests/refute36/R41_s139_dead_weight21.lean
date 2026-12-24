-- Refutation (Phase 36): the weight G of the second chain is needed for the opposite sign too: for the start family
-- 21/22 (lead W + n₀ + 1, second -(n₀ + 1)) the core with G = 1 is negative at c = 1, n₀ = 1, W = 12.
import EnzymeLoadingLean.S139DeadAlg
open EL.S139
theorem refute : ¬ decide ((0 : ℤ) ≤ coreP 1 12 (13 * 14 + 1 * 2) 14 2 1 (brP 1 12 1 14 2 0 0)) = true := by
  decide +kernel
