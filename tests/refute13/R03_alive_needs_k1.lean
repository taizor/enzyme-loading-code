-- Refutation (Phase 13): the alive bound of the K term needs k₁ ≥ 0 (with k₁ < 0 an entered triple can go below
-- −|s_c| + E): W = 10, M = 0, Λ = 1, κ = 1, π₅ = W = 10, k₁ = −1 gives −10 < −|0| + (−1)(10 − 0 − 1) = −9.
import EnzymeLoadingLean.FFClass
theorem refute : ¬ ∀ (k1 : ℝ), -|(0 : ℝ)| + (k1 * (10 - 0 - 1) - |(0 : ℝ)| * (0 + 1)) ≤ 0 * 1 + k1 * 10 + 0 * 0 := by
  intro h; have := h (-1); norm_num at this
