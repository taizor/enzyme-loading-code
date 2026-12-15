-- Refutation (Phase 09, B2): the invariant needs Λ ≥ 1: with Λ = 0 the triple (1, 0, 0) has K term s_c < 0 although
-- k₁ = 1 ≥ 0 and E - |s_c| = 8 ≥ 0 (W = 10, m = 0, s_c = -1).
import EnzymeLoadingLean.KPStep
theorem refute : ¬ ∀ (W m Λ y1 y2 sc k1 k2 : ℝ), 0 ≤ Λ → |y1| ≤ m → |y2| ≤ m → 0 ≤ k1 →
    |sc| + |k2| * (m + 1) ≤ k1 * (W - m - 1) → 0 ≤ sc * 1 + k1 * (Λ * (W + y1)) + k2 * (Λ * y2) := by
  intro h
  have := h 10 0 0 0 0 (-1) 1 0 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this
