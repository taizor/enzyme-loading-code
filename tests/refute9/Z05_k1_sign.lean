-- Refutation (Phase 09, B3): without k₁ ≥ 0, E - |s_c| ≥ 0 does not give a nonnegative K term (dormant triple
-- (0, 1, 0) of a u_K start, k₁ = -1, W = m = 0).
import EnzymeLoadingLean.KPStep
open EL.KPStep
theorem refute : ¬ ∀ (W m c σ : ℝ) (v : Tri), Good W m c σ v → ∀ sc k1 k2 : ℝ,
    |sc| + |k2| * (m + 1) ≤ k1 * (W - m - 1) → 0 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  intro h
  have := h 0 0 1 0 (0, 1, 0) (Or.inl ⟨rfl, rfl, by norm_num⟩) 0 (-1) 0 (by norm_num)
  norm_num at this
