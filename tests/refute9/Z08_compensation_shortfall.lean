-- Refutation (Phase 09, E): a nonnegative K/P term is not a compensation: the dormant (dead) triple gives K term 0,
-- so a negative U term is not covered by "K/P ≥ 0" alone.
import EnzymeLoadingLean.KPStep
open EL.KPStep
theorem refute : ¬ ∀ (W m c σ : ℝ) (v : Tri), Good W m c σ v → ∀ sc k1 k2 : ℝ, 0 ≤ k1 →
    |sc| + |k2| * (m + 1) ≤ k1 * (W - m - 1) → 1 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  intro h
  have := h 10 0 1 0 (0, 0, 0) (Or.inl ⟨rfl, rfl, le_rfl⟩) 0 1 0 (by norm_num) (by norm_num)
  norm_num at this
