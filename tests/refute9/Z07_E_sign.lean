-- Refutation (Phase 09, B3): the condition E - |s_c| ≥ 0 cannot be dropped: an alive triple (1, W, 0) (Λ = 1, y = 0)
-- with k₁ = 1, k₂ = 0, s_c = -20, W = 10 has K term -10.
import EnzymeLoadingLean.KPStep
open EL.KPStep
theorem refute : ¬ ∀ (W m c σ : ℝ) (v : Tri), Good W m c σ v → ∀ sc k1 k2 : ℝ, 0 ≤ k1 →
    0 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  intro h
  have := h 10 0 1 0 (1, 10, 0) (Or.inr ⟨1, 0, 0, le_rfl, by simp, by simp, by simp, by simp, by simp⟩) (-20) 1 0
    (by norm_num)
  norm_num at this
