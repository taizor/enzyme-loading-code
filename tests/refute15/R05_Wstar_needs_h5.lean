-- Refutation (Phase 15): Δβ ≥ 0 alone (with δ ≤ β, β ≥ 1) does not order the largest roots; the condition
-- 2Δβ - Δδ ≥ 0 of Prop S59 is needed.  Counterexample: β = β' = 4, δ = 0, δ' = 4 (W* = 1 + 2√2 > 3).
import EnzymeLoadingLean.H1Poly
open EL.Path
theorem refute : ¬ ∀ β δ β' δ' : ℝ, δ ≤ β → 1 ≤ β → δ' ≤ β' → β ≤ β' → Wstar β δ ≤ Wstar β' δ' := by
  intro h
  have h1 := h 4 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Wstar zstar at h1
  have e1 : Real.sqrt ((4:ℝ) ^ 2 + 4 * 4 - 4 * 4) = 4 := by
    rw [show (4:ℝ) ^ 2 + 4 * 4 - 4 * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : (4:ℝ) < Real.sqrt ((4:ℝ) ^ 2 + 4 * 4 - 4 * 0) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [e1] at h1
  norm_num at h1 e2
  linarith
