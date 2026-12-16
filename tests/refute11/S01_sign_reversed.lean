-- Refutation (Phase 11, B2): a test of p + Σ λ g ≥ 0 (coefficientwise) does not give p ≥ 0: p = −1, g = 1, λ = 1.
import EnzymeLoadingLean.ULowM
open EL EL.ULowM EL.KPCov
theorem refute : ¬ ∀ (p g : Poly) (y : Nat → ℝ), allNonneg (merge p g) = true → 0 ≤ Poly.eval y g → 0 ≤ Poly.eval y p := by
  intro h
  have := h (pc_ (-1)) (pc_ 1) (fun _ => 0) (by decide) (by simp [eval_pc])
  simp [eval_pc] at this; linarith
