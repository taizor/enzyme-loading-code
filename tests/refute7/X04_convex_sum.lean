-- Refutation (Phase 07, A6): the vertex reduction needs weights summing to 1: for the constant (affine) function 1 and
-- the weight list [(2, 0)] the value is 1, the weighted sum 2.
import EnzymeLoadingLean.Hull
open EL.Hull EL.Support
theorem refute : ¬ ∀ w : List (ℝ × Row), (∀ q ∈ w, 0 ≤ q.1) →
    ((fun _ : Row => (1 : ℝ)) (w.map (fun q => q.1 • q.2)).sum) = (w.map (fun q => q.1 * (1 : ℝ))).sum := by
  intro h
  have := h [(2, 0)] (by simp)
  norm_num at this
