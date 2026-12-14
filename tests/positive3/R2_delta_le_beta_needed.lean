-- the hypothesis δ ≤ β of z_ge_beta_of_ge is needed: β = 10, δ = 1000 has no real root, W* = 4, and W = 4 gives
-- W + 1 = 5 < β (a real counterexample)
import EnzymeLoadingLean.Path
open EL.Path
example : Wstar 10 1000 ≤ 4 ∧ ¬ ((10 : ℝ) ≤ 4 + 1) := by
  refine ⟨?_, by norm_num⟩
  unfold Wstar zstar
  rw [Real.sqrt_eq_zero'.2 (by norm_num)]
  norm_num
