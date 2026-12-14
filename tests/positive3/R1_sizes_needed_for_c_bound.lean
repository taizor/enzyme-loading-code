-- the hypothesis "sizes ≥ 1" of cd_bounds is needed: with all sizes 0, c_1 = 0 < 1 (a real counterexample)
import EnzymeLoadingLean.Path
open EL.Path
example : ¬ (1 ≤ c (fun _ => (0 : ℝ)) 1) := by
  simp [c, Pi, d, prI]
