-- Refutation: the threshold number of two dual cycles is not 6.
import EnzymeLoadingLean.Applications
open EL.Gen
theorem refute : ¬ W18 2 2 = 6 := by
  intro h
  have : (2 : ℝ) * (2 + 2) - 1 ≤ W18 2 2 := le_max_left _ _
  rw [h] at this; norm_num at this
