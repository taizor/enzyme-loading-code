-- Refutation (Phase 04): the even-T main δ with the wrong coefficient (2 n_L + 2 instead of 2 n_L + 1) is a
-- different form: at T = 4 and all sizes 1 the true δ is 10 and the damaged one is 12.
import EnzymeLoadingLean.BothG
set_option linter.unusedSimpArgs false
open EL.Path Finset
noncomputable def deltaWrong (n : ℕ → ℝ) (L : ℕ) : ℝ := (n (L - 2) + 1) * ((2 * n L + 2) * g1 n L + 2 * n L * f1 n L)

theorem refute : ¬ ∀ n : ℕ → ℝ, deltaWrong n 3 = deltaMain n 3 := by
  intro h
  have := h (fun _ => 1)
  simp [deltaWrong, deltaMain, g1, f1, prI, Finset.sum_filter, Finset.sum_range_succ] at this
