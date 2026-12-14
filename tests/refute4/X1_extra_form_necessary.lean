-- Refutation (Phase 04): a threshold that drops the additional last form of even T is NOT sufficient.
-- T = 4 (L = 3), sizes (1, 5, 10, 20): at W = 3766 every other form has Q ≥ 0 and z ≥ β (W is above their
-- largest roots), but Q of the additional form is -33856 < 0.  Kernel-checked with the real definitions.
import EnzymeLoadingLean.BothG
set_option linter.unusedSimpArgs false
open EL.Path Finset
noncomputable def nX (u : ℕ) : ℝ := if u = 0 then 1 else if u = 1 then 5 else if u = 2 then 10 else if u = 3 then 20 else 1

theorem extra_needed : Q (betaExtra nX 3) (deltaExtra nX 3) 3766 = -33856 := by
  simp [Q, betaExtra, deltaExtra, e2, P, prI, nX, Finset.sum_filter, Finset.prod_Ico_succ_top, Finset.sum_Ico_succ_top,
    Finset.Ico_self]
  norm_num [Finset.sum_Ico_succ_top, Finset.prod_Ico_succ_top]

theorem main_ok : 0 ≤ Q (betaMain nX 3) (deltaMain nX 3) 3766 ∧ betaMain nX 3 ≤ 3766 + 1 := by
  simp [Q, betaMain, deltaMain, Ge, e1, g1, f1, hh, prI, nX, Finset.sum_filter, Finset.sum_range_succ,
    Finset.prod_Ico_succ_top]
  norm_num [Finset.prod_Ico_succ_top]

theorem tiers_ok : ∀ i < 3, 0 ≤ Q (beta nX 3 i) (delta nX 3 i) 3766 ∧ beta nX 3 i ≤ 3766 + 1 := by
  intro i hi
  interval_cases i <;>
  simp [Q, beta, delta, M, P, Pi, c, d, prI, nX, Finset.sum_Ico_succ_top, Finset.prod_Ico_succ_top, Finset.prod_range_succ] <;> norm_num [Finset.sum_Ico_succ_top, Finset.prod_Ico_succ_top, Finset.prod_range_succ]

/-- the false claim "the forms without the additional one suffice" is refuted -/
theorem refute : ¬ (∀ W : ℝ, (0 ≤ Q (betaMain nX 3) (deltaMain nX 3) W ∧ betaMain nX 3 ≤ W + 1) →
    (∀ i < 3, 0 ≤ Q (beta nX 3 i) (delta nX 3 i) W ∧ beta nX 3 i ≤ W + 1) →
    0 ≤ Q (betaExtra nX 3) (deltaExtra nX 3) W) := by
  intro h
  have := h 3766 main_ok tiers_ok
  rw [extra_needed] at this; norm_num at this
