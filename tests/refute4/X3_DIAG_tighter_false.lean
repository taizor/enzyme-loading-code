-- Refutation (Phase 04): the DIAG base bound h_0(1,1) ≤ Π_0 - 1 = n_0 cannot be tightened to n_0 - 1 (n_0 = 1).
import EnzymeLoadingLean.SupportFn
open EL.Support
theorem refute : ¬ h (H0 1) (H0_nonempty 1) (1, 1) ≤ 1 - 1 := by
  intro hle
  have := le_h (H0 1) (H0_nonempty 1) (1, 1) (1, 0) (by simp [H0])
  simp [ip] at this; linarith
