-- Positive (Phase 19, revised in Phase 20): (C1) of the base classes without the Phase 02 batch of 44 entries: new
-- multiplier certificates (uclsM, uclsM2), 2 batch entries only (UBase; Phase 19: 4), the mirror classes by the
-- mirror symmetry (Phase 20), and the U obligation (hU).
import EnzymeLoadingLean.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1U n W m 870 ∧ C1U n W m 1439 ∧ C1U n W m 1580 ∧ C1U n W m 1631 :=
  ⟨EL.UBase.C1U_870 n hn m W hW, EL.UBase.C1U_1439 n hn m W hW,
    EL.UMirror.C1U_mirror n W m 1439 1580 EL.UConeBase.mir1580 (EL.UBase.C1U_1439 n hn m W hW),
    EL.UMirror.C1U_mirror n W m 870 1631 EL.UConeBase.mir1631 (EL.UBase.C1U_870 n hn m W hW)⟩
example : EL.ULowM.uclsM 404 EL.UConeBase.mc404 = true ∧ EL.ULowM.uclsM2 458 EL.UConeBase.mc458 = true :=
  ⟨EL.UConeBase.mc404_ok, EL.UConeBase.mc458_ok⟩
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  EL.UConeBase.hU_cone n hn m W hW
