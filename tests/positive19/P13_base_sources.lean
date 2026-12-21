-- Positive (Phase 19): (C1) of the 28 base classes without the Phase 02 batch of 44 entries: 3 new multiplier
-- certificates (uclsM), 2 on the extended region (uclsM2), 4 batch entries only (UBase4), and the U obligation (hU).
import EnzymeLoadingLean.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    C1U n W m 870 ∧ C1U n W m 1439 ∧ C1U n W m 1580 ∧ C1U n W m 1631 :=
  ⟨EL.UBase4.C1U_870 n hn m W hW, EL.UBase4.C1U_1439 n hn m W hW, EL.UBase4.C1U_1580 n hn m W hW,
    EL.UBase4.C1U_1631 n hn m W hW⟩
example : EL.ULowM.uclsM 404 EL.UConeBase.mc404 = true ∧ EL.ULowM.uclsM2 458 EL.UConeBase.mc458 = true :=
  ⟨EL.UConeBase.mc404_ok, EL.UConeBase.mc458_ok⟩
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  EL.UConeBase.hU_cone n hn m W hW
