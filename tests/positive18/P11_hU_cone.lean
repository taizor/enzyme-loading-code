-- Positive (Phase 18): the U obligation (hU) of S88 by the cone reduction: (C1) for the 28 base classes and the kernel
-- check of 30 triangles and 1,664 entries give (C1) for every U class outside the first family, on real paths.
import EnzymeLoadingLean.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  EL.UConeBase.hU_cone n hn m W hW
example : EL.UConeData.baseIds.length = 28 ∧ EL.UConeData.nTri = 30 ∧ EL.UConeData.allEntries.length = 1664 := by
  decide +kernel
