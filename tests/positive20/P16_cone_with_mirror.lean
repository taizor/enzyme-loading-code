-- Positive (Phase 20): the cone reduction with the mirror symmetry: 18 triangles, 911 entries (one class of each
-- mirror pair), 767 mirror pairs, and the U obligation (hU) on integer paths.
import EnzymeLoadingLean.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov
example : EL.UConeData.nTri = 18 ∧ EL.UConeData.allEntries.length = 911 ∧ EL.UConeData.mirPairs.length = 767 := by
  decide +kernel
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u :=
  EL.UConeBase.hU_cone_nat N hN m W hW
