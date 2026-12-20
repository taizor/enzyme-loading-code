-- Positive (Phase 18): S88 on integer paths with (hU) from the cone reduction (no Phase 10-14 chain in the closure).
import EnzymeLoadingLean.S88Paper
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u :=
  EL.UConeBase.hU_cone_nat N hN m W hW
