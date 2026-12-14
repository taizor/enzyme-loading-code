-- Refutation (Phase 06): no point of H₀ can be dropped: without (n + 1, -n) some first letter's U row matches no point.
import EnzymeLoadingLean.Derivation
open EL EL.Deriv
theorem refute : ¬ (TierDB.firstL.all (fun L => rowZero L || (ptsP.erase (aff 1 1, aff 0 (-1))).any (rowPt L)) = true) := by
  decide +kernel
