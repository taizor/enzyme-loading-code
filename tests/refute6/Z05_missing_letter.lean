-- Refutation (Phase 06): no map of letterData can be dropped: without the map of C1:01/10 (index 14) some stored middle
-- letter has a nonzero U block that matches none of the remaining maps.
import EnzymeLoadingLean.Derivation
open EL EL.Deriv EL.Letters
theorem refute : ¬ (TierDB.midL.all (fun L => uuZero L || (letterData.erase ⟨0, 1, 1, 1, 0, 0⟩).any (dataMatch L)) = true) := by
  decide +kernel
