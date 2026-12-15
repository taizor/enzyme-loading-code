-- Refutation (Phase 07, C3 / Z07): word_ratio may not be applied outside the single-variable class: some middle letters
-- have an entry from a non-U state into a U state.
import EnzymeLoadingLean.Derivation
open EL.Deriv
theorem refute : ¬ EL.TierDB.midL.all noInflow = true := by decide +kernel
