-- Refutation (Phase 06): the restriction to the single-variable class is needed: some stored middle letters do have
-- entries from non-U states into U states (so U ratios are not autonomous for arbitrary words).
import EnzymeLoadingLean.Derivation
open EL EL.Deriv
theorem refute : ¬ (TierDB.midL.all noInflow = true) := by decide +kernel
