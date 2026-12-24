-- Refutation (Phase 40): the bounce class is not empty: some stored middle letter goes from level 2 to level 1.
import EnzymeLoadingLean.S98Def
open EL EL.S98
set_option maxRecDepth 100000 in
theorem refute : ¬ (TierDB.midL.all (blkZ 2 1)) = true := by decide +kernel
