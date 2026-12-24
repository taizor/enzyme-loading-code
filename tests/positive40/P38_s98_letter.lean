-- Positive (Phase 40): the first stored middle letter keeps the four cones.
import EnzymeLoadingLean.S98Def
open EL EL.S98
theorem positive : midOK (TierDB.midL.getD 0 []) = true := by decide +kernel
