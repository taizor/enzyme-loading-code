-- Refutation (Phase 42): the letter 7 needs the chains only when j - 1 is odd.
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem refute : ¬ stU false blP (TierDB.midL.getD 7 []) = true := by decide +kernel
