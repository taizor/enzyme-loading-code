-- Refutation (Phase 42): the letter 54 is the chain map 5, not the chain map 4.
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem refute : ¬ tmpl 2 3 14 13 15 false (TierDB.midL.getD 54 []) 4 = true := by decide +kernel
