-- Refutation (Phase 42): the mirror case, the rise letter 38 (KU block).
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem refute : ¬ stU true blK (TierDB.midL.getD 38 []) = true := by decide +kernel
