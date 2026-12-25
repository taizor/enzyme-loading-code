-- Positive (Phase 42): for j - 1 even the letter 7 passes the stop condition without the chains.
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem positive : stU true blP (TierDB.midL.getD 7 []) = true := by decide +kernel
