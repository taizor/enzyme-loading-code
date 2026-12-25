-- Positive (Phase 42): the letter 26 rises and passes the rise check (chain template and pairs).
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem positive : (isRise (TierDB.midL.getD 26 []) && riseOK true (TierDB.midL.getD 26 [])) = true := by decide +kernel
