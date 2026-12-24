-- Positive (Phase 41): the first letter 470 (level 0 → 2, not trivial) is ≥ 0 on the cone D = 2 n₀.
import EnzymeLoadingLean.S140Def
open EL EL.S98 EL.S140
theorem positive : (start2W (TierDB.midL.getD 470 []) && !(blkZ 0 2 (TierDB.midL.getD 470 []))) = true := by decide +kernel
