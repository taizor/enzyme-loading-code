-- Positive (Phase 41): the rise 1 → 2 of letter 8 (not trivial) keeps the cones of `S149Def`.
import EnzymeLoadingLean.S149Def
open EL EL.S98 EL.S140 EL.S149
theorem positive : (m12W (TierDB.midL.getD 8 []) && !(blkZ 1 2 (TierDB.midL.getD 8 []))) = true := by decide +kernel
