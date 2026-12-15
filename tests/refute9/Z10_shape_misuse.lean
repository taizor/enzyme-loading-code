-- Refutation (Phase 09, A2): a non-carrier letter (FC, mid-529) does not have the carrier block: the shape of each
-- single-variable letter matters (no uniform carrier action).
import EnzymeLoadingLean.PrefixKP
open EL.PrefixKP
theorem refute : ¬ blockIs (EL.TierDB.midL.getD 529 []) (spec (dOf 25) 0) = true := by decide +kernel
