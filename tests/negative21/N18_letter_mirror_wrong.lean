-- Fail-closed (Phase 21): the mirror check of letters rejects a wrong partner (the partner of middle letter 0 is 1,
-- not 2).
import EnzymeLoadingLean.FFMirror
example : EL.FF.letMir (EL.TierDB.midL.getD 0 []) (EL.TierDB.midL.getD 2 []) = true := by decide +kernel
