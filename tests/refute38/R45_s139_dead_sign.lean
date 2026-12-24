-- Refutation (Phase 38): the second component of the PU row of start 21 is negative, so the record of (21, 175) with
-- the sign + is rejected.
import EnzymeLoadingLean.S139DeadData
open EL.S139
theorem refute : ¬ deadOK ⟨21, 175, false, false, false, 0, none⟩ = true := by decide +kernel
