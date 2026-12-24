-- Refutation (Phase 38): start 19 has a zero KU lead, so the dead record of (19, 175) without the shift of the stop
-- is rejected (the other lead is not > 0).
import EnzymeLoadingLean.S139DeadData
open EL.S139
theorem refute : ¬ deadOK ⟨19, 175, false, false, false, 0, some (0, 0)⟩ = true := by decide +kernel
