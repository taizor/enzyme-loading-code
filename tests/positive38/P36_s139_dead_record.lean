-- Positive (Phase 38): the record of (19, 175) with the shift and the start ratio (0, 0) is accepted.
import EnzymeLoadingLean.S139DeadData
open EL.S139
theorem positive : deadOK ⟨19, 175, false, false, false, 1, some (0, 0)⟩ = true := by decide +kernel
