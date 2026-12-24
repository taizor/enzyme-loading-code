-- Positive (Phase 39): the record of (17, 175) passes the extra data of the alive words (KP margin W, KU lead ≥ k,
-- π₀,₁₈ ≥ L + k).
import EnzymeLoadingLean.S139Special
open EL.S139
theorem positive : aliveOK ⟨17, 175, false, false, false, 0, none⟩ = true := by decide +kernel
