-- Refutation (Phase 39): start 19 has no KP row, so its record cannot use the start ratio of Step 1 with
-- π₀,₁₈ ≥ L + k (the bound of the KP row alive since the start).
import EnzymeLoadingLean.S139Special
open EL.S139
theorem refute : ¬ aliveOK ⟨19, 175, false, false, false, 1, none⟩ = true := by decide +kernel
