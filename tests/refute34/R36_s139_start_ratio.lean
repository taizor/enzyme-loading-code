-- Refutation (Phase 34): the start-ratio check of Proposition S139 is not vacuous: for the start 13 the ratio
-- Y0 = (0, 0) does not satisfy the PU row equation kp = pt Y1 - kt Y2 (kp = 1 - n0).
import EnzymeLoadingLean.S139Step1
open EL EL.S139
theorem refute : ¬ ratioOK 13 13 ([(1, [])], [], []) = true := by decide +kernel
