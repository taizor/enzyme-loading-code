-- Refutation (Phase 10, B): the low-dimensional test (crude and sided pieces) does not certify the multiplier-family
-- class u = 0 (U class 1); a wrong piece choice cannot make it pass.
import EnzymeLoadingLean.ULow
open EL.ULow
theorem refute : ¬ uclsOK 0 = true := by decide +kernel
