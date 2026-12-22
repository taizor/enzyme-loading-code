-- Refutation (Phase 31): the pool-triangle test is not vacuous: the coupled U part of (rise 18, s = 2, e = 8) is
-- rejected in the pool triangle 11.
import EnzymeLoadingLean.S92Def
open EL.S92
theorem refute : ¬ coneOK1 (18, 74, 11) = true := by decide +kernel
