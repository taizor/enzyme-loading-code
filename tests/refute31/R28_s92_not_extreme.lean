-- Refutation (Phase 31): the extreme test is not vacuous: the coupled U part of (rise 18, s = 2, e = 8) is not an
-- extreme (it is handled by a pool triangle).
import EnzymeLoadingLean.S92Def
open EL.S92
theorem refute : ¬ extOK1 (18, 74, 1) = true := by decide +kernel
