-- Refutation (Phase 11, A): the remaining set after Phase 11 cannot lose a member: its length is not 49.
import EnzymeLoadingLean.ULowMAll
open EL.ULowM
theorem refute : ¬ remList11.length = 49 := by decide +kernel
