-- Refutation (Phase 33): the U-free test of Proposition S137 is not vacuous: generator 26 has a nonzero U part.
import EnzymeLoadingLean.S137Class
open EL.S92
theorem refute : ¬ uFree 26 = true := by decide +kernel
