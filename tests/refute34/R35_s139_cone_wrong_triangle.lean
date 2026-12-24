-- Refutation (Phase 34): the cone membership of Step 1 of Proposition S139 is not vacuous: the Step 1 vector of the
-- start 13 and the last generator 165 does not lie in triangle 1 of the 12 cone vectors (its hint is triangle 0).
import EnzymeLoadingLean.S139Step1
open EL.S139
theorem refute : ¬ memC (vT 13 165 0) 1 = true := by decide +kernel
