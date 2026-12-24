-- Refutation (Phase 33): the cone membership of Proposition S137 is not vacuous: the U part of the level-1 last
-- generator 26 does not lie in triangle 2 of the 9 cone vectors (its hint is triangle 0).
import EnzymeLoadingLean.S137Class
open EL.S92
theorem refute : ¬ memC (uvT 26) 2 = true := by decide +kernel
