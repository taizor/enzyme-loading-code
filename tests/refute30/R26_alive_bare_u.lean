-- Refutation (Phase 30): the alive check is not vacuous: the bare U part of the coupled tail (rise 18, s = 2, e = 8)
-- (without the K term, (C1) fails) is rejected in the first alive U triangle.
import EnzymeLoadingLean.S91AliveDef
open EL.S91 EL.Kron
theorem refute : ¬ memA (utT 18 2 8) 0 = true := by decide +kernel
