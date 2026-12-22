-- Refutation (Phase 28): the coupled tail (rise 18, s = 2, e = 8) is not in the first U triangle ((C1) fails for the
-- 48 coupled tails, so no triangle can hold them).
import EnzymeLoadingLean.S91UDef
open EL.S91 EL.Kron
theorem refute : ¬ memU chkU (utT 18 2 8) 0 = true := by decide +kernel
