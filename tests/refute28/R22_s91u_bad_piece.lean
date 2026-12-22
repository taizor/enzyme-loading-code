-- Refutation (Phase 28): the U cone reduction is not vacuous: the piece B_0(rise 24) g_1 is one of the bad pieces
-- (outside the cone of the base vectors), and its membership in the first U triangle is rejected.
import EnzymeLoadingLean.S91UDef
open EL.S91 EL.Kron
theorem refute : ¬ memU chkU (pcT 24 0 1) 0 = true := by decide +kernel
