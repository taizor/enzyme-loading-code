-- Refutation (Phase 27): the membership test of the S91 cone reduction is not vacuous: the part 0 of (s, e) = (0, 0)
-- lies in triangle 0, and the Cramer numerators of triangle 1 are rejected.
import EnzymeLoadingLean.S91KPDef
open EL.S91 EL.Kron
theorem refute : ¬ memOK1 0 0 0 1 = true := by decide +kernel
