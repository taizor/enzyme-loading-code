-- Refutation (Phase 27): the Kronecker positivity test of a triangle of the S91 cone reduction is not vacuous: with the
-- opposite orientation, the determinant of the first triangle (part 0, generators 0, 1, 2) is rejected.
import EnzymeLoadingLean.S91KPDef
open EL.S91 EL.Kron
theorem refute : ¬ posE (orE false (det3T (gT 0 0) (gT 0 1) (gT 0 2))) = true := by decide +kernel
