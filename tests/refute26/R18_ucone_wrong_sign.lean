-- Refutation (Phase 26): the Kronecker positivity test of a triangle is not vacuous: with the opposite sign, the
-- determinant of the first triangle (67, 168, 458) is rejected.
import EnzymeLoadingLean.UConeK
open EL.UCone EL.Kron
theorem refute : ¬ kronPos SU wU (evZ ptU (sgnK false (numK 67 67 168 458 0))) = true := by decide +kernel
