-- Refutation (Phase 06): a certificate with a negated numerator (negative cone coefficient) is rejected.
import EnzymeLoadingLean.ConeCert
open EL EL.Cone EL.ConeData
theorem refute : ¬ (pilotOK ⟨1, 6, [1, 3], [288230376151711744], [[144115188075855873], [144115188075855872]]⟩ = true) := by
  decide +kernel
