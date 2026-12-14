-- Refutation (Phase 06): a certificate with the zero denominator is rejected (den has no nonzero constant term).
import EnzymeLoadingLean.ConeCert
open EL EL.Cone EL.ConeData
theorem refute : ¬ (pilotOK ⟨1, 6, [1, 3], [], [[144115188075855872], [144115188075855872]]⟩ = true) := by
  decide +kernel
