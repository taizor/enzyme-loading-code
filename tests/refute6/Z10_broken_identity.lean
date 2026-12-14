-- Refutation (Phase 06): a certificate whose entrywise identity is broken (den 2 replaced by 3) is rejected.
import EnzymeLoadingLean.ConeCert
open EL EL.Cone EL.ConeData
theorem refute : ¬ (pilotOK ⟨1, 6, [1, 3], [432345564227567616], [[144115188075855872], [144115188075855872]]⟩ = true) := by
  decide +kernel
