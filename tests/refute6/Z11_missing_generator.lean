-- Refutation (Phase 06): mid-006 is not a multiple of the single generator mid-001 (a generator is missing).
import EnzymeLoadingLean.ConeCert
open EL EL.Cone EL.ConeData
theorem refute : ¬ (pilotOK ⟨1, 6, [1], [288230376151711744], [[144115188075855872]]⟩ = true) := by
  decide +kernel
