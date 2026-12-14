/-
  Phase 06 (C): kernel check of the generator-cone certificates, one chunk per module; the modules import each other in
  a chain so that only one heavy Lean process runs at a time.
-/
import EnzymeLoadingLean.Cones686.Mid4

namespace EL.Cone
open EL.ConeData

theorem mid_5 : ((midCerts.drop 280).take 56).all pilotOK = true := by decide +kernel

end EL.Cone
