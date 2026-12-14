/-
  Phase 06 (C): kernel check of the generator-cone certificates, one chunk per module; the modules import each other in
  a chain so that only one heavy Lean process runs at a time.
-/
import EnzymeLoadingLean.Cones686.Mid2

namespace EL.Cone
open EL.ConeData

theorem mid_3 : ((midCerts.drop 168).take 56).all pilotOK = true := by decide +kernel

end EL.Cone
