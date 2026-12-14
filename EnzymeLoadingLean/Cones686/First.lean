/-
  Phase 06 (C): kernel check of the generator-cone certificates, one chunk per module; the modules import each other in
  a chain so that only one heavy Lean process runs at a time.
-/
import EnzymeLoadingLean.ConeCert
import EnzymeLoadingLean.ConeCertAll

namespace EL.Cone
open EL.ConeData

theorem first_all : firstCerts.all pilotOK = true := by decide +kernel

end EL.Cone
