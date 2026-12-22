/-
  Phase 28: the exceptional tails of the rises 96, 97 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_96 : excAllR 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_97 : excAllR 97 = true := by decide +kernel

end EL.S91
