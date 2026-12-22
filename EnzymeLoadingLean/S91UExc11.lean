/-
  Phase 28: the exceptional tails of the rises 106, 107 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_106 : excAllR 106 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_107 : excAllR 107 = true := by decide +kernel

end EL.S91
