/-
  Phase 28: the exceptional tails of the rises 85, 86 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_85 : excAllR 85 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_86 : excAllR 86 = true := by decide +kernel

end EL.S91
