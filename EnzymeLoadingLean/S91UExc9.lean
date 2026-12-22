/-
  Phase 28: the exceptional tails of the rises 102, 103 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_102 : excAllR 102 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_103 : excAllR 103 = true := by decide +kernel

end EL.S91
