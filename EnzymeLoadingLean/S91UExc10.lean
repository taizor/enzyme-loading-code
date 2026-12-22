/-
  Phase 28: the exceptional tails of the rises 104, 105 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_104 : excAllR 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_105 : excAllR 105 = true := by decide +kernel

end EL.S91
