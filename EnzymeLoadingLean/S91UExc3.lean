/-
  Phase 28: the exceptional tails of the rises 72, 73, 74, 84 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_72 : excAllR 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_73 : excAllR 73 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_74 : excAllR 74 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_84 : excAllR 84 = true := by decide +kernel

end EL.S91
