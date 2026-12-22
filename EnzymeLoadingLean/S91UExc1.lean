/-
  Phase 28: the exceptional tails of the rises 24, 26, 30, 31 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_24 : excAllR 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_26 : excAllR 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_30 : excAllR 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_31 : excAllR 31 = true := by decide +kernel

end EL.S91
