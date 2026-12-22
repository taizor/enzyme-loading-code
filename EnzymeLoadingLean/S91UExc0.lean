/-
  Phase 28: the exceptional tails of the rises 18, 19, 21, 22 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_18 : excAllR 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_19 : excAllR 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_21 : excAllR 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_22 : excAllR 22 = true := by decide +kernel

end EL.S91
