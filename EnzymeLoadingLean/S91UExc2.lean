/-
  Phase 28: the exceptional tails of the rises 40, 46, 48, 66 (U triangles of their U parts).
-/
import EnzymeLoadingLean.S91UDef

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_40 : excAllR 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_46 : excAllR 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_48 : excAllR 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_66 : excAllR 66 = true := by decide +kernel

end EL.S91
