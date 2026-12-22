/-
  Phase 29: the exceptional tails of the rises 18, 19, 21, 22, 24, 26, 30, 31, 40, 46, 48, 66, 72, 73 (U triangles of their U parts).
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
set_option maxRecDepth 100000 in
theorem exc_24 : excAllR 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_26 : excAllR 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_30 : excAllR 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_31 : excAllR 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_40 : excAllR 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_46 : excAllR 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_48 : excAllR 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_66 : excAllR 66 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_72 : excAllR 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_73 : excAllR 73 = true := by decide +kernel

end EL.S91
