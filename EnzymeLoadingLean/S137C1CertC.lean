/-
  Phase 33: kernel checks of the (C1) certificates at the cut L - 1 of the cone vectors 6..8 (S137C1Data).
-/
import EnzymeLoadingLean.S137C1
import EnzymeLoadingLean.S137C1Data

set_option Elab.async false

namespace EL.S137D

theorem cert1_6 : EL.S137C.certsOK1 cU6 cC6 = true := by decide +kernel

theorem cert1_7 : EL.S137C.certsOK1 cU7 cC7 = true := by decide +kernel

theorem cert1_8 : EL.S137C.certsOK1 cU8 cC8 = true := by decide +kernel

end EL.S137D
