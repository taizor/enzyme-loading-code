/-
  Phase 33: kernel checks of the (C1) certificates at the cut L - 1 of the cone vectors 0..2 (S137C1Data).
-/
import EnzymeLoadingLean.S137C1
import EnzymeLoadingLean.S137C1Data

set_option Elab.async false

namespace EL.S137D

theorem cert1_0 : EL.S137C.certsOK1 cU0 cC0 = true := by decide +kernel

theorem cert1_1 : EL.S137C.certsOK1 cU1 cC1 = true := by decide +kernel

theorem cert1_2 : EL.S137C.certsOK1 cU2 cC2 = true := by decide +kernel

end EL.S137D
