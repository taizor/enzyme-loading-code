/-
  Phase 33: kernel checks of the (C1) certificates at the cut L - 1 of the cone vectors 3..5 (S137C1Data).
-/
import EnzymeLoadingLean.S137C1
import EnzymeLoadingLean.S137C1Data

set_option Elab.async false

namespace EL.S137D

theorem cert1_3 : EL.S137C.certsOK1 cU3 cC3 = true := by decide +kernel

theorem cert1_4 : EL.S137C.certsOK1 cU4 cC4 = true := by decide +kernel

theorem cert1_5 : EL.S137C.certsOK1 cU5 cC5 = true := by decide +kernel

end EL.S137D
