/-
  Phase 34: kernel checks of the Step 1 certificates (cut L - 1, pieces without U-DIAG) of the cone vectors 3..5
  of Proposition S139 (S139Step1Data).
-/
import EnzymeLoadingLean.S139U
import EnzymeLoadingLean.S139Step1Data

set_option Elab.async false

namespace EL.S139D

theorem certN_3 : EL.S139.certsOKN cU3 cC3 = true := by decide +kernel

theorem certN_4 : EL.S139.certsOKN cU4 cC4 = true := by decide +kernel

theorem certN_5 : EL.S139.certsOKN cU5 cC5 = true := by decide +kernel

end EL.S139D
