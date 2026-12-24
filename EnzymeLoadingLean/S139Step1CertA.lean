/-
  Phase 34: kernel checks of the Step 1 certificates (cut L - 1, pieces without U-DIAG) of the cone vectors 0..2
  of Proposition S139 (S139Step1Data).
-/
import EnzymeLoadingLean.S139U
import EnzymeLoadingLean.S139Step1Data

set_option Elab.async false

namespace EL.S139D

theorem certN_0 : EL.S139.certsOKN cU0 cC0 = true := by decide +kernel

theorem certN_1 : EL.S139.certsOKN cU1 cC1 = true := by decide +kernel

theorem certN_2 : EL.S139.certsOKN cU2 cC2 = true := by decide +kernel

end EL.S139D
