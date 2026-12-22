/-
  Phase 31: the kernel checks of the dead words of the coupled tails.
-/
import EnzymeLoadingLean.S92Def

set_option Elab.async false

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.S91

set_option maxRecDepth 100000 in
theorem extH_len : S92Data.extH.length = 32 := by decide +kernel

set_option maxRecDepth 100000 in
theorem ext_all : S92Data.extH.all extOK1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dtri_all : (List.range S92Data.dtris.length).all dtriOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cone_all : S92Data.dconeH.all coneOK1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dead_cover : deadCover = true := by decide +kernel

end EL.S92
