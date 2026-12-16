/- Phase 11 (D): kernel check of the multiplier certificates, chunks 0..7 (10 classes each). -/
import EnzymeLoadingLean.ULowMData
namespace EL.ULowM
open EL.ULowM.Data

theorem mcls_0 : mch_0.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_1 : mch_1.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_2 : mch_2.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_3 : mch_3.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_4 : mch_4.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_5 : mch_5.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_6 : mch_6.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_7 : mch_7.all (fun e => uclsM e.1 e.2) = true := by decide +kernel

end EL.ULowM
