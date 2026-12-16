/- Phase 11 (D): kernel check of the multiplier certificates, chunks 8..15 (10 classes each). -/
import EnzymeLoadingLean.ULowMData
namespace EL.ULowM
open EL.ULowM.Data

theorem mcls_8 : mch_8.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_9 : mch_9.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_10 : mch_10.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_11 : mch_11.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_12 : mch_12.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_13 : mch_13.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_14 : mch_14.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_15 : mch_15.all (fun e => uclsM e.1 e.2) = true := by decide +kernel

end EL.ULowM
