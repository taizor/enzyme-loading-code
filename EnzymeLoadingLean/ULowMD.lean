/- Phase 11 (D): kernel check of the multiplier certificates, chunks 24..30 (10 classes each). -/
import EnzymeLoadingLean.ULowMData
namespace EL.ULowM
open EL.ULowM.Data

theorem mcls_24 : mch_24.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_25 : mch_25.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_26 : mch_26.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_27 : mch_27.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_28 : mch_28.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_29 : mch_29.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_30 : mch_30.all (fun e => uclsM e.1 e.2) = true := by decide +kernel

end EL.ULowM
