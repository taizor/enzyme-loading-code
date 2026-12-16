/- Phase 11 (D): kernel check of the multiplier certificates, chunks 16..23 (10 classes each). -/
import EnzymeLoadingLean.ULowMData
namespace EL.ULowM
open EL.ULowM.Data

theorem mcls_16 : mch_16.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_17 : mch_17.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_18 : mch_18.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_19 : mch_19.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_20 : mch_20.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_21 : mch_21.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_22 : mch_22.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
theorem mcls_23 : mch_23.all (fun e => uclsM e.1 e.2) = true := by decide +kernel

end EL.ULowM
