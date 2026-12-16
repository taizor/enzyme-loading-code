/- Phase 11 (C): kernel check of the multiplier pilot (U class 1, U049 (regression), 3 multiplier and 3 free classes). -/
import EnzymeLoadingLean.ULowMDataPilot
namespace EL.ULowM
theorem pilot_m : DataPilot.mch_0.all (fun e => uclsM e.1 e.2) = true := by decide +kernel
end EL.ULowM
