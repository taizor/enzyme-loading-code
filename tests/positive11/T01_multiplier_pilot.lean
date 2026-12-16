-- Positive (Phase 11, C): the first entry of the multiplier pilot (U class 1, index 0) passes in the kernel.
import EnzymeLoadingLean.ULowMDataPilot
open EL EL.ULowM
example : (DataPilot.mch_0.take 1).all (fun e => e.1 == 0 && uclsM e.1 e.2) = true := by decide +kernel
