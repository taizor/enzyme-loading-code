-- Fail-closed (Phase 19): the multiplier certificate of class 404 does not certify the batch class 870.
import EnzymeLoadingLean.UConeBase
example : EL.ULowM.uclsM 870 EL.UConeBase.mc404 = true := by decide +kernel
