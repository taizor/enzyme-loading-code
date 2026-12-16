-- Fail-closed (Phase 11, B5): a class with an empty certificate list (missing cases) is rejected; U001 (index 214) has
-- no complete multiplier certificate (it stays certified through the 44).
import EnzymeLoadingLean.ULowM
open EL EL.ULowM
example : uclsM 214 [] = true := by decide +kernel
