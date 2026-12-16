-- Positive (Phase 10, B): the low-dimensional pilot: U001 fails, U049 passes, a crude and a sided class pass, the
-- multiplier class fails (kernel evaluation of the verifier).
import EnzymeLoadingLean.ULow
open EL.ULow
example : [214, 942, 1, 24, 0].map uclsOK = [false, true, true, true, false] := by decide +kernel
