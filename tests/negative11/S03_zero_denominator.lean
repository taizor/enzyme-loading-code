-- Fail-closed (Phase 11, B5): the denominator D = 0 is rejected (0·p − 0 would have nonnegative coefficients).
import EnzymeLoadingLean.ULowM
open EL EL.ULowM EL.KPCov
example : certOK (pc_ (-1)) [] 0 [] = true := by decide
