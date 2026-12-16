-- Fail-closed (Phase 11, B5): a negative multiplier is rejected even though the residual would be 0.
import EnzymeLoadingLean.ULowM
open EL EL.ULowM EL.KPCov
example : certOK (pc_ (-1)) [pc_ 1] 1 [([0], pc_ (-1))] = true := by decide
