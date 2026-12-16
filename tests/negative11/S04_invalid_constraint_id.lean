-- Fail-closed (Phase 11, B5): a constraint index outside the list is rejected, not read as the zero constraint.
import EnzymeLoadingLean.ULowM
open EL EL.ULowM EL.KPCov
example : certOK [] [] 1 [([3], pc_ 1)] = true := by decide
