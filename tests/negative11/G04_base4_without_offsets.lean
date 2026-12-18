-- Fail-closed (Phase 11 continued, base4): the base4 certificate does not certify the class on the region without the
-- m ≥ 4 offsets (X − Π ≥ 21, 2Z − Π ≥ 20): the constraint of path length cannot be dropped.
import EnzymeLoadingLean.ULowGAll
open EL.ULowG
example : uclsG ⟨false, 1, false, 1, 1, 0⟩ 186 Data.base4_186 = true := by decide +kernel
