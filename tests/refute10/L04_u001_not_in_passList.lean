-- Refutation (Phase 10, B): U001 (index 214) is not among the low-dimensionally certified classes; claiming it is
-- (a U-ID mismatch) is false. U001 stays certified through the 44.
import EnzymeLoadingLean.ULowAll
open EL.ULowData
theorem refute : ¬ 214 ∈ passList := by decide +kernel
