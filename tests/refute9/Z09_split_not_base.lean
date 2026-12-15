-- Refutation (Phase 09, D): the base domain does not cover the split and base4 classes (labels 1, 2 occur).
import EnzymeLoadingLean.TailPart
open EL.TailPart
theorem refute : ¬ (cnt 1 = 0 ∨ cnt 2 = 0) := by rw [cnt_split, cnt_base4]; decide
