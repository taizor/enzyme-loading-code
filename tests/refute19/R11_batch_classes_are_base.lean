-- Refutation (Phase 19): the 4 classes kept with a batch certificate are base classes (extreme directions of the U
-- parts), not reduced to the cone.
import EnzymeLoadingLean.UCone
theorem refute : ¬ ∃ e ∈ EL.UConeData.allEntries, e.1 = 870 ∨ e.1 = 1439 ∨ e.1 = 1580 ∨ e.1 = 1631 := by
  decide +kernel
