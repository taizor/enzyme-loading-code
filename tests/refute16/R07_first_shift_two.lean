-- Refutation (Phase 16): not every first letter raises the level by at most one (some go from level 1 to level 3).
import EnzymeLoadingLean.S58
theorem refute : ¬ ∀ g < 79, EL.S58.shOf (EL.Cone.letterOf 0 g) ≤ 1 := by decide +kernel
