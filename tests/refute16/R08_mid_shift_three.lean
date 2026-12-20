-- Refutation (Phase 16): some middle letters raise the level by three, so an open-start word can be at level 3 after
-- one tier and the reduction meets prefixes of a single tier ((H1) is needed for sub-paths of every length).
import EnzymeLoadingLean.S58
theorem refute : ¬ ∀ g < 728, EL.S58.shOf (EL.Cone.letterOf 1 g) ≤ 2 := by decide +kernel
