-- Refutation (Phase 10, A): without the upper relation X ≤ 2Π − 2 (i.e. Z ≥ 1) the map into the low-dimensional
-- region is illegal: b = c = 1, Π = 2, X = 3, W = 100 gives the coordinate R = 2Π − 2 − X = −1 < 0.
import EnzymeLoadingLean.ULow
open EL.ULow
theorem refute : ¬ ∀ b c P X W : ℝ, 1 ≤ b → 1 ≤ c → P ≤ X → 2 * b * P + b * c * X ≤ W + 1 →
    ∀ i, 0 ≤ yU b c P X W i := by
  intro h
  have := h 1 1 2 3 100 le_rfl le_rfl (by norm_num) (by norm_num) 3
  simp [yU] at this; norm_num at this
