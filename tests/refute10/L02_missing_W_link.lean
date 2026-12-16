-- Refutation (Phase 10, A): without the relation W + 1 ≥ 2bΠ + bcX (W_link) the coordinate V is negative:
-- b = c = 1, Π = X = 2, W = 0 gives V = W + 1 − 2bΠ − bcX = −5.
import EnzymeLoadingLean.ULow
open EL.ULow
theorem refute : ¬ ∀ b c P X W : ℝ, 1 ≤ b → 1 ≤ c → P ≤ X → X ≤ 2 * P - 2 → ∀ i, 0 ≤ yU b c P X W i := by
  intro h
  have := h 1 1 2 2 0 le_rfl le_rfl le_rfl (by norm_num) 4
  simp [yU] at this; norm_num at this
