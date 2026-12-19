-- Refutation (Phase 15): the one-step form of comparison (D), even T, is false over the reals with only C ≥ 1,
-- D ≥ 0 and sizes ≥ 1 (the real-number version of N07); the proof uses the structure one tier further back.
import EnzymeLoadingLean.H1Poly
open EL.H1
theorem refute : ¬ ∀ u C D N n : ℝ, 1 ≤ u → 1 ≤ C → 0 ≤ D → 1 ≤ N → 1 ≤ n →
    fMainD (u * (C + D) + D) C n - fLastD ((N + 1) * C + 1) ≤
      2 * (fMainB (u * (C + D) + D) C N n - fLastB ((N + 1) * C + 1) ((N + 1) * D - 1) n) := by
  intro h
  have := h 1 1 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold fMainD fLastD fMainB fLastB at this
  norm_num at this
