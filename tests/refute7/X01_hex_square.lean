-- Refutation (Phase 07, A1): the hexagon needs the condition |x + y| ≤ 1: the square |x|, |y| ≤ 1 is not Δ₁ - Δ₁
-- ((1, 1) is in the square but not a difference of two points of Δ₁).
import EnzymeLoadingLean.Hull
open EL.Hull EL.Support
theorem refute : ¬ ∀ v : Row, (|v.1| ≤ 1 ∧ |v.2| ≤ 1) → ∃ p q : Row, tri 1 p ∧ tri 1 q ∧ v = p - q := by
  intro h
  obtain ⟨p, q, hp, hq, e⟩ := h (1, 1) (by norm_num)
  have := (hex_eq_diff (1, 1)).2 ⟨p, q, hp, hq, e⟩
  obtain ⟨-, -, h3⟩ := this; norm_num [abs_le] at h3
