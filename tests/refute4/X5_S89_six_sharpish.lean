-- Refutation (Phase 04): z ≥ 6 Π' (Lemma S89) is NOT an equality-free bound in the opposite direction:
-- "κ (a + 1) ≤ 5" is false for all sizes ≥ 1 (κ (a + 1) ≥ 6), so the constant 6 is the minimum of κ (a + 1).
import EnzymeLoadingLean.BothG
theorem refute : ¬ ∃ a b c : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ b * (c + 2) * (a + 1) ≤ 5 := by
  rintro ⟨a, b, c, ha, hb, hc, h⟩
  have : (3 : ℝ) ≤ b * (c + 2) := by nlinarith
  nlinarith
