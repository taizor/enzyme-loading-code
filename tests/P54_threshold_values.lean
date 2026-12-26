-- Positive: values that the paper states: 2 (single, single, shared phosphatase), 7 (dual, dual), 2 and 7 (shared kinase),
-- (1 + √13)/2 (both shared, two single cycles).
import EnzymeLoadingLean.TwoThresholds
open EL.Gen
theorem positive1 : W18 1 1 = 2 := by
  unfold W18 root
  rw [show ((1 : ℝ) - 1) * (1 + 2) = 0 by norm_num, show (0 : ℝ) ^ 2 + 4 * ((2 * 1 - 1) * (1 + 1)) = 8 by norm_num]
  have : Real.sqrt 8 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [max_eq_left] <;> linarith
theorem positive2 : W18 2 2 = 7 := by
  unfold W18 root
  rw [show ((2 : ℝ) - 1) * (2 + 2) = 4 by norm_num, show (4 : ℝ) ^ 2 + 4 * ((2 * 2 - 1) * (2 + 1)) = 52 by norm_num]
  have : Real.sqrt 52 ≤ 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [max_eq_left] <;> linarith
theorem positive3 : W21 1 1 = 2 ∧ W21 2 2 = 7 := by constructor <;> (unfold W21; norm_num)
theorem positive4 : W24 1 1 = (1 + Real.sqrt 13) / 2 := by
  unfold W24 root
  rw [show (1 : ℝ) * (1 + 2) - 2 = 1 by norm_num, show (1 : ℝ) ^ 2 + 4 * (2 * 1 * (1 + 1) - 1) = 13 by norm_num]
  have : 3 ≤ Real.sqrt 13 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [max_eq_right]; linarith
