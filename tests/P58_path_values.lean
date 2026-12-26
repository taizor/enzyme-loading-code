-- Positive: values that the paper states: a shared phosphatase on four and five single cycles: 12 and 20; a kinase on every tier of two
-- single cycles: 2, as in Theorem 21; a kinase on the two ends of three single cycles: n (n + 1)² - 1 = 3.
import EnzymeLoadingLean.Statement
open EL.Gen Finset
theorem positive1 : W20 (fun _ => 1) 4 = 20 := by
  unfold W20; simp [sup'_insert, Finset.range_add_one, alt, pv, qp]; norm_num [Finset.sup'_insert]
theorem positive2 : W20 (fun _ => 1) 3 = 12 := by
  have h : root2 4 0 8 ≤ 12 := by
    unfold root2
    rw [show ((4 : ℝ) - 0) ^ 2 + 4 * 8 = 48 by norm_num]
    have : Real.sqrt 48 ≤ 19 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  unfold W20; simp [sup'_insert, Finset.range_add_one, alt, pv, qp, pr]; norm_num [Finset.sup'_insert]; exact h
theorem positive3 : W23 (fun _ => 1) 1 = 2 := by
  have h : rt 3 0 = 3 := by unfold rt; rw [show (3 : ℝ) ^ 2 - 4 * 0 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have k0 : KK (fun _ => 1) 1 0 = 2 := by simp [KK, Bp, pr, AA]; norm_num; rw [h]; norm_num
  have k1 : KK (fun _ => 1) 1 1 = 2 := by simp [KK, Bp, BB, pr, AA]; norm_num
  unfold W23; simp [Finset.range_add_one, k0, k1]
theorem positive4 : K22 (fun _ => 1) 0 2 1 = 3 := by
  unfold K22; rw [show (Icc 0 2).erase 1 = ({0, 2} : Finset ℕ) by decide]; norm_num
