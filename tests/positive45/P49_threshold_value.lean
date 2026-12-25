-- Positive (Phase 45): W* for three single-site cycles is 3 + √19 (β₀ = 8, δ₀ = 5; the other forms give less).
import EnzymeLoadingLean.Sharp
set_option linter.unusedSimpArgs false
open EL.Network EL.Path
theorem forms : beta (fun _ => 1) 2 0 = 8 ∧ delta (fun _ => 1) 2 0 = 5 ∧ beta (fun _ => 1) 2 1 = 7 ∧ delta (fun _ => 1) 2 1 = 4 ∧
    betaLast (fun _ => 1) 2 = 7 ∧ deltaLast (fun _ => 1) 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [beta, delta, betaLast, deltaLast, eL, gL, M, P, prI, Pi, c, d, Finset.sum_filter, Finset.sum_range_succ, Finset.prod_Ico_succ_top, Finset.sum_Ico_succ_top] <;> norm_num [Nat.odd_iff, Nat.even_iff]
  rfl
theorem positive : Wst 3 (fun _ => 1) = 3 + Real.sqrt 19 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := forms
  have h19 := Real.sq_sqrt (show (0 : ℝ) ≤ 19 by norm_num)
  have h0 := Real.sqrt_nonneg 19
  have w0 : Wstar 8 5 = 3 + Real.sqrt 19 := by
    unfold Wstar zstar
    rw [show (8 : ℝ) ^ 2 + 4 * 8 - 4 * 5 = 2 ^ 2 * 19 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have w1 : Wstar 7 4 ≤ 3 + Real.sqrt 19 := by
    unfold Wstar zstar
    rw [show (7 : ℝ) ^ 2 + 4 * 7 - 4 * 4 = 61 by norm_num]
    have : Real.sqrt 61 ≤ 1 + 2 * Real.sqrt 19 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  have w2 : Wstar 7 2 ≤ 3 + Real.sqrt 19 := by
    unfold Wstar zstar
    rw [show (7 : ℝ) ^ 2 + 4 * 7 - 4 * 2 = 69 by norm_num]
    have : Real.sqrt 69 ≤ 1 + 2 * Real.sqrt 19 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  have e : Wst 3 (fun _ => 1) = WstarOdd (fun _ => 1) 2 := by
    rw [Wst_odd _ _ (by decide)]; norm_num
  have hmem : (beta (fun _ => 1) 2 0, delta (fun _ => 1) 2 0) ∈ (Finset.range 2).toList.map (fun i => (beta (fun _ => 1) 2 i, delta (fun _ => 1) 2 i)) :=
    List.mem_map.2 ⟨0, by simp, rfl⟩
  have low := le_WstarL (betaLast (fun _ => 1) 2, deltaLast (fun _ => 1) 2) _ _ (List.mem_cons_of_mem _ hmem)
  simp only [a1, a2, w0] at low
  rw [e]; unfold WstarOdd
  refine le_antisymm (EL.H1.WstarL_le _ _ _ (fun f hf => ?_)) low
  rcases List.mem_cons.1 hf with rfl | hf
  · rw [a5, a6]; exact w2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have hi' : i < 2 := by simpa using hi
    interval_cases i
    · rw [a1, a2, w0]
    · rw [a3, a4]; exact w1
