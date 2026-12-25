/-
  Phase 44: Lemma S52 without global determinants, part 6: **the chain of tiers has only the zero solution**.

  Tier t (0 ≤ t ≤ L) has a 4 × 4 matrix A_t on (a_{t-1}, a_t, zK, zP).  The laws U_t (t < L) add row 1 of A_t and row 0 of
  A_{t+1}, U_L is row 1 of A_L, K and P add rows 2 and 3 over all tiers.  `vec` is the state vector of the transfer.  If the
  entry of state 0 is positive at every inner cut and the final entry is ≠ 0, then every solution of the law equations is 0.
  The proof eliminates one variable per tier (`transfer_schur`); no determinant larger than 4 × 4 occurs.
-/
import EnzymeLoadingLean.TierElim

set_option Elab.async false

namespace EL.Mn
open Finset EL EL.LGen

/-- the state vector after the tiers 0..t -/
noncomputable def vec (A : ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℕ → ℕ → ℝ
  | 0, so => ext 0 (mn (A 0)) 1 so
  | t + 1, so => ∑ s ∈ range 20, vec A L t s * ext (if t + 1 = L then 2 else 1) (mn (A (t + 1))) s so

/-- row i of A_t applied to (a_{t-1}, a_t, zK, zP) -/
def rowv (A : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ) (zK zP : ℝ) (t i : ℕ) : ℝ :=
  A t i 0 * a (t - 1) + A t i 1 * a t + A t i 2 * zK + A t i 3 * zP

theorem tr0_tab : ∀ so < 20, tr 0 1 so = [(1, 2 * ((inL.getD so (0, 0)).1 % 2) + 4 * ((inL.getD so (0, 0)).1 / 4),
    2 * ((inL.getD so (0, 0)).2 % 2) + 4 * ((inL.getD so (0, 0)).2 / 4))] := by decide +kernel
theorem tr2_19 : ∀ s < 20, tr 2 s 19 = tr 1 s 19 := by decide +kernel

/-- the first tier gives the minors of its 3 × 3 matrix -/
theorem vec_zero (A : ℕ → ℕ → ℝ) (so : ℕ) (hso : so < 20) : ext 0 (mn A) 1 so = mu (fun i j => A (up i) (up j)) so := by
  rw [ext, tr0_tab so hso, mu, inMasks_eq so hso]
  interval_cases so <;> simp [inL, mn, bitsOf, Nat.testBit, ldet, up, List.range_succ, List.eraseIdx]

theorem mu_zero (S : ℕ → ℕ → ℝ) : mu S 0 = 1 := by
  rw [mu, inMasks_eq 0 (by norm_num)]; simp [inL, mn, bitsOf, Nat.testBit, ldet]

theorem ldet4 (B : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) (h : mn B 15 15 ≠ 0)
    (hY : ∀ i < 4, B i 0 * Y 0 + B i 1 * Y 1 + B i 2 * Y 2 + B i 3 * Y 3 = 0) : Y 0 = 0 ∧ Y 1 = 0 ∧ Y 2 = 0 ∧ Y 3 = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => B i j
  have hd : M.det = mn B 15 15 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
    simp [M, Fin.succAbove, Fin.lt_def, mn, bitsOf, Nat.testBit, ldet, List.range_succ, List.eraseIdx]
    ring
  have := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hd]; exact h) (show M.mulVec (fun j => Y j) = 0 by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Pi.zero_apply]
    exact hY i i.2)
  exact ⟨congrFun this 0, congrFun this 1, congrFun this 2, congrFun this 3⟩

section
variable (A : ℕ → ℕ → ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L) (hd : ∀ t < L, 0 < vec A L t 0) (hD : vec A L L 19 ≠ 0)
  (a : ℕ → ℝ) (zK zP : ℝ)
  (hU : ∀ t < L, rowv A a zK zP t 1 + rowv A a zK zP (t + 1) 0 = 0) (hUL : rowv A a zK zP L 1 = 0)
  (hK : ∑ t ∈ range (L + 1), rowv A a zK zP t 2 = 0) (hP : ∑ t ∈ range (L + 1), rowv A a zK zP t 3 = 0)
  (h0 : ∀ i, A 0 i 0 = 0)
include hd hU h0

theorem chain_elim (t : ℕ) (ht : t < L) : ∃ S : ℕ → ℕ → ℝ, (∀ s < 20, vec A L t s = vec A L t 0 * mu S s) ∧
    rowv A a zK zP t 1 = S 0 0 * a t + S 0 2 * zK + S 0 3 * zP ∧
    ∑ u ∈ range (t + 1), rowv A a zK zP u 2 = S 2 0 * a t + S 2 2 * zK + S 2 3 * zP ∧
    ∑ u ∈ range (t + 1), rowv A a zK zP u 3 = S 3 0 * a t + S 3 2 * zK + S 3 3 * zP ∧
    (a t = 0 → zK = 0 → zP = 0 → ∀ u ≤ t, a u = 0) := by
  induction t with
  | zero =>
    refine ⟨fun i j => A 0 (up i) (up j), fun s hs => ?_, ?_, ?_, ?_, fun h _ _ u hu => by rw [Nat.le_zero.1 hu]; exact h⟩
    · simp only [vec]; rw [vec_zero _ s hs, vec_zero _ 0 (by norm_num), mu_zero, one_mul]
    · simp [rowv, h0, up]
    · simp [rowv, h0, up]
    · simp [rowv, h0, up]
  | succ t ih =>
    obtain ⟨S, h1, h2, h3, h4, h5⟩ := ih (by omega)
    set B := addS S (A (t + 1)) with hB
    have hv : ∀ so < 20, vec A L (t + 1) so = vec A L t 0 * mn B (outL.getD so (0, 0)).1 (outL.getD so (0, 0)).2 := by
      intro so hso
      simp only [vec]
      rw [ite_eq_right (by omega : ¬ t + 1 = L), hB, ← cut_sum S (A (t + 1)) so hso, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s hs => by rw [h1 s (Finset.mem_range.1 hs)]; ring)
    have hp : B 0 0 ≠ 0 := by
      have := hd (t + 1) ht
      rw [hv 0 (by norm_num)] at this
      have e : mn B (outL.getD 0 (0, 0)).1 (outL.getD 0 (0, 0)).2 = B 0 0 := by simp [outL, mn, bitsOf, Nat.testBit, ldet]
      rw [e] at this
      intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have hv0 : vec A L (t + 1) 0 = vec A L t 0 * B 0 0 := by
      rw [hv 0 (by norm_num), schur_minor B hp 0 (by norm_num), mu_zero, mul_one]
    have hu := hU t (by omega)
    -- the eliminated equation
    have b1 : ∀ i, i = 1 ∨ B i 0 = S i 0 + A (t + 1) i 0 ∧ B i 2 = S i 2 + A (t + 1) i 2 ∧ B i 3 = S i 3 + A (t + 1) i 3 := by
      intro i; by_cases h : i = 1
      · exact Or.inl h
      · right; simp [hB, addS, h]
    have b2 : ∀ i, B i 1 = A (t + 1) i 1 := fun i => by simp [hB, addS]
    have b3 : ∀ j, B 1 j = A (t + 1) 1 j := fun j => by simp [hB, addS]
    obtain ⟨c0, c2, c3⟩ := (b1 0).resolve_left (by norm_num)
    obtain ⟨d0, d2, d3⟩ := (b1 2).resolve_left (by norm_num)
    obtain ⟨e0, e2, e3⟩ := (b1 3).resolve_left (by norm_num)
    have heq : B 0 0 * a t + B 0 1 * a (t + 1) + B 0 2 * zK + B 0 3 * zP = 0 := by
      rw [c0, b2, c2, c3]; rw [h2] at hu; simp only [rowv, Nat.add_sub_cancel] at hu; linarith
    have hat : a t = -(B 0 1 * a (t + 1) + B 0 2 * zK + B 0 3 * zP) / B 0 0 := by field_simp; linarith
    refine ⟨schur B, fun so hso => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv so hso, schur_minor B hp so hso, hv0]; ring
    · simp only [rowv, Nat.add_sub_cancel, schur, up]
      rw [← b3 0, ← b3 1, ← b3 2, ← b3 3, hat]; simp; field_simp; ring
    · rw [Finset.sum_range_succ, h3]
      have : rowv A a zK zP (t + 1) 2 = (B 2 0 - S 2 0) * a t + B 2 1 * a (t + 1) + (B 2 2 - S 2 2) * zK + (B 2 3 - S 2 3) * zP := by
        simp only [rowv, Nat.add_sub_cancel]; rw [d0, d2, d3, b2]; ring
      rw [this, hat]; simp only [schur, up]; simp; field_simp; ring
    · rw [Finset.sum_range_succ, h4]
      have : rowv A a zK zP (t + 1) 3 = (B 3 0 - S 3 0) * a t + B 3 1 * a (t + 1) + (B 3 2 - S 3 2) * zK + (B 3 3 - S 3 3) * zP := by
        simp only [rowv, Nat.add_sub_cancel]; rw [e0, e2, e3, b2]; ring
      rw [this, hat]; simp only [schur, up]; simp; field_simp; ring
    · intro h k1 k2 u hu
      have hat0 : a t = 0 := by rw [hat, h, k1, k2]; simp
      rcases Nat.lt_or_ge u (t + 1) with h' | h'
      · exact h5 hat0 k1 k2 u (by omega)
      · rw [Nat.le_antisymm hu h']; exact h

include hL hD hUL hK hP
/-- **the law equations have only the zero solution** -/
theorem chain_inj : zK = 0 ∧ zP = 0 ∧ ∀ t ≤ L, a t = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := chain_elim A (l + 1) hd a zK zP hU h0 l (by omega)
  set B := addS S (A (l + 1)) with hB
  have hv : vec A (l + 1) (l + 1) 19 = vec A (l + 1) l 0 * mn B 15 15 := by
    simp only [vec]
    have : mn B 15 15 = mn B (outL.getD 19 (0, 0)).1 (outL.getD 19 (0, 0)).2 := by simp [outL]
    simp only [ite_true]
    rw [this, hB, ← cut_sum S (A (l + 1)) 19 (by norm_num), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs := Finset.mem_range.1 hs
    rw [h1 s hs, show ext 2 (mn (A (l + 1))) s 19 = ext 1 (mn (A (l + 1))) s 19 by unfold ext; rw [tr2_19 s hs]]; ring
  have hB0 : mn B 15 15 ≠ 0 := by intro h; rw [hv, h, mul_zero] at hD; exact hD rfl
  have hu := hU l (by omega)
  rw [Finset.sum_range_succ, h3] at hK
  rw [Finset.sum_range_succ, h4] at hP
  rw [h2] at hu
  simp only [rowv, Nat.add_sub_cancel] at hu hUL hK hP
  obtain ⟨y0, y1, y2, y3⟩ := ldet4 B (fun j => if j = 0 then a l else if j = 1 then a (l + 1) else if j = 2 then zK else zP) hB0 (by
    intro i hi
    interval_cases i <;> simp [hB, addS] <;> linarith)
  simp at y0 y1 y2 y3
  refine ⟨y2, y3, fun t ht => ?_⟩
  rcases Nat.lt_or_ge t (l + 1) with h | h
  · exact h5 y0 y2 y3 t (by omega)
  · rw [Nat.le_antisymm ht h]; exact y1
end

end EL.Mn
