/-
  **The four families of forms of Theorem 25 with two coefficients X, Y.**  Every form is z² - (Y + A) z + (Y A - B X), and the
  root condition W ≥ W* gives the inequalities `Forms` (`forms_of_ge`), which are all that the safe side uses.
-/
import EnzymeLoadingLean.Threshold

set_option Elab.async false

namespace EL.Env
open Finset EL.Path

section
variable (n : ℕ → ℝ) (l : ℕ)

/-- the coefficients of the form Q_r: S1, S2 are the sums over the tiers above r of the parity of l and of the other one -/
noncomputable def S1 (r : ℕ) : ℝ := WSI n (fun j => if j % 2 = l % 2 then n j else 0) (r + 1) (l + 1)
noncomputable def S2 (r : ℕ) : ℝ := WSI n (fun j => if j % 2 = l % 2 then 0 else n j) (r + 1) (l + 1)
noncomputable def Rr (r : ℕ) : ℝ := prI n (r + 1) (l + 1)
noncomputable def Xr (r : ℕ) : ℝ := n r * (Pi n r + d n r) * Rr n l r + S1 n l r
noncomputable def Yr (r : ℕ) : ℝ := n r * c n r * Rr n l r + S2 n l r

/-- what is used of the forms: ω is above the root of each -/
structure Forms (ω : ℝ) : Prop where
  mid : ∀ r ≤ l, Yr n l r + (n (l + 1) + 1) * Xr n l r ≤ ω ∧
    0 ≤ ω ^ 2 - (Yr n l r + (n (l + 1) + 1) * Xr n l r) * ω - n (l + 1) * Xr n l r
  last : (l + 1) % 2 = 0 → (c n (l + 1) - 1) + n (l + 1) * (Pi n (l + 1) + d n (l + 1)) ≤ ω ∧
    0 ≤ ω ^ 2 - ((c n (l + 1) - 1) + n (l + 1) * (Pi n (l + 1) + d n (l + 1))) * ω - n (l + 1) * (Pi n (l + 1) + d n (l + 1))
  main : (l + 1) % 2 = 1 → (c n l - 1) + n (l + 1) * ((n l + 1) * (Pi n l + d n l) + 1) ≤ ω ∧
    0 ≤ ω ^ 2 - ((c n l - 1) + n (l + 1) * ((n l + 1) * (Pi n l + d n l) + 1)) * ω - n (l + 1) * (n l * (Pi n l + d n l) - (c n l - 1))
  extra : (l + 1) % 2 = 1 → 0 ≤ ω ^ 2 - (Yr n l 1 + n (l + 1) * (Xr n l 1 + Rr n l 1)) * ω - n (l + 1) * (Xr n l 1 + Rr n l 1)

variable (hn : ∀ u, 1 ≤ n u)

include hn in
theorem S_facts (r : ℕ) (hr : r ≤ l) : 0 ≤ S1 n l r ∧ 0 ≤ S2 n l r ∧ S1 n l r + S2 n l r = Rr n l r - 1 ∧ 1 ≤ Rr n l r ∧ (r < l → 1 ≤ S1 n l r) := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  refine ⟨WSI_nonneg n h0 _ (fun j => by split_ifs <;> simp [h0]) _ _, WSI_nonneg n h0 _ (fun j => by split_ifs <;> simp [h0]) _ _, ?_, prI_ge_one n h0 _ _, fun h => ?_⟩
  · unfold S1 S2 Rr
    rw [← WSI_add, prI_telescope n _ _ (by omega)]
    have : (fun j => (if j % 2 = l % 2 then n j else 0) + (if j % 2 = l % 2 then 0 else n j)) = n := by ext j; split_ifs <;> ring
    rw [this]; ring
  · unfold S1; rw [WSI_succ n _ _ _ (by omega), ite_eq_left rfl]
    have := WSI_nonneg n h0 (fun j => if j % 2 = l % 2 then n j else 0) (fun j => by split_ifs <;> simp [h0]) (r + 1) l
    have := mul_nonneg (by linarith [h0 l] : 0 ≤ n l + 1) this
    linarith [hn l]

/-! ### parity sums -/

end

section
variable (n : ℕ → ℝ)
/-- the sums over the odd and the even tiers below k -/
theorem sum_odd_even (k : ℕ) : WSI n (fun j => if j % 2 = 1 then n j else 0) 0 k = d n k - (if k % 2 = 1 then 1 else 0) ∧
    WSI n (fun j => if j % 2 = 0 then n j else 0) 0 k = c n k - (if k % 2 = 0 then 1 else 0) := by
  induction k with
  | zero => simp [WSI_empty, d, c, Pi, prI_self]
  | succ k ih =>
    rw [WSI_succ n _ _ _ (Nat.zero_le _), WSI_succ n _ _ _ (Nat.zero_le _), ih.1, ih.2, c_succ]
    have e : d n (k + 1) = (n k + 1) * d n k + (-1) ^ k := rfl
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      rw [Even.neg_one_pow (Nat.even_iff.2 h)]; simp [h, h']; ring
    · have h' : (k + 1) % 2 = 0 := by omega
      rw [Odd.neg_one_pow (Nat.odd_iff.2 h)]; simp [h, h']; ring

/-! ### sums over the even or the odd tiers -/

theorem filtE (f : ℕ → ℝ) (I : Finset ℕ) : ∑ j ∈ I.filter Even, f j = ∑ j ∈ I, if j % 2 = 0 then f j else 0 := by
  rw [Finset.sum_filter]; simp only [Nat.even_iff]
theorem filtO (f : ℕ → ℝ) (I : Finset ℕ) : ∑ j ∈ I.filter Odd, f j = ∑ j ∈ I, if j % 2 = 1 then f j else 0 := by
  rw [Finset.sum_filter]; simp only [Nat.odd_iff]
/-- a last term with the wrong parity is 0 -/
theorem topE (f : ℕ → ℝ) (a m : ℕ) (h : a ≤ m) (hm : m % 2 = 1) :
    ∑ j ∈ Ico a (m + 1), (if j % 2 = 0 then f j else 0) = ∑ j ∈ Ico a m, if j % 2 = 0 then f j else 0 := by
  rw [Finset.sum_Ico_succ_top h, ite_eq_right (by omega), add_zero]
theorem topO (f : ℕ → ℝ) (a m : ℕ) (h : a ≤ m) (hm : m % 2 = 0) :
    ∑ j ∈ Ico a (m + 1), (if j % 2 = 1 then f j else 0) = ∑ j ∈ Ico a m, if j % 2 = 1 then f j else 0 := by
  rw [Finset.sum_Ico_succ_top h, ite_eq_right (by omega), add_zero]
theorem botE (f : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Ico 0 m, (if j % 2 = 0 then f j else 0) = f 0 + ∑ j ∈ Ico 2 m, if j % 2 = 0 then f j else 0 := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h; simp
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp
theorem botO (f : ℕ → ℝ) (m : ℕ) : ∑ j ∈ Ico 2 m, (if j % 2 = 1 then f j else 0) = ∑ j ∈ Ico 3 m, if j % 2 = 1 then f j else 0 := by
  rcases Nat.lt_or_ge 2 m with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h]; simp
  · rw [Finset.Ico_eq_empty_of_le h, Finset.Ico_eq_empty_of_le (by omega)]
/-- the weights of WSI outside -/
theorem wsE (n : ℕ → ℝ) (a b : ℕ) : WSI n (fun j => if j % 2 = 0 then n j else 0) a b = ∑ j ∈ Ico a b, if j % 2 = 0 then n j * prI n (j + 1) b else 0 := by
  unfold WSI; exact Finset.sum_congr rfl (fun j _ => by beta_reduce; split_ifs <;> ring)
theorem wsO (n : ℕ → ℝ) (a b : ℕ) : WSI n (fun j => if j % 2 = 1 then n j else 0) a b = ∑ j ∈ Ico a b, if j % 2 = 1 then n j * prI n (j + 1) b else 0 := by
  unfold WSI; exact Finset.sum_congr rfl (fun j _ => by beta_reduce; split_ifs <;> ring)
/-- one more tier above: a factor n_b + 1 -/
theorem upE (n : ℕ → ℝ) (r a b : ℕ) : ∑ j ∈ Ico a b, (if j % 2 = r then n j * prI n (j + 1) (b + 1) else 0) =
    (n b + 1) * ∑ j ∈ Ico a b, if j % 2 = r then n j * prI n (j + 1) b else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have := (Finset.mem_Ico.1 hj).2
  rw [prI_succ n (j + 1) b (by omega)]; split_ifs <;> ring
/-- P_{j+1} = (n_L + 1) pr(j+1, L-1) -/
theorem sumP (n : ℕ → ℝ) (L r a b : ℕ) (hb : b ≤ L) : ∑ j ∈ Ico a b, (if j % 2 = r then n j * P n L (j + 1) else 0) =
    (n L + 1) * ∑ j ∈ Ico a b, if j % 2 = r then n j * prI n (j + 1) L else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have := (Finset.mem_Ico.1 hj).2
  rw [P_eq n L (j + 1) (by omega)]; split_ifs <;> ring
end

/-! ### the four families -/

section
variable (n : ℕ → ℝ) (l : ℕ)

theorem mid_XY (r : ℕ) (hr : r ≤ l) : beta n (l + 1) r = Yr n l r + (n (l + 1) + 1) * Xr n l r ∧ delta n (l + 1) r = Xr n l r + Yr n l r := by
  have hPi : Pi n r = c n r + d n r := by unfold c; ring
  constructor
  · have e1 : ∑ j ∈ Ico (r + 1) (l + 1), n j * (if j % 2 = (l + 1 - 1) % 2 then P n (l + 1) (j + 1) else M n (l + 1) j) = (n (l + 1) + 1) * S1 n l r + S2 n l r := by
      simp only [S1, S2, WSI]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := (Finset.mem_Ico.1 hj).2
      rw [P_eq n (l + 1) (j + 1) (by omega), Nat.add_sub_cancel]; unfold M; split_ifs <;> ring
    unfold beta
    rw [e1, P_eq n (l + 1) (r + 1) (by omega)]
    unfold Xr Yr Rr M; rw [hPi]; ring
  · have htot : S1 n l r + S2 n l r = Rr n l r - 1 := by
      unfold S1 S2 Rr
      rw [← WSI_add, prI_telescope n _ _ (by omega)]
      have : (fun j => (if j % 2 = l % 2 then n j else 0) + (if j % 2 = l % 2 then 0 else n j)) = n := by ext j; split_ifs <;> ring
      rw [this]; ring
    show (2 * n r * Pi n r + 1) * Rr n l r - 1 = _
    unfold Xr Yr; rw [hPi]; linear_combination -htot

theorem last_XY (hl : 1 ≤ l) (par : (l + 1) % 2 = 0) :
    betaLast n (l + 1) = (c n (l + 1) - 1) + n (l + 1) * (Pi n (l + 1) + d n (l + 1)) ∧ deltaLast n (l + 1) = c n (l + 1) - 1 := by
  obtain ⟨so, se⟩ := sum_odd_even n (l + 1)
  rw [ite_eq_right (by omega)] at so; rw [ite_eq_left par] at se
  have hPi : Pi n (l + 1) = c n (l + 1) + d n (l + 1) := by unfold c; ring
  have heL : eL n (l + 1) = d n (l + 1) := by
    rw [← sub_zero (d n (l + 1)), ← so, wsO]; unfold eL; rw [filtO, Finset.range_eq_Ico]
  constructor
  · unfold betaLast; rw [heL, show l + 1 - 1 = l from rfl, filtE, sumP n (l + 1) 0 2 l (by omega), P_eq n (l + 1) 1 (by omega)]
    rw [wsE, topE _ 0 l (by omega) (by omega), botE _ l (by omega)] at se
    rw [hPi]; linear_combination (n (l + 1) + 1) * se
  · rw [← se, wsE, topE _ 0 l (by omega) (by omega), upE]; unfold deltaLast gL
    rw [show l + 1 - 1 = l from rfl, filtE, Finset.range_eq_Ico]

theorem main_XY (hl : 1 ≤ l) (par : (l + 1) % 2 = 1) :
    betaMain n (l + 1) = (c n l - 1) + n (l + 1) * ((n l + 1) * (Pi n l + d n l) + 1) ∧
      betaMain n (l + 1) - deltaMain n (l + 1) = n (l + 1) * (n l * (Pi n l + d n l) - (c n l - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hpar : m % 2 = 0 := by omega
  obtain ⟨so, se⟩ := sum_odd_even n (m + 2)
  rw [ite_eq_right (by omega), sub_zero, wsO] at so; rw [ite_eq_left (by omega), wsE, topE _ 0 (m + 1) (by omega) (by omega)] at se
  obtain ⟨so', se'⟩ := sum_odd_even n (m + 1)
  rw [ite_eq_left (by omega), wsO, topO _ 0 m (by omega) hpar] at so'; rw [ite_eq_right (by omega), sub_zero, wsE] at se'
  have ev1 : (-1 : ℝ) ^ (m + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  have c2 : c n (m + 2) = (n (m + 1) + 1) * c n (m + 1) + 1 := by rw [c_succ, ev1]; ring
  have d2 : d n (m + 2) = (n (m + 1) + 1) * d n (m + 1) - 1 := by
    rw [show d n (m + 2) = (n (m + 1) + 1) * d n (m + 1) + (-1) ^ (m + 1) from rfl, ev1]; ring
  have hPi : Pi n (m + 2) = c n (m + 2) + d n (m + 2) := by unfold c; ring
  have b1 : Ge n (m + 3) = c n (m + 2) - 1 := by unfold Ge; rw [filtE, Finset.range_eq_Ico]; exact se
  have b2 : EL.Path.e1 n (m + 3) = (n (m + 2) + 1) * d n (m + 2) := by
    unfold EL.Path.e1; rw [filtO, Finset.range_eq_Ico, ← so]; exact upE n 1 0 (m + 2)
  have b3 : g1 n (m + 3) = c n (m + 1) := by unfold g1; rw [filtE, Finset.range_eq_Ico]; exact se'
  have b4 : f1 n (m + 3) = d n (m + 1) := by
    have : f1 n (m + 3) = 1 + (d n (m + 1) - 1) := by unfold f1; rw [filtO, Finset.range_eq_Ico, ← so']; rfl
    rw [this]; ring
  have hbeta : betaMain n (m + 3) = (c n (m + 2) - 1) + n (m + 3) * ((n (m + 2) + 1) * (Pi n (m + 2) + d n (m + 2)) + 1) := by
    unfold betaMain hh; rw [b1, b2]
    show _ * (n (m + 3) * (n (m + 2) + 1) + 1) + n (m + 3) * (_ + n (m + 2) + 2) = _
    rw [hPi]; ring
  refine ⟨hbeta, ?_⟩
  show betaMain n (m + 3) - deltaMain n (m + 3) = _
  rw [hbeta]; unfold deltaMain; rw [b3, b4]
  show _ - (n (m + 1) + 1) * _ = _
  rw [hPi, c2, d2]; ring

theorem extra_XY (hl : 1 ≤ l) (par : (l + 1) % 2 = 1) :
    betaExtra n (l + 1) = Yr n l 1 + n (l + 1) * (Xr n l 1 + Rr n l 1) ∧ deltaExtra n (l + 1) = Yr n l 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have w1 : S1 n (m + 2) 1 = ∑ j ∈ Ico 2 (m + 3), if j % 2 = 0 then n j * prI n (j + 1) (m + 3) else 0 := by
    unfold S1; simp only [show (m + 2) % 2 = 0 by omega]; exact wsE n 2 (m + 3)
  have w2 : S2 n (m + 2) 1 = ∑ j ∈ Ico 2 (m + 3), if j % 2 = 1 then n j * prI n (j + 1) (m + 3) else 0 := by
    rw [← wsO]; unfold S2; simp only [show (m + 2) % 2 = 0 by omega]
    congr 1; ext j; rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
  have w2' : S2 n (m + 2) 1 = (n (m + 2) + 1) * ∑ j ∈ Ico 3 (m + 2), if j % 2 = 1 then n j * prI n (j + 1) (m + 2) else 0 := by
    rw [← upE, w2, topO _ 2 (m + 2) (by omega) (by omega), botO]
  have w2'' : S2 n (m + 2) 1 = ∑ j ∈ Ico 3 (m + 2), if j % 2 = 1 then n j * prI n (j + 1) (m + 3) else 0 := by
    rw [w2, topO _ 2 (m + 2) (by omega) (by omega), botO]
  have htot : S1 n (m + 2) 1 + S2 n (m + 2) 1 = prI n 2 (m + 3) - 1 := by
    unfold S1 S2
    rw [← WSI_add, prI_telescope n 2 (m + 3) (by omega)]
    have : (fun j => (if j % 2 = (m + 2) % 2 then n j else 0) + (if j % 2 = (m + 2) % 2 then 0 else n j)) = n := by ext j; split_ifs <;> ring
    rw [this]; ring
  have p1 : Pi n 1 = n 0 + 1 := by simp [Pi, prI]
  have d1 : d n 1 = 1 := by simp [d]
  have c1 : c n 1 = n 0 := by unfold c; rw [p1, d1]; ring
  constructor
  · unfold betaExtra EL.Path.e2
    rw [filtE, filtO, P_eq n (m + 2 + 1) 2 (by omega), show m + 2 + 1 - 1 = m + 2 from rfl, sumP n (m + 2 + 1) 1 3 (m + 2) (by omega), ← w2'', ← w1]
    unfold Xr Yr; rw [p1, d1, c1, show Rr n (m + 2) 1 = prI n 2 (m + 3) from rfl]
    show n 0 * n 1 * (prI n 2 (m + 3) * (n (m + 3) + 1)) + n (m + 3) * (2 * (n 1 * prI n 2 (m + 3) + _) + 1) + (n (m + 3) + 1) * _ = _ + n (m + 3) * _
    linear_combination (n (m + 3)) * htot
  · unfold deltaExtra
    rw [filtO, show m + 2 + 1 - 1 = m + 2 from rfl]
    have e : prI n 2 (m + 3) = prI n 2 (m + 2) * (n (m + 2) + 1) := prI_succ n 2 (m + 2) (by omega)
    unfold Yr; rw [c1, show Rr n (m + 2) 1 = prI n 2 (m + 3) from rfl, w2', e]; ring

variable (hn : ∀ u, 1 ≤ n u)

include hn in
theorem XY_nonneg (r : ℕ) (hr : r ≤ l) : 0 < Xr n l r ∧ 0 ≤ Yr n l r := by
  obtain ⟨t1, t2, -, t4, -⟩ := S_facts n l hn r hr
  have hc := (cd_bounds n hn r).1; have hd := d_nonneg n hn r; have hnr := hn r
  have hPi : Pi n r = c n r + d n r := by unfold c; ring
  constructor
  · have : 0 < n r * (Pi n r + d n r) * Rr n l r := by rw [hPi]; positivity
    unfold Xr; linarith
  · have : 0 ≤ n r * c n r * Rr n l r := by positivity
    unfold Yr; linarith

/-- in every form δ ≤ β -/
theorem delta_le (hn : ∀ u, 1 ≤ n u) (hl : 1 ≤ l) : (∀ r ≤ l, delta n (l + 1) r ≤ beta n (l + 1) r) ∧
    ((l + 1) % 2 = 0 → deltaLast n (l + 1) ≤ betaLast n (l + 1)) ∧
    ((l + 1) % 2 = 1 → deltaMain n (l + 1) ≤ betaMain n (l + 1) ∧ deltaExtra n (l + 1) ≤ betaExtra n (l + 1)) := by
  have hm := hn (l + 1)
  have q : ∀ k, 0 ≤ n k * (Pi n k + d n k) - (c n k - 1) ∧ 0 < Pi n k + d n k := fun k => by
    have hc := (cd_bounds n hn k).1; have hd := d_nonneg n hn k
    have hPi : Pi n k = c n k + d n k := by unfold c; ring
    have : c n k + d n k + d n k ≤ n k * (c n k + d n k + d n k) := le_mul_of_one_le_left (by linarith) (hn k)
    rw [hPi]; constructor <;> linarith
  refine ⟨fun r hr => ?_, fun par => ?_, fun par => ⟨?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := mid_XY n l r hr
    have := mul_pos (by linarith : 0 < n (l + 1)) (XY_nonneg n l hn r hr).1
    rw [e1, e2]; linarith
  · obtain ⟨e1, e2⟩ := last_XY n l hl par
    have := mul_pos (by linarith : 0 < n (l + 1)) (q (l + 1)).2
    rw [e1, e2]; linarith
  · have := (main_XY n l hl par).2
    have := mul_nonneg (by linarith : 0 ≤ n (l + 1)) (q l).1
    linarith
  · obtain ⟨e1, e2⟩ := extra_XY n l hl par
    have := (S_facts n l hn 1 hl).2.2.2.1
    have := mul_pos (by linarith : 0 < n (l + 1)) (by linarith [(XY_nonneg n l hn 1 hl).1] : 0 < Xr n l 1 + Rr n l 1)
    rw [e1, e2]; linarith

/-- W ≥ the root of the form (β, δ) -/
theorem root_of_ge (β δ W : ℝ) (hd : δ ≤ β) (h : Wstar β δ ≤ W) : β ≤ W + 1 ∧ 0 ≤ (W + 1) ^ 2 - β * (W + 1) - (β - δ) := by
  refine ⟨z_ge_beta_of_ge β δ W hd h, ?_⟩
  have := Q_nonneg_of_ge β δ W h
  unfold Q at this; linarith

include hn in
/-- **W ≥ W\* gives the inequalities of the forms** -/
theorem forms_of_ge (hl : 1 ≤ l) (W : ℝ) (h : WstarT n (l + 2) ≤ W) : Forms n l (W + 1) := by
  obtain ⟨D1, D2, D3⟩ := delta_le n l hn hl
  have hmid : (∀ r ≤ l, Wstar (beta n (l + 1) r) (delta n (l + 1) r) ≤ W) → ∀ r ≤ l, Yr n l r + (n (l + 1) + 1) * Xr n l r ≤ W + 1 ∧
      0 ≤ (W + 1) ^ 2 - (Yr n l r + (n (l + 1) + 1) * Xr n l r) * (W + 1) - n (l + 1) * Xr n l r := fun g r hr => by
    obtain ⟨a, b⟩ := root_of_ge _ _ W (D1 r hr) (g r hr)
    obtain ⟨e1, e2⟩ := mid_XY n l r hr
    rw [e1] at a; rw [e1, e2] at b; exact ⟨a, by linarith⟩
  have memr : ∀ r ≤ l, (beta n (l + 1) r, delta n (l + 1) r) ∈ (range (l + 1)).toList.map (fun i => (beta n (l + 1) i, delta n (l + 1) i)) := fun r hr =>
    List.mem_map_of_mem (f := fun i => (beta n (l + 1) i, delta n (l + 1) i)) (by rw [Finset.mem_toList, mem_range]; omega)
  unfold WstarT at h; rw [show l + 2 - 1 = l + 1 from rfl] at h
  by_cases hT : Odd (l + 2)
  · rw [if_pos hT] at h; unfold WstarOdd at h
    rw [Nat.odd_iff] at hT
    have g := fun (f : ℝ × ℝ) hf => (le_WstarL _ _ f hf).trans h
    refine ⟨hmid (fun r hr => g (beta n (l + 1) r, delta n (l + 1) r) (List.mem_cons_of_mem _ (memr r hr))), fun par => ?_, fun par => by omega, fun par => by omega⟩
    obtain ⟨a, b⟩ := root_of_ge _ _ W (D2 par) (g (_, _) List.mem_cons_self)
    obtain ⟨e1, e2⟩ := last_XY n l hl par
    rw [e1] at a; rw [e1, e2] at b; exact ⟨a, by linarith⟩
  · rw [if_neg hT] at h; unfold WstarEven at h
    rw [Nat.odd_iff] at hT
    have g := fun (f : ℝ × ℝ) hf => (le_WstarL _ _ f hf).trans h
    refine ⟨hmid (fun r hr => g (beta n (l + 1) r, delta n (l + 1) r) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (memr r hr)))), fun par => by omega, fun par => ?_, fun par => ?_⟩
    · obtain ⟨a, b⟩ := root_of_ge _ _ W (D3 par).1 (g (_, _) List.mem_cons_self)
      obtain ⟨e1, e2⟩ := main_XY n l hl par
      rw [e2] at b; rw [e1] at a b; exact ⟨a, b⟩
    · obtain ⟨a, b⟩ := root_of_ge _ _ W (D3 par).2 (g (_, _) (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨e1, e2⟩ := extra_XY n l hl par
      rw [e1, e2] at b; linarith

include hn in
/-- W\* ≥ 2 n_0 - 1 -/
theorem WstarT_ge (hl : 1 ≤ l) : 2 * n 0 - 1 ≤ WstarT n (l + 2) := by
  have F := ((forms_of_ge n l hn hl _ le_rfl).mid 0 (Nat.zero_le _)).1
  obtain ⟨t1, -, -, t4, -⟩ := S_facts n l hn 0 (Nat.zero_le _)
  have hY := (XY_nonneg n l hn 0 (Nat.zero_le _)).2
  have e : n 0 ≤ Xr n l 0 := by
    unfold Xr; rw [show Pi n 0 = 1 by simp [Pi, prI_self], show d n 0 = 0 from rfl]
    have : n 0 ≤ n 0 * Rr n l 0 := le_mul_of_one_le_right (by linarith [hn 0]) t4
    linarith
  have := mul_nonneg (by linarith [hn (l + 1)] : 0 ≤ n (l + 1) - 1) (by linarith [hn 0] : 0 ≤ Xr n l 0)
  linarith
end
end EL.Env
