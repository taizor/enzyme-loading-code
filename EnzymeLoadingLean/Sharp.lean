/-
  Phase 45: **Theorem S54 (sharpness) and Theorem 25** for the cascade network.

  The amplitudes mg of SharpChain are X + Y p.  Eliminating p from the two conditions gives a quadratic in z = W + 1:
    tier i ≤ L-1:       β = Y + (n_L + 1) X,                  δ = X + Y          (forms Q_i),
    last tier, T odd:   β = Y + n_L X,                        δ = Y              (form Q_L),
    last tier, T even:  β = Y + n_L (n_{L-1} + 1) X + n_L,    β - δ = n_L n_{L-1} X - n_L Y  (main form),
    T even, K also on tier 1 of the chain:  β = Y + n_L X,    δ = Y              (additional form).
  These are the forms of Theorem 25, so every one of them is attained.
-/
import EnzymeLoadingLean.SharpChain
import EnzymeLoadingLean.H1S59

set_option Elab.async false

namespace EL.Sharp
open Finset EL EL.Path EL.Cascade EL.Network

/-! ### elimination of p -/

/-- z p < X + Y p and z < A + B p for some p > 0 -/
theorem elim (z X Y A B : ℝ) (hX : 0 < X) (hB : 0 < B) (h : Y < z → (z - Y) * (z - A) < B * X) :
    ∃ p, 0 < p ∧ z * p < X + Y * p ∧ z < A + B * p := by
  rcases le_or_gt z Y with hz | hz
  · refine ⟨|z - A| / B + 1, by positivity, ?_, ?_⟩
    · have : 0 < |z - A| / B + 1 := by positivity
      nlinarith
    · have e : B * (|z - A| / B + 1) = |z - A| + B := by field_simp
      rw [e]; have := le_abs_self (z - A); linarith
  · have hd : 0 < z - Y := by linarith
    have h0 : (z - A) / B < X / (z - Y) := by rw [div_lt_div_iff₀ hB hd]; linarith [h hz]
    have h1 : 0 < X / (z - Y) := div_pos hX hd
    obtain ⟨p, p1, p2⟩ := exists_between (max_lt h1 h0)
    have p3 := (le_max_left _ _).trans_lt p1
    have p4 := (le_max_right _ _).trans_lt p1
    refine ⟨p, p3, ?_, ?_⟩
    · have := (lt_div_iff₀ hd).1 p2; linarith
    · have := (div_lt_iff₀ hB).1 p4; linarith

/-- below the largest root the form is negative -/
theorem neg_of_lt (β δ W : ℝ) (hd : δ ≤ β) (hβ : 0 ≤ β) (hW : 0 < W) (h : W < Wstar β δ) : (W + 1) ^ 2 - β * (W + 1) - (β - δ) < 0 := by
  have hr := zstar_root β δ hd hβ
  unfold Wstar at h
  set z := zstar β δ
  have h1 : W + 1 < z := by linarith
  have h2 : 0 < z := by linarith
  have h3 : z * ((W + 1) ^ 2 - β * (W + 1) - (β - δ)) = (W + 1 - z) * (z * (W + 1) + (β - δ)) := by linear_combination (W + 1) * hr
  have h4 : 0 < z * (W + 1) + (β - δ) := by have := mul_pos h2 (by linarith : 0 < W + 1); linarith
  by_contra hc
  push Not at hc
  have := mul_nonneg h2.le hc
  rw [h3] at this
  nlinarith

/-! ### the amplitudes in closed form -/

section
variable (n : ℕ → ℝ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b]

/-- the chain from K, before the tier with both signs: mg + (p or 1) = (Π + d) + (Π - d) p -/
theorem pre (i : ℕ) (hb : ∀ t, 1 ≤ t → ¬ b t) (p : ℝ) (t : ℕ) (ht : t < i) :
    sg i si b t = -(-1) ^ t ∧ mg n i si b p 0 t + cs p (sg i si b t) = (Pi n (t + 1) + d n (t + 1)) + c n (t + 1) * p := by
  induction t with
  | zero =>
    have h : ¬ 0 = i := by omega
    simp [sg, mg, h, cs, c, Pi, d, prI_succ, prI_self]; norm_num; ring
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h : ¬ t + 1 = i := by omega
    have hs : sg i si b (t + 1) = -(-1) ^ (t + 1) := by
      rw [sg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h1, pow_succ]; ring
    refine ⟨hs, ?_⟩
    have e1 : Pi n (t + 1 + 1) = Pi n (t + 1) * (n (t + 1) + 1) := prI_succ n 0 (t + 1) (Nat.zero_le _)
    rw [hs, mg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h2, c_succ n (t + 1), e1]
    have e2 : mg n i si b p 0 t = (Pi n (t + 1) + d n (t + 1)) + c n (t + 1) * p - cs p (sg i si b t) := by linarith
    rw [e2, h1]
    have e3 : d n (t + 1 + 1) = (n (t + 1) + 1) * d n (t + 1) + (-1) ^ (t + 1) := rfl
    rw [e3, pow_succ]
    rcases neg_one_pow_eq_or ℝ t with h' | h' <;> rw [h'] <;> simp [cs] <;> norm_num <;> ring

/-- the amplitude on the tier with both signs -/
theorem at_root (i : ℕ) (hb : ∀ t, 1 ≤ t → ¬ b t) (p : ℝ) : sg i si b i = si ∧ mg n i si b p 0 i = n i * ((Pi n i + d n i) + c n i * p) := by
  cases i with
  | zero => simp [sg, mg, c, Pi, d, prI_self]
  | succ i =>
    obtain ⟨-, h⟩ := pre n si b (i + 1) hb p i (by omega)
    refine ⟨by simp [sg], ?_⟩
    rw [mg, ite_eq_left rfl, h]; ring

/-- above a tier a of the chain: the signs alternate and the amplitudes follow the Horner recursion -/
theorem post (i a : ℕ) (hb : ∀ t, a < t → ¬ b t) (p : ℝ) (t : ℕ) (ht : a ≤ t) : (∀ u, a < u → u ≤ t → u ≠ i) →
    sg i si b t = sg i si b a * (-1) ^ (t + a) ∧
      mg n i si b p 0 t = mg n i si b p 0 a * prI n (a + 1) (t + 1) + WSI n (fun j => n j * cs p (sg i si b a * (-1) ^ (j + 1 + a))) (a + 1) (t + 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    rw [prI_self, WSI_empty, ← two_mul, pow_mul]; simp
  | succ t ht ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (fun u h1 h2 => hi u h1 (by omega))
    have h : ¬ t + 1 = i := hi _ (by omega) le_rfl
    refine ⟨?_, ?_⟩
    · rw [sg, ite_eq_right h, ite_eq_right (hb _ (by omega)), h1, show t + 1 + a = (t + a) + 1 by ring, pow_succ]; ring
    · rw [mg, ite_eq_right h, ite_eq_right (hb _ (by omega)), prI_succ n _ _ (by omega), WSI_succ n _ _ _ (by omega)]
      have e : cs p (sg i si b t) = cs p (sg i si b a * (-1) ^ (t + 1 + 1 + a)) := by
        have e' : (-1 : ℝ) ^ (t + a + 2) = (-1) ^ (t + a) := by rw [pow_add]; norm_num
        rw [h1, show t + 1 + 1 + a = (t + a) + 2 by ring, e']
      rw [e, sub_zero]
      linear_combination (1 + n (t + 1)) * h2

/-- the step weights as X + Y p -/
theorem cs_split (L a : ℕ) (s : ℝ) (hs : s * (-1) ^ (L - 1 + a) = 1) (p : ℝ) (j : ℕ) :
    cs p (s * (-1) ^ (j + 1 + a)) = (if j % 2 = (L - 1) % 2 then 1 else 0) + p * (if j % 2 = (L - 1) % 2 then 0 else 1) := by
  have h2 : ((-1 : ℝ) ^ (L - 1 + a)) * (-1) ^ (L - 1 + a) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h3 : s = (-1) ^ (L - 1 + a) := by linear_combination (-1 : ℝ) ^ (L - 1 + a) * hs - s * h2
  have h4 : s * (-1) ^ (j + 1 + a) = (-1) ^ (L - 1 + j + 1) := by
    rw [h3, ← pow_add, show L - 1 + a + (j + 1 + a) = (L - 1 + j + 1) + 2 * a by ring, pow_add, pow_mul]; norm_num
  rw [h4]
  by_cases h : j % 2 = (L - 1) % 2
  · rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)]; simp [cs, h]
  · rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; simp [cs, h]

theorem WSI_split (L a : ℕ) (s : ℝ) (hs : s * (-1) ^ (L - 1 + a) = 1) (p : ℝ) (u v : ℕ) :
    WSI n (fun j => n j * cs p (s * (-1) ^ (j + 1 + a))) u v = WSI n (fun j => if j % 2 = (L - 1) % 2 then n j else 0) u v +
      p * WSI n (fun j => if j % 2 = (L - 1) % 2 then 0 else n j) u v := by
  rw [← WSI_smul, ← WSI_add]
  unfold WSI
  refine Finset.sum_congr rfl (fun j _ => ?_)
  beta_reduce
  rw [cs_split L a s hs]; split_ifs <;> ring

theorem WSI_tot (L u v : ℕ) (h : u ≤ v) : WSI n (fun j => if j % 2 = (L - 1) % 2 then n j else 0) u v +
      WSI n (fun j => if j % 2 = (L - 1) % 2 then 0 else n j) u v = prI n u v - 1 := by
  rw [← WSI_add, prI_telescope n u v h]
  have : (fun j => (if j % 2 = (L - 1) % 2 then n j else 0) + (if j % 2 = (L - 1) % 2 then 0 else n j)) = n := by
    ext j; split_ifs <;> ring
  rw [this]; ring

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
end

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

/-! ### the four constructions -/

section
variable (L : ℕ) (n : ℕ → ℕ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : 0 < W)

/-- a state with every loading < 1/W and the wrong sign -/
def Wrong (L : ℕ) (n : ℕ → ℕ) (W : ℝ) : Prop :=
  ∃ (k : Reaction (L + 1) n → ℝ) (x : Species (L + 1) n → ℝ), (net (L + 1) n).PosSteadyState k x ∧ x ∈ Om (L + 1) n W ∧
    (-1 : ℝ) ^ (net (L + 1) n).rank * er ((net (L + 1) n).jac k x) (net (L + 1) n).rank < 0

/-- the last step: M = mg (L-1), the enzyme above is positive or negative -/
theorem last_step (N : ℕ → ℝ) (i : ℕ) (si : ℝ) (b : ℕ → Prop) [DecidablePred b] (p : ℝ) (hL : 2 ≤ L) (hb : ¬ b L) :
    sg i si b L = (if L = i then si else -sg i si b (L - 1)) ∧
      mg N i si b p 0 L = (if L = i then 0 else mg N i si b p 0 (L - 1)) + N L * (mg N i si b p 0 (L - 1) + cs p (sg i si b (L - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  constructor
  · rw [sg, ite_eq_right hb]; rfl
  · rw [mg, ite_eq_right hb, sub_zero]; rfl

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the forms Q_i, i ≤ L - 1** -/
theorem wrong_mid (hL : 2 ≤ L) (i : ℕ) (hi : i < L) (h : W < Wstar (beta (fun u => (n u : ℝ)) L i) (delta (fun u => (n u : ℝ)) L i)) : Wrong L n W := by
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  let S1 := WSI N (fun j => if j % 2 = (L - 1) % 2 then N j else 0) (i + 1) L
  let S2 := WSI N (fun j => if j % 2 = (L - 1) % 2 then 0 else N j) (i + 1) L
  let R := prI N (i + 1) L
  let X := N i * (Pi N i + d N i) * R + S1
  let Y := N i * c N i * R + S2
  have hS1 : 0 ≤ S1 := WSI_nonneg N hN0 _ (fun j => by split_ifs <;> simp [hN0]) _ _
  have hS2 : 0 ≤ S2 := WSI_nonneg N hN0 _ (fun j => by split_ifs <;> simp [hN0]) _ _
  have hR : 0 < R := prI_pos N hN0 _ _
  have hPi : 0 < Pi N i := prI_pos N hN0 _ _
  have hd := d_nonneg N hN1 i
  have hc := (cd_bounds N hN1 i).1
  have hNi := hN1 i; have hNL := hN1 L
  have hX : 0 < X := by have : 0 < N i * (Pi N i + d N i) * R := by positivity
                        simp only [X]; linarith
  have hY : 0 ≤ Y := by have : 0 ≤ N i * c N i * R := by positivity
                        simp only [Y]; linarith
  have htot : S1 + S2 = R - 1 := WSI_tot N L (i + 1) L (by omega)
  have hbeta : beta N L i = Y + (N L + 1) * X := by
    have e1 : ∑ j ∈ Ico (i + 1) L, N j * (if j % 2 = (L - 1) % 2 then P N L (j + 1) else M N L j) = (N L + 1) * S1 + S2 := by
      simp only [S1, S2, WSI]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := (Finset.mem_Ico.1 hj).2
      rw [P_eq N L (j + 1) (by omega)]; unfold M; split_ifs <;> ring
    unfold beta
    rw [e1, P_eq N L (i + 1) (by omega)]
    show N i * (c N i * R * (N L + 2) + 2 * d N i * (R * (N L + 1))) + _ = _
    have : Pi N i = c N i + d N i := by unfold c; ring
    simp only [X, Y, this]; ring
  have hdelta : delta N L i = X + Y := by
    show (2 * N i * Pi N i + 1) * R - 1 = _
    have : Pi N i = c N i + d N i := by unfold c; ring
    simp only [X, Y, this]; linear_combination -htot
  have hq := neg_of_lt _ _ W (delta_le_beta N L hN1 i hi) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y ((1 + N L) * X) ((1 + N L) * Y + N L) hX (by positivity) (fun _ => by nlinarith)
  let si : ℝ := (-1) ^ (L - 1 + i)
  have hsi : si = 1 ∨ si = -1 := neg_one_pow_eq_or ℝ _
  have hb : ∀ t, 1 ≤ t → ¬ t = 0 := fun t h => by omega
  obtain ⟨r1, r2⟩ := at_root N si (fun t => t = 0) i hb p
  obtain ⟨q1, q2⟩ := post N si (fun t => t = 0) i i (fun t h => by omega) p (L - 1) (by omega) (fun u h1 h2 => by omega)
  have hss : si * (-1) ^ (L - 1 + i) = 1 := by simp only [si]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [r1, hss] at q1
  rw [r1, r2, show L - 1 + 1 = L by omega, WSI_split N L i si hss] at q2
  have q3 : mg N i si (fun t => t = 0) p 0 (L - 1) = X + Y * p := by rw [q2]; simp only [X, Y, S1, S2, R]; ring
  obtain ⟨l1, l2⟩ := last_step L N i si (fun t => t = 0) p hL (by omega)
  rw [ite_eq_right (show ¬ L = i by omega), q1] at l1
  rw [ite_eq_right (show ¬ L = i by omega), q1, q3] at l2
  refine chain_unsafe L hL n hn W p hW hp i hi.le si hsi (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ (L - 1) (by omega) q1 ?_
  · rw [l2]; simp only [cs]; norm_num; linarith
  · rw [q3]; exact p1

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the form Q_L for odd T** -/
theorem wrong_odd (hL : 2 ≤ L) (hpar : L % 2 = 0) (h : W < Wstar (betaLast (fun u => (n u : ℝ)) L) (deltaLast (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  obtain ⟨so, se⟩ := sum_odd_even N L
  rw [ite_eq_right (by omega)] at so; rw [ite_eq_left hpar] at se
  have hd := d_nonneg N hN1 L
  have hc := (cd_bounds N hN1 L).1
  have hNL := hN1 L
  let X := Pi N L + d N L
  let Y := c N L - 1
  have hPi : Pi N L = c N L + d N L := by unfold c; ring
  have hX : 0 < X := by simp only [X, hPi]; linarith
  have hY : 0 ≤ Y := by simp only [Y]; linarith
  have heL : eL N L = d N L := by
    rw [← sub_zero (d N L), ← so, wsO]; unfold eL
    rw [filtO, Finset.range_eq_Ico]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hbeta : betaLast N (m + 1) = Y + N (m + 1) * X := by
    unfold betaLast; rw [heL, show m + 1 - 1 = m from rfl, filtE, sumP N (m + 1) 0 2 m (by omega), P_eq N (m + 1) 1 (by omega)]
    rw [wsE, topE _ 0 m (by omega) (by omega), botE _ m (by omega)] at se
    simp only [X, Y, hPi]; linear_combination (N (m + 1) + 1) * se
  have hdelta : deltaLast N (m + 1) = Y := by
    show _ = c N (m + 1) - 1
    rw [← se, wsE, topE _ 0 m (by omega) (by omega), upE]; unfold deltaLast gL
    rw [show m + 1 - 1 = m from rfl, filtE, Finset.range_eq_Ico]
  have hq := neg_of_lt _ _ W (deltaLast_le_betaLast N (m + 1) hN1 hL) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 1) * X) (N (m + 1) * (Y + 1)) hX (by positivity) (fun _ => by nlinarith)
  obtain ⟨q1, q2⟩ := pre N (-1) (fun t => t = 0) (m + 1) (fun t h => by omega) p m (by omega)
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_neg] at q1
  rw [q1] at q2
  obtain ⟨l1, l2⟩ := last_step (m + 1) N (m + 1) (-1) (fun t => t = 0) p hL (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 1 - 1 = m from rfl, q1, q2] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at q2
  refine chain_unsafe (m + 1) hL n hn W p hW hp (m + 1) le_rfl (-1) (Or.inr rfl) (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ m (by omega) q1 ?_
  · rw [l2]; simp only [X, Y] at p2; linarith
  · simp only [X, Y] at p1; linarith

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the main form for even T** -/
theorem wrong_main (m : ℕ) (hL : L = m + 3) (hpar : m % 2 = 0) (h : W < Wstar (betaMain (fun u => (n u : ℝ)) L) (deltaMain (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  subst hL
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  obtain ⟨so, se⟩ := sum_odd_even N (m + 2)
  rw [ite_eq_right (by omega), sub_zero, wsO] at so; rw [ite_eq_left (by omega), wsE, topE _ 0 (m + 1) (by omega) (by omega)] at se
  obtain ⟨so', se'⟩ := sum_odd_even N (m + 1)
  rw [ite_eq_left (by omega), wsO, topO _ 0 m (by omega) hpar] at so'; rw [ite_eq_right (by omega), sub_zero, wsE] at se'
  have ev0 : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow (Nat.even_iff.2 hpar)
  have ev1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, ev0]; ring
  have ev2 : (-1 : ℝ) ^ (m + 2) = 1 := by rw [pow_succ, ev1]; ring
  have c2 : c N (m + 2) = (N (m + 1) + 1) * c N (m + 1) + 1 := by rw [c_succ, ev1]; ring
  have d2 : d N (m + 2) = (N (m + 1) + 1) * d N (m + 1) - 1 := by
    have : d N (m + 2) = (N (m + 1) + 1) * d N (m + 1) + (-1) ^ (m + 1) := rfl
    rw [this, ev1]; ring
  have c3 : c N (m + 3) = (N (m + 2) + 1) * c N (m + 2) - 1 := by rw [c_succ, ev2]
  have d3 : d N (m + 3) = (N (m + 2) + 1) * d N (m + 2) + 1 := by
    have : d N (m + 3) = (N (m + 2) + 1) * d N (m + 2) + (-1) ^ (m + 2) := rfl
    rw [this, ev2]
  have hPi : ∀ k, Pi N k = c N k + d N k := fun k => by unfold c; ring
  have hd := d_nonneg N hN1 (m + 2)
  have hc := (cd_bounds N hN1 (m + 2)).1
  have hNL := hN1 (m + 3); have hN' := hN1 (m + 2)
  have b1 : Ge N (m + 3) = c N (m + 2) - 1 := by unfold Ge; rw [filtE, Finset.range_eq_Ico]; exact se
  have b2 : EL.Path.e1 N (m + 3) = (N (m + 2) + 1) * d N (m + 2) := by
    unfold EL.Path.e1; rw [filtO, Finset.range_eq_Ico, ← so]; exact upE N 1 0 (m + 2)
  have b3 : g1 N (m + 3) = c N (m + 1) := by unfold g1; rw [filtE, Finset.range_eq_Ico]; exact se'
  have b4 : f1 N (m + 3) = d N (m + 1) := by
    have : f1 N (m + 3) = 1 + (d N (m + 1) - 1) := by unfold f1; rw [filtO, Finset.range_eq_Ico, ← so']; rfl
    rw [this]; ring
  let X := Pi N (m + 2) + d N (m + 2)
  let Y := c N (m + 2) - 1
  have hX : 0 < X := by simp only [X, hPi]; linarith
  have hY : 0 ≤ Y := by simp only [Y]; linarith
  have hbeta : betaMain N (m + 3) = Y + N (m + 3) * (N (m + 2) + 1) * X + N (m + 3) := by
    unfold betaMain hh; rw [b1, b2]
    show _ * (N (m + 3) * (N (m + 2) + 1) + 1) + N (m + 3) * (_ + N (m + 2) + 2) = _
    simp only [X, Y, hPi]; ring
  have hdelta : deltaMain N (m + 3) = Y + N (m + 3) * X + N (m + 3) + N (m + 3) * Y := by
    unfold deltaMain; rw [b3, b4]
    show (N (m + 1) + 1) * _ = _
    simp only [X, Y, hPi, c2, d2]; ring
  have hq := neg_of_lt _ _ W (deltaMain_le_betaMain m (Nat.even_iff.2 hpar) hN1) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 3) * ((N (m + 2) + 1) * X + 1)) (N (m + 3) * ((N (m + 2) + 1) * Y + N (m + 2))) hX (by positivity) (fun _ => by nlinarith)
  obtain ⟨q1, q2⟩ := pre N (-1) (fun t => t = 0) (m + 3) (fun t h => by omega) p (m + 1) (by omega)
  obtain ⟨r1, r2⟩ := pre N (-1) (fun t => t = 0) (m + 3) (fun t h => by omega) p (m + 2) (by omega)
  rw [ev1, neg_neg] at q1
  rw [ev2] at r1
  rw [q1] at q2
  obtain ⟨l1, l2⟩ := last_step (m + 3) N (m + 3) (-1) (fun t => t = 0) p (by omega) (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 3 - 1 = m + 2 from rfl, r2] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at q2
  refine chain_unsafe (m + 3) (by omega) n hn W p hW hp (m + 3) le_rfl (-1) (Or.inr rfl) (fun t => t = 0) rfl (fun t h => by omega) l1 ?_ (m + 1) (by omega) q1 ?_
  · rw [l2, show m + 2 + 1 = m + 3 from rfl, hPi, c3, d3]; simp only [X, Y, hPi] at p2; linarith
  · have q2' : mg N (m + 3) (-1) (fun t => t = 0) p 0 (m + 1) + p = Pi N (m + 2) + d N (m + 2) + c N (m + 2) * p := q2
    simp only [X, Y] at p1; linarith

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **the additional form for even T**: K is the enzyme of the chain on tier 1 as well -/
theorem wrong_extra (m : ℕ) (hL : L = m + 3) (hpar : m % 2 = 0) (h : W < Wstar (betaExtra (fun u => (n u : ℝ)) L) (deltaExtra (fun u => (n u : ℝ)) L)) : Wrong L n W := by
  subst hL
  set N : ℕ → ℝ := fun u => (n u : ℝ) with hN
  have hN1 : ∀ u, 1 ≤ N u := fun u => by simp only [hN]; exact_mod_cast hn u
  have hN0 : ∀ u, 0 ≤ N u := fun u => by linarith [hN1 u]
  let R := prI N 2 (m + 3)
  let S1 := ∑ j ∈ Ico 2 (m + 3), if j % 2 = 0 then N j * prI N (j + 1) (m + 3) else 0
  let S2 := ∑ j ∈ Ico 2 (m + 3), if j % 2 = 1 then N j * prI N (j + 1) (m + 3) else 0
  have hR : 0 < R := prI_pos N hN0 _ _
  have hpr : ∀ a b, 0 ≤ prI N a b := fun a b => (prI_pos N hN0 a b).le
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun j _ => by split_ifs; exacts [mul_nonneg (hN0 _) (hpr _ _), le_rfl])
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg (fun j _ => by split_ifs; exacts [mul_nonneg (hN0 _) (hpr _ _), le_rfl])
  have hS2' : S2 = (N (m + 2) + 1) * ∑ j ∈ Ico 3 (m + 2), if j % 2 = 1 then N j * prI N (j + 1) (m + 2) else 0 := by
    rw [← upE]; simp only [S2]; rw [topO _ 2 (m + 2) (by omega) (by omega), botO]
  have hS2'' : S2 = ∑ j ∈ Ico 3 (m + 2), if j % 2 = 1 then N j * prI N (j + 1) (m + 3) else 0 := by
    simp only [S2]; rw [topO _ 2 (m + 2) (by omega) (by omega), botO]
  have w1 : WSI N (fun j => if j % 2 = (m + 3 - 1) % 2 then N j else 0) 2 (m + 3) = S1 := by
    simp only [show (m + 3 - 1) % 2 = 0 by omega]; exact wsE N 2 (m + 3)
  have w2 : WSI N (fun j => if j % 2 = (m + 3 - 1) % 2 then 0 else N j) 2 (m + 3) = S2 := by
    simp only [show (m + 3 - 1) % 2 = 0 by omega]
    rw [show S2 = _ from (wsO N 2 (m + 3)).symm]
    congr 1; ext j; rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
  have htot : S1 + S2 = R - 1 := by rw [← w1, ← w2]; exact WSI_tot N (m + 3) 2 (m + 3) (by omega)
  have h0 := hN1 0; have h1 := hN1 1; have hNL := hN1 (m + 3)
  let X := (1 + N 1 * (N 0 + 2)) * R + S1
  let Y := N 0 * N 1 * R + S2
  have hX : 0 < X := by have : 0 < (1 + N 1 * (N 0 + 2)) * R := by positivity
                        simp only [X]; linarith
  have hY : 0 ≤ Y := by have : 0 ≤ N 0 * N 1 * R := by positivity
                        simp only [Y]; linarith
  have hbeta : betaExtra N (m + 3) = Y + N (m + 3) * X := by
    unfold betaExtra EL.Path.e2
    rw [filtE, filtO, P_eq N (m + 3) 2 (by omega), show m + 3 - 1 = m + 2 from rfl, sumP N (m + 3) 1 3 (m + 2) (by omega), ← hS2'']
    show N 0 * N 1 * (R * (N (m + 3) + 1)) + N (m + 3) * (2 * (N 1 * R + S1) + 1) + _ = _
    simp only [X, Y]; linear_combination (N (m + 3)) * htot
  have hdelta : deltaExtra N (m + 3) = Y := by
    unfold deltaExtra
    rw [filtO, show m + 3 - 1 = m + 2 from rfl]
    have e : R = prI N 2 (m + 2) * (N (m + 2) + 1) := prI_succ N 2 (m + 2) (by omega)
    simp only [Y]; rw [hS2', e]; ring
  have hq := neg_of_lt _ _ W (deltaExtra_le_betaExtra N (m + 3) hN1 (by omega)) (by rw [hbeta]; positivity) hW h
  rw [hbeta, hdelta] at hq
  obtain ⟨p, hp, p1, p2⟩ := elim (W + 1) X Y (N (m + 3) * X) (N (m + 3) * (Y + 1)) hX (by positivity) (fun _ => by nlinarith)
  have hs1 : sg (m + 3) (-1) (fun t => t ≤ 1) 1 = -1 := by simp [sg]
  have hm1 : mg N (m + 3) (-1) (fun t => t ≤ 1) p 0 1 = 1 + N 1 * (N 0 + 2) + N 0 * N 1 * p := by
    simp [mg, sg, cs]; norm_num; ring
  obtain ⟨q1, q2⟩ := post N (-1) (fun t => t ≤ 1) (m + 3) 1 (fun t h => by omega) p (m + 2) (by omega) (fun u h1 h2 => by omega)
  have hss : (-1 : ℝ) * (-1) ^ (m + 3 - 1 + 1) = 1 := by
    rw [show m + 3 - 1 + 1 = m + 3 from rfl, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; norm_num
  rw [hs1] at q1
  rw [show (-1 : ℝ) * (-1) ^ (m + 2 + 1) = 1 from hss] at q1
  rw [hs1, hm1, show m + 2 + 1 = m + 3 from rfl, WSI_split N (m + 3) 1 (-1) hss] at q2
  have q3 : mg N (m + 3) (-1) (fun t => t ≤ 1) p 0 (m + 2) = X + Y * p := by
    rw [q2, show (1 + 1 : ℕ) = 2 from rfl, w1, w2]; simp only [X, Y, R]; ring
  obtain ⟨l1, l2⟩ := last_step (m + 3) N (m + 3) (-1) (fun t => t ≤ 1) p (by omega) (by omega)
  rw [ite_eq_left rfl] at l1 l2
  rw [show m + 3 - 1 = m + 2 from rfl, q1, q3] at l2
  have e1 : cs p 1 = p := by simp [cs]
  rw [e1] at l2
  refine chain_unsafe (m + 3) (by omega) n hn W p hW hp (m + 3) le_rfl (-1) (Or.inr rfl) (fun t => t ≤ 1) (by norm_num) (fun t h => by omega) l1 ?_ (m + 2) (by omega) q1 ?_
  · rw [l2]; linarith
  · rw [q3]; exact p1

include hn hW in
set_option maxHeartbeats 1000000 in
/-- **below W\* the sign can be wrong** -/
theorem wrong_all (hL : 2 ≤ L) (h : W < Wst (L + 1) n) : Wrong L n W := by
  by_cases hT : Odd (L + 1)
  · rw [Wst_odd _ _ hT, Nat.add_sub_cancel] at h
    unfold WstarOdd at h
    by_contra hcon
    refine absurd h (not_lt.2 (EL.H1.WstarL_le _ _ W (fun f hf => ?_)))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact not_lt.1 (fun h' => hcon (wrong_odd L n hn W hW hL (by rw [Nat.odd_iff] at hT; omega) h'))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      exact not_lt.1 (fun h' => hcon (wrong_mid L n hn W hW hL i (by simpa using hi) h'))
  · rw [Wst_even _ _ hT, Nat.add_sub_cancel] at h
    unfold WstarEven at h
    rw [Nat.odd_iff] at hT
    by_contra hcon
    refine absurd h (not_lt.2 (EL.H1.WstarL_le _ _ W (fun f hf => ?_)))
    rcases List.mem_cons.1 hf with rfl | hf
    · exact not_lt.1 (fun h' => hcon (wrong_main L n hn W hW (L - 3) (by omega) (by omega) h'))
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact not_lt.1 (fun h' => hcon (wrong_extra L n hn W hW (L - 3) (by omega) (by omega) h'))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
        exact not_lt.1 (fun h' => hcon (wrong_mid L n hn W hW hL i (by simpa using hi) h'))
end

/-- **Theorem S54, written out**: for every λ > 1/W* some state with all loadings ≤ λ has the wrong sign -/
theorem S54_net (T : ℕ) (n : ℕ → ℕ) (hT : 3 ≤ T) (hn : ∀ u, 1 ≤ n u) (lam : ℝ) (hlam : 1 / Wst T n < lam) :
    ∃ (k : Reaction T n → ℝ) (x : Species T n → ℝ), (net T n).PosSteadyState k x ∧
      (∀ E ∈ enzymes T n, loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ lam) ∧
      (-1 : ℝ) ^ (net T n).rank * er ((net T n).jac k x) (net T n).rank < 0 := by
  obtain ⟨L, rfl⟩ : ∃ L, T = L + 1 := ⟨T - 1, by omega⟩
  have hW0 : 0 < Wst (L + 1) n := by
    have h1 := Wst_ge (L + 1) n hT hn 0 (by omega)
    have h2 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    linarith
  have hl : 0 < lam := (one_div_pos.2 hW0).trans hlam
  obtain ⟨W, w1, w2⟩ := exists_between ((one_div_lt hW0 hl).1 hlam)
  have hW : 0 < W := (one_div_pos.2 hl).trans w1
  obtain ⟨k, x, h1, h2, h3⟩ := wrong_all L n hn W hW (by omega) w2
  refine ⟨k, x, h1, fun E hE => ?_, h3⟩
  have a := h2.2 E hE
  have b : 0 ≤ ∑ s ∈ (univ.filter (fun c => enz c = E)).image .C, x s := Finset.sum_nonneg (fun s _ => (h2.1 s).le)
  unfold loading
  rw [div_le_iff₀ (h2.1 E)]
  have c1 : 1 < W * lam := by rw [div_lt_iff₀ hl] at w1; exact w1
  nlinarith [mul_le_mul_of_nonneg_left a.le hl.le, mul_le_mul_of_nonneg_right c1.le b]
end EL.Sharp

namespace EL.Cascade
open EL.Network
/-- **Theorem S54 for the cascade network** -/
theorem S54 : S54Statement cascade := fun T n hT hn lam hlam => EL.Sharp.S54_net T n hT hn lam hlam
/-- **Theorem 25 for the cascade network**: λ* = 1/W* -/
theorem Theorem25 : Theorem25Statement cascade := ⟨S151, S54⟩
end EL.Cascade
