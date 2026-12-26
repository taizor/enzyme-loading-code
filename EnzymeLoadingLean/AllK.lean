/-
  **Theorem 23 of the paper: a kinase K on every tier of a path of T = L + 1 ≥ 2 tiers**; every tier has its own phosphatase.
-/
import EnzymeLoadingLean.AllKSafe

set_option Elab.async false

namespace EL.Gen.AllK
open Finset

/-! ### the threshold -/

/-- B_t of the paper: B_0 = n_0, B_t = (n_t + 1) B_{t-1} + c_t n_t, c_t = 2 for odd t and 1 for even t -/
noncomputable def BB (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => n 0
  | t + 1 => (n (t + 1) + 1) * BB n t + if t % 2 = 0 then 2 * n (t + 1) else n (t + 1)
/-- B_{i-1}, with B_{-1} = 0 -/
noncomputable def Bp (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => BB n i
/-- ∏ (n_j + 1) over the k tiers after tier t (P_{t+1} of the paper for k = L - t) -/
noncomputable def pr (n : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, t => (n (t + 1) + 1) * pr n k (t + 1)
/-- A_t of the paper for k = L - t: the sum of n_j P_{j+1} over j > t with j ≡ L - 1 (mod 2) -/
noncomputable def AA (n : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => AA n k (t + 1) + if k % 2 = 1 then n (t + 1) * pr n k (t + 1) else 0
/-- the largest root of X² - b X + c -/
noncomputable def rt (b c : ℝ) : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
/-- K_i of the paper: for an even number of tiers (L odd) and even i the largest root of (W + 1)(W - n_i ((B_{i-1} + 1) P_{i+1} + 1) - A_i + 1) + n_i A_i,
otherwise n_i (B_{i-1} + 1 + [i odd]) P_{i+1} + A_i - 1 -/
noncomputable def KK (n : ℕ → ℝ) (L i : ℕ) : ℝ :=
  if L % 2 = 1 ∧ i % 2 = 0 then rt (n i * ((Bp n i + 1) * pr n (L - i) i + 1) + AA n (L - i) i) (n i * AA n (L - i) i) - 1
  else n i * (Bp n i + 1 + if i % 2 = 1 then 1 else 0) * pr n (L - i) i + AA n (L - i) i - 1
/-- **W\\* of Theorem 23** -/
noncomputable def W23 (n : ℕ → ℝ) (L : ℕ) : ℝ := (range (L + 1)).sup' ⟨0, by simp⟩ (KK n L)

theorem rt_ge (b c x : ℝ) (h : rt b c ≤ x) : 0 ≤ x ^ 2 - b * x + c := by
  unfold rt at h
  rcases le_or_gt 0 (b ^ 2 - 4 * c) with d | d
  · have h1 := Real.sq_sqrt d; have h2 := Real.sqrt_nonneg (b ^ 2 - 4 * c)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * x - b - Real.sqrt (b ^ 2 - 4 * c)) (by linarith : 0 ≤ 2 * x - b + Real.sqrt (b ^ 2 - 4 * c))]
  · nlinarith [sq_nonneg (2 * x - b)]
theorem rt_lt (b N A x : ℝ) (hN : 0 ≤ N) (hb : N + A ≤ b) (hx : N < x) (h : x < rt b (N * A)) : x ^ 2 - b * x + N * A < 0 := by
  unfold rt at h
  have h0 : (2 * N - b) ^ 2 ≤ b ^ 2 - 4 * (N * A) := by nlinarith [mul_nonneg hN (by linarith : 0 ≤ b - N - A)]
  have d : 0 ≤ b ^ 2 - 4 * (N * A) := (sq_nonneg _).trans h0
  have h1 := Real.sq_sqrt d
  have h3 := (abs_le.1 (Real.abs_le_sqrt h0)).1
  nlinarith [mul_pos (by linarith : 0 < b + Real.sqrt (b ^ 2 - 4 * (N * A)) - 2 * x) (by linarith : 0 < 2 * x - b + Real.sqrt (b ^ 2 - 4 * (N * A)))]

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

theorem pr_pos (k t : ℕ) : 1 ≤ pr n k t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => have := ih (t + 1); have := hn (t + 1); simp only [pr]; nlinarith
theorem AA_nonneg (k t : ℕ) : 0 ≤ AA n k t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih =>
    have := ih (t + 1); have := hn (t + 1); have := pr_pos n hn k (t + 1)
    simp only [AA]; split_ifs <;> positivity
theorem BB_ge (t : ℕ) : n t ≤ BB n t ∧ 1 ≤ BB n t ∧ (t % 2 = 1 → 2 ≤ BB n t) := by
  induction t with
  | zero => exact ⟨le_rfl, hn 0, fun h => by simp at h⟩
  | succ t ih =>
    have h := hn (t + 1); obtain ⟨-, h1, -⟩ := ih
    have h2 : n (t + 1) * 1 ≤ n (t + 1) * BB n t := mul_le_mul_of_nonneg_left h1 (by linarith)
    simp only [BB]; split_ifs <;> exact ⟨by linarith, by linarith, fun _ => by linarith⟩
theorem Bp_nonneg (i : ℕ) : 0 ≤ Bp n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => have := (BB_ge n hn i).2.1; simp only [Bp]; linarith

/-- **the targets** for W ≥ W* -/
theorem tgt_of_ge (L : ℕ) (hL : 1 ≤ L) (W : ℝ) (hW : W23 n L ≤ W) :
    (∃ q p M Q : ℕ → ℝ, Tgt n L (W + 1) q p M Q) ∧ ∀ t ≤ L, 2 * n t + 1 ≤ W + 1 := by
  have hK : ∀ i ≤ L, KK n L i ≤ W := fun i hi => (Finset.le_sup' (KK n L) (by simp; omega)).trans hW
  let Q : ℕ → ℝ := fun t => pr n (L - t) t
  let A : ℕ → ℝ := fun t => AA n (L - t) t
  let M : ℕ → ℝ := fun t => (W + 1 - A t) / Q t
  have Q1 : ∀ t, 1 ≤ Q t := fun t => pr_pos n hn _ _
  have A0 : ∀ t, 0 ≤ A t := fun t => AA_nonneg n hn _ _
  have QM : ∀ t, Q t * M t = W + 1 - A t := fun t => mul_div_cancel₀ _ (by linarith [Q1 t])
  have Qs : ∀ t < L, Q t = (n (t + 1) + 1) * Q (t + 1) := fun t ht => by
    simp only [Q]; rw [show L - t = L - (t + 1) + 1 by omega]; rfl
  have As : ∀ t < L, A t = A (t + 1) + if (L - (t + 1)) % 2 = 1 then n (t + 1) * Q (t + 1) else 0 := fun t ht => by
    simp only [A, Q]; rw [show L - t = L - (t + 1) + 1 by omega]; rfl
  have Ms : ∀ t < L, M (t + 1) = (n (t + 1) + 1) * M t + if (L - (t + 1)) % 2 = 1 then n (t + 1) else 0 := fun t ht => by
    have h := Q1 (t + 1)
    have h1 := QM t; have h2 := QM (t + 1); rw [Qs t ht, As t ht] at h1
    apply mul_left_cancel₀ (by linarith : Q (t + 1) ≠ 0)
    split_ifs at h1 ⊢ <;> linarith
  -- the linear forms
  have lin : ∀ i ≤ L, ¬ (L % 2 = 1 ∧ i % 2 = 0) → n i * (Bp n i + 1 + if i % 2 = 1 then 1 else 0) ≤ M i := fun i hi h => by
    have := hK i hi
    simp only [KK, h, ite_false] at this
    rw [le_div_iff₀ (by linarith [Q1 i])]; simp only [Q, A]; linarith
  -- the quadratic ones
  have qua : ∀ i ≤ L, L % 2 = 1 ∧ i % 2 = 0 → (W + 1) * (n i * (Bp n i + 1)) ≤ (W + 1 - n i) * M i := fun i hi h => by
    have h1 := hK i hi
    simp only [KK, h, and_self, ite_true] at h1
    have h2 := rt_ge _ _ (W + 1) (by linarith)
    simp only [M]; rw [mul_div_assoc', le_div_iff₀ (by linarith [Q1 i])]; simp only [Q, A]; nlinarith
  -- W + 1 is large
  have l1 := lin 1 hL (by omega)
  have B1 : ∀ t, 1 ≤ BB n t := fun t => (BB_ge n hn t).2.1
  have e1 : n 1 * (n 0 + 2) ≤ M 1 := by simp only [Bp, BB] at l1; norm_num at l1; linarith
  have hM1 : M 1 ≤ W + 1 := by have := QM 1; have := Q1 1; have := A0 1; nlinarith [mul_nonneg (by linarith [hn 1] : 0 ≤ n 1) (by linarith [hn 0] : 0 ≤ n 0 + 2)]
  have big0 : n 0 + 2 ≤ W + 1 := by nlinarith [hn 0, hn 1]
  have R0k : L % 2 = 1 → (W + 1) * n 0 ≤ (W + 1 - n 0) * M 0 := fun h => by have := qua 0 (Nat.zero_le _) ⟨h, rfl⟩; simpa [Bp] using this
  have R0 : n 0 ≤ M 0 := by
    rcases Nat.mod_two_eq_zero_or_one L with h | h
    · have := lin 0 (Nat.zero_le _) (by omega); simpa [Bp] using this
    · have := R0k h; have := hn 0; nlinarith
  -- the root at tier t + 1
  have key : ∀ t < L, (t % 2 = 0 → n (t + 1) * (BB n t + 2) ≤ M (t + 1)) ∧ (t % 2 = 1 → L % 2 = 0 → n (t + 1) * (BB n t + 1) ≤ M (t + 1)) ∧
      (t % 2 = 1 → L % 2 = 1 → (W + 1) * (n (t + 1) * (BB n t + 1)) ≤ (W + 1 - n (t + 1)) * M (t + 1)) := fun t ht => by
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · have := lin (t + 1) ht (by omega); rw [ite_eq_left (by omega)] at this; simp only [Bp] at this; linarith
    · have := lin (t + 1) ht (by omega); rw [ite_eq_right (by omega)] at this; simp only [Bp] at this; linarith
    · have := qua (t + 1) ht ⟨h', by omega⟩; simpa only [Bp] using this
  have M0 : ∀ t ≤ L, 0 ≤ M t := by
    intro t
    induction t with
    | zero => intro _; linarith [hn 0]
    | succ t ih => intro ht; rw [Ms t (by omega)]; have := ih (by omega); have := hn (t + 1); split_ifs <;> positivity
  have MW : ∀ t ≤ L, Q t * M t ≤ W + 1 := fun t _ => by have := QM t; have := A0 t; linarith
  have MW' : ∀ t ≤ L, M t ≤ W + 1 := fun t ht => (le_mul_of_one_le_left (M0 t ht) (Q1 t)).trans (MW t ht)
  -- the forms at t + 1 without the factor ω/(ω - n)
  have key' : ∀ t < L, t % 2 = 1 → n (t + 1) * (BB n t + 1) ≤ M (t + 1) := fun t ht h => by
    rcases Nat.mod_two_eq_zero_or_one L with h' | h'
    · exact (key t ht).2.1 h h'
    · have h1 := (key t ht).2.2 h h'; have h2 := M0 (t + 1) ht; have h3 := hn (t + 1); have h4 := B1 t
      have h5 : (W + 1) * (n (t + 1) * (BB n t + 1)) ≤ (W + 1) * M (t + 1) := h1.trans (mul_le_mul_of_nonneg_right (by linarith) h2)
      exact le_of_mul_le_mul_left h5 (by linarith [hn 0])
  let q : ℕ → ℝ := fun t => if t % 2 = 0 then BB n t else BB n t - 1
  let p : ℕ → ℝ := fun t => if t % 2 = 0 then BB n t - 1 else BB n t
  have Rf : ∀ t < L, n (t + 1) * (q t + 2) ≤ M (t + 1) := fun t ht => by
    simp only [q]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h]; exact (key t ht).1 h
    · rw [ite_eq_right (by omega)]; have := key' t ht h; linarith
  have q1 : ∀ t, 1 ≤ q t ∧ 0 ≤ p t := fun t => by
    obtain ⟨-, b1, b2⟩ := BB_ge n hn t
    simp only [q, p]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, ite_eq_left h]; exact ⟨b1, by linarith⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨by linarith [b2 h], by linarith⟩
  refine ⟨⟨q, p, M, Q, rfl, q1, fun t => ?_, fun t => ?_, fun t => ?_, Rf, fun t ht => ?_, fun t ht h => ?_, R0, R0k, fun t ht h => ?_, fun t ht h => ?_, ?_, Qs, MW⟩, fun t ht => ?_⟩
  · have h1 := B1 t; have h2 := hn (t + 1)
    simp only [q, BB]; rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]; linarith
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; linarith
  · have h1 := B1 t; have h2 := hn (t + 1)
    simp only [q, p, BB]; rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]; linarith
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  · have h1 := B1 t; have h2 := hn (t + 1)
    simp only [q, p, BB]; rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; linarith
  · have h2 := hn (t + 1)
    simp only [p]; rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h]; have := (key t ht).1 h; linarith
    · rw [ite_eq_right (by omega)]; exact key' t ht h
  · have h2 := hn (t + 1); have h1 := B1 t
    simp only [p]; rcases Nat.mod_two_eq_zero_or_one t with h' | h'
    · rw [ite_eq_left h', sub_add_cancel]
      have k1 := (key t ht).1 h'; have k2 := MW' (t + 1) ht
      have k3 : 0 ≤ n (t + 1) * BB n t := by positivity
      have k4 : (W + 1 - n (t + 1)) * (n (t + 1) * (BB n t + 2)) ≤ (W + 1 - n (t + 1)) * M (t + 1) := mul_le_mul_of_nonneg_left k1 (by linarith)
      have k5 : n (t + 1) * (n (t + 1) * (BB n t + 2)) ≤ n (t + 1) * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · rw [ite_eq_right (by omega)]; exact (key t ht).2.2 h' (by omega)
  · rw [Ms t ht, ite_eq_left (by omega)]
  · rw [Ms t ht, ite_eq_right (by omega), add_zero]
  · simp only [Q, Nat.sub_self]; rfl
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      have h0 := hn 0
      rcases Nat.mod_two_eq_zero_or_one L with h' | h'
      · have k := Qs 1 (by omega); have k1 := Q1 2; have k2 := hn 2; have k3 := MW 1 hL; have k4 := hn 1
        have k5 : 2 ≤ Q 1 := by rw [k]; nlinarith
        have k6 : n 0 + 2 ≤ M 1 := by nlinarith
        nlinarith
      · have k := Qs 0 hL; have k1 := Q1 1; have k2 := hn 1; have k3 := MW 0 (Nat.zero_le _)
        have k5 : 2 ≤ Q 0 := by rw [k]; nlinarith
        have k6 : 2 * M 0 ≤ W + 1 := by nlinarith
        have k7 := R0k h'
        have k8 : (W + 1) * (2 * n 0) ≤ (W + 1) * (W + 1 - n 0) := by nlinarith
        have := le_of_mul_le_mul_left k8 (by linarith); linarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have k1 := Rf s ht; have k2 := (q1 s).1; have k3 := hn (s + 1); have k4 := MW' (s + 1) ht
      nlinarith
end

/-! ### the unsafe side: values that can be reached -/

/-- tiers 0 .. t with the values h of the top forms and e of the phosphatases; every tier is explained by the tier before (U), tier 0 by K,
or has both signs; from the tier i of both signs on, (U) only.  K acts on tier 0 and on the tiers in S -/
structure Run (n : ℕ → ℕ) (S : ℕ → Prop) (ω : ℝ) (t : ℕ) (r : Prop) (x : ℝ) (l h e : ℕ → ℝ) : Prop where
  top : h t = x
  s : ∀ u ≤ t, (h u + ω * e u) * e u < 0
  w0 : |h 0 - l 0| < n 0 * |1 - e 0|
  w : ∀ u < t, (S (u + 1) ∧ |h (u + 1) - l (u + 1)| < n (u + 1) * |h u - 1|) ∨ |h (u + 1) - l (u + 1)| < n (u + 1) * |h u - e (u + 1)|
  c0 : (l 0 + 1) * h 0 < 0 ∨ (r ∧ l 0 * h 0 < 0)
  c : ∀ u < t, (l (u + 1) + h u) * h (u + 1) < 0 ∨ (r ∧ l (u + 1) * h (u + 1) < 0)
  m : r → ∃ i ≤ t, l i * h i < 0 ∧ ∀ u < t, i ≤ u → (l (u + 1) + h u) * h (u + 1) < 0

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) {S : ℕ → Prop} {ω : ℝ} {t : ℕ} {r : Prop}

theorem Run.next {x : ℝ} {l h e : ℕ → ℝ} (H : Run n S ω t r x l h e) (r' : Prop) (y l' e' : ℝ)
    (hw : (S (t + 1) ∧ |y - l'| < n (t + 1) * |x - 1|) ∨ |y - l'| < n (t + 1) * |x - e'|) (hs : (y + ω * e') * e' < 0) (hr : r → r')
    (hc : (l' + x) * y < 0 ∨ (r' ∧ l' * y < 0)) (hm : r' → (r ∧ (l' + x) * y < 0) ∨ l' * y < 0) :
    Run n S ω (t + 1) r' y (Function.update l (t + 1) l') (Function.update h (t + 1) y) (Function.update e (t + 1) e') := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, u ≤ t → Function.update f (t + 1) z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f (t + 1) z (t + 1) = z := fun f z => Function.update_self _ _ _
  refine ⟨g' _ _, fun u hu => ?_, by rw [g _ _ 0 (by omega), g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.w0, fun u hu => ?_, ?_, fun u hu => ?_, fun h1 => ?_⟩
  · rcases Nat.lt_or_eq_of_le hu with h2 | rfl
    · rw [g _ _ u (by omega), g _ _ u (by omega)]; exact H.s u (by omega)
    · rw [g', g']; exact hs
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact H.w u h2
    · rw [g', g', g', g _ _ u le_rfl, H.top]; exact hw
  · rw [g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.c0.imp id (fun h => ⟨hr h.1, h.2⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact (H.c u h2).imp id (fun h => ⟨hr h.1, h.2⟩)
    · rw [g', g', g _ _ u le_rfl, H.top]; exact hc
  · rcases hm h1 with ⟨h2, h3⟩ | h3
    · obtain ⟨i, hi, h4, h5⟩ := H.m h2
      refine ⟨i, by omega, by rw [g _ _ i hi, g _ _ i hi]; exact h4, fun u hu hiu => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h6 | rfl
      · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact h5 u h6 hiu
      · rw [g', g', g _ _ u le_rfl, H.top]; exact h3
    · exact ⟨t + 1, le_rfl, by rw [g', g']; exact h3, fun u hu hiu => by omega⟩

/-- the sizes of the negative (b = true) or positive top form that can be reached come above every number below q -/
def Reach (S : ℕ → Prop) (ω : ℝ) (t : ℕ) (r : Prop) (b : Bool) (q : ℝ) : Prop := ∀ y < q, ∃ x, y < x ∧ ∃ l h e, Run n S ω t r (if b then -x else x) l h e

/-- one step; π: the pivot, D: the width, as functions of the old size x; the new size M may be any number between π and π + D -/
theorem Reach.step {b : Bool} {q : ℝ} (H : Reach n S ω t r b q) (r' : Prop) (b' : Bool) (q' : ℝ) (hq : 0 < q) (hr : r → r') (D π : ℝ → ℝ) (hπ : ∀ x, 0 < x → 0 ≤ π x)
    (hD : ∀ x, 0 < x → ∀ M, π x < M → M < π x + D x → ∃ e D', M < π x + D' ∧ ((if b' then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - 1|) ∨ D' = n (t + 1) * |(if b then -x else x) - e|))
    (hD0 : ∀ x, 0 < x → 0 < D x) (hDc : ∀ y < q', ∃ y0 < q, ∀ x, y0 < x → 0 < x → y < π x + D x)
    (hc : ∀ x, 0 < x → ∀ l' : ℝ, (l' + (if b' then π x else -π x)) * (if b' then -1 else 1) < 0 →
      ((l' + (if b then -x else x)) * (if b' then -1 else 1) < 0 ∨ (r' ∧ l' * (if b' then -1 else 1) < 0)) ∧
      (r' → (r ∧ (l' + (if b then -x else x)) * (if b' then -1 else 1) < 0) ∨ l' * (if b' then -1 else 1) < 0)) :
    Reach n S ω (t + 1) r' b' q' := by
  intro y hy
  obtain ⟨y0, hy0, h1⟩ := hDc y hy
  obtain ⟨x, hx, l, h, e, hR⟩ := H (max y0 0) (max_lt hy0 hq)
  have x0 : 0 < x := (le_max_right _ _).trans_lt hx
  have h2 := h1 x ((le_max_left _ _).trans_lt hx) x0
  have h3 := hD0 x x0; have h4 := hπ x x0
  obtain ⟨M, m1, m2⟩ := exists_between (max_lt h2 (show π x < π x + D x by linarith))
  have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
  have mpos : 0 < M := by linarith
  obtain ⟨e', D', d1, d2, d3⟩ := hD x x0 M m4 m2
  let c := (M - D' + π x) / 2
  have c1 : c < π x := by simp only [c]; linarith
  have c2 : M - D' < c := by simp only [c]; linarith
  refine ⟨M, m3, ?_⟩
  cases b' with
  | true =>
    simp only [ite_true] at hc d2 ⊢
    have h5 := hc x x0 (-c) (by nlinarith)
    have k : ∀ z : ℝ, z * -1 < 0 → z * -M < 0 := fun z hz => by nlinarith
    have a : |-M - -c| < D' := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_, _, _, hR.next n r' (-M) (-c) e' (d3.imp (fun h => ⟨h.1, a.trans_eq h.2⟩) a.trans_eq) d2 hr (h5.1.imp (k _) (fun h => ⟨h.1, k _ h.2⟩)) (fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _))⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hc d2 ⊢
    have h5 := hc x x0 c (by nlinarith)
    have k : ∀ z : ℝ, z * 1 < 0 → z * M < 0 := fun z hz => by nlinarith
    have a : |M - c| < D' := by rw [abs_lt]; constructor <;> linarith
    exact ⟨_, _, _, hR.next n r' M c e' (d3.imp (fun h => ⟨h.1, a.trans_eq h.2⟩) a.trans_eq) d2 hr (h5.1.imp (k _) (fun h => ⟨h.1, k _ h.2⟩)) (fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _))⟩

/-- a small phosphatase of the right sign -/
theorem small_ph (hω : 0 < ω) (M d : ℝ) (hM : 0 < M) (hd : 0 < d) : ∃ y, 0 < y ∧ y < d ∧ ∀ b : Bool, ((if b then -M else M) + ω * (if b then y else -y)) * (if b then y else -y) < 0 := by
  obtain ⟨y, y0, y1⟩ := exists_between (lt_min hd (div_pos hM hω))
  have y2 := y1.trans_le (min_le_right _ _); rw [lt_div_iff₀ hω] at y2
  refine ⟨y, y0, y1.trans_le (min_le_left _ _), fun b => ?_⟩
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> nlinarith

include hn in
/-- negative → positive, or through a tier of both signs -/
theorem Reach.fromN (hS : S (t + 1)) (hω : 0 < ω) {q : ℝ} (H : Reach n S ω t r true q) (hq : 0 < q) :
    Reach n S ω (t + 1) r false ((n (t + 1) + 1) * q + n (t + 1)) ∧ ∀ b', Reach n S ω (t + 1) True b' (n (t + 1) * (q + 1)) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hD0 : ∀ x : ℝ, 0 < x → 0 < (n (t + 1) : ℝ) * (x + 1) := fun x hx => mul_pos (by linarith) (by linarith)
  have hD : ∀ (b' : Bool) (π : ℝ → ℝ), (∀ x, 0 < x → 0 ≤ π x) → ∀ x, 0 < x → ∀ M, π x < M → M < π x + n (t + 1) * (x + 1) → ∃ e D' : ℝ, M < π x + D' ∧ ((if b' then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if true then -x else x) - 1|) ∨ D' = n (t + 1) * |(if true then -x else x) - e|) := fun b' π hπ x hx M h1 h2 => by
    obtain ⟨y, -, -, h⟩ := small_ph hω M 1 (by linarith [hπ x hx]) one_pos
    refine ⟨_, _, h2, h b', Or.inl ⟨hS, ?_⟩⟩
    simp only [ite_true]; rw [abs_of_neg (by linarith)]; ring
  refine ⟨?_, fun b' => ?_⟩
  · refine H.step n r false _ hq id (fun x => n (t + 1) * (x + 1)) (fun x => x) (fun x hx => hx.le) (hD _ _ fun x hx => hx.le) hD0 (fun y hy => ⟨(y - n (t + 1)) / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false] at hl ⊢; exact ⟨Or.inl hl, fun h => Or.inl ⟨h, hl⟩⟩
  · refine H.step n True b' _ hq (fun _ => trivial) (fun x => n (t + 1) * (x + 1)) (fun _ => 0) (fun _ _ => le_rfl) (hD _ _ fun _ _ => le_rfl) hD0 (fun y hy => ⟨y / n (t + 1) - 1, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if b' then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr ⟨trivial, this⟩, fun _ => Or.inr this⟩

include hn in
/-- the steps that do not use K: the sign changes, or the tier has both signs; there the phosphatase adds the factor ω / (ω - n) if the sign stays
(every size is reached if ω ≤ n) -/
theorem Reach.flip (hω0 : 0 < ω) (b : Bool) {q : ℝ} (H : Reach n S ω t r b q) (hq : 0 < q) :
    Reach n S ω (t + 1) r (!b) ((n (t + 1) + 1) * q) ∧ Reach n S ω (t + 1) True (!b) (n (t + 1) * q) ∧
    ∀ q' : ℝ, 0 < q' → (ω - n (t + 1)) * q' ≤ ω * (n (t + 1) * q) → Reach n S ω (t + 1) True b q' := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hD0 : ∀ x : ℝ, 0 < x → 0 < (n (t + 1) : ℝ) * x := fun x hx => mul_pos (by linarith) hx
  have hD : ∀ (π : ℝ → ℝ), (∀ x, 0 < x → 0 ≤ π x) → ∀ x, 0 < x → ∀ M, π x < M → M < π x + n (t + 1) * x → ∃ e D' : ℝ, M < π x + D' ∧ ((if (!b) then -M else M) + ω * e) * e < 0 ∧
      ((S (t + 1) ∧ D' = n (t + 1) * |(if b then -x else x) - 1|) ∨ D' = n (t + 1) * |(if b then -x else x) - e|) := fun π hπ x hx M h1 h2 => by
    obtain ⟨y, y0, y1, h⟩ := small_ph hω0 M ((π x + n (t + 1) * x - M) / n (t + 1)) (by linarith [hπ x hx]) (div_pos (by linarith) (by linarith))
    rw [lt_div_iff₀ (by linarith)] at y1
    have yx : y < x := by by_contra hc; push Not at hc; nlinarith
    refine ⟨_, n (t + 1) * (x - y), by linarith, h (!b), Or.inr ?_⟩
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    · rw [abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]; ring
  refine ⟨?_, ?_, fun q' hq' hle => ?_⟩
  · refine H.step n r (!b) _ hq id (fun x => n (t + 1) * x) (fun x => x) (fun x hx => hx.le) (hD _ fun x hx => hx.le) hD0 (fun y hy => ⟨y / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · have : (l' + (if b then -x else x)) * (if (!b) then -1 else 1) < 0 := by cases b <;> simpa using hl
      exact ⟨Or.inl this, fun h => Or.inl ⟨h, this⟩⟩
  · refine H.step n True (!b) _ hq (fun _ => trivial) (fun x => n (t + 1) * x) (fun _ => 0) (fun _ _ => le_rfl) (hD _ fun _ _ => le_rfl) hD0 (fun y hy => ⟨y / n (t + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if (!b) then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr ⟨trivial, this⟩, fun _ => Or.inr this⟩
  · refine H.step n True b _ hq (fun _ => trivial) (fun x => q' * x / q) (fun _ => 0) (fun _ _ => le_rfl) (fun x hx M h1 h2 => ?_)
      (fun x hx => div_pos (mul_pos hq' hx) hq) (fun y hy => ⟨y * q / q', ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [zero_add, lt_div_iff₀ hq] at h2
      have h2' : M * (ω - n (t + 1)) < ω * (n (t + 1) * x) := by
        rcases le_or_gt ω (n (t + 1)) with h | h
        · have : 0 < ω * (n (t + 1) * x) := mul_pos hω0 (hD0 x hx)
          have : M * (ω - n (t + 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
          linarith
        · have k1 := mul_lt_mul_of_pos_right h2 (by linarith : 0 < ω - n (t + 1))
          have k2 := mul_le_mul_of_nonneg_right hle hx.le
          exact lt_of_mul_lt_mul_right (by linarith : M * (ω - n (t + 1)) * q < ω * (n (t + 1) * x) * q) hq.le
      have h3 : max 0 (M / n (t + 1) - x) < M / ω := max_lt (div_pos h1 hω0) (by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith), ← sub_pos]
        have : (M / ω + x) * n (t + 1) - M = (ω * (n (t + 1) * x) - M * (ω - n (t + 1))) / ω := by field_simp; ring
        rw [this]; exact div_pos (by linarith) hω0)
      obtain ⟨y, y1, y2⟩ := exists_between h3
      have y3 := (le_max_left _ _).trans_lt y1; have y4 := (le_max_right _ _).trans_lt y1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at y4; rw [lt_div_iff₀ hω0] at y2
      refine ⟨if b then y else -y, n (t + 1) * (x + y), by linarith, ?_, Or.inr ?_⟩ <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · nlinarith
      · nlinarith
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    · rw [div_lt_iff₀ hq']; nlinarith
    · rw [div_lt_iff₀ hq'] at hx; rw [zero_add, lt_div_iff₀ hq]; linarith
    · have : l' * (if b then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr ⟨trivial, this⟩, fun _ => Or.inr this⟩

include hn in
/-- positive → negative, or through a tier of both signs, where the phosphatase adds the factor ω / (ω - n) for the positive sign -/
theorem Reach.fromP (hω0 : 0 < ω) {q : ℝ} (H : Reach n S ω t r false q) (hq : 0 < q) :
    Reach n S ω (t + 1) r true ((n (t + 1) + 1) * q) ∧ Reach n S ω (t + 1) True true (n (t + 1) * q) ∧
    ((n (t + 1) : ℝ) < ω → Reach n S ω (t + 1) True false (ω * (n (t + 1) * q) / (ω - n (t + 1)))) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  obtain ⟨h1, h2, h3⟩ := H.flip n hn hω0 false hq
  refine ⟨h1, h2, fun hω => ?_⟩
  have hd : 0 < ω - n (t + 1) := by linarith
  exact h3 _ (by positivity) (by rw [mul_div_cancel₀ _ hd.ne'])

include hn in
/-- tier 0 -/
theorem reach0 (hω0 : 0 < ω) : Reach n S ω 0 False true (1 + n 0) ∧ Reach n S ω 0 True true (n 0) ∧ (∀ q' : ℝ, 0 < q' → (ω - n 0) * q' ≤ ω * n 0 → Reach n S ω 0 True false q') := by
  have hN : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  -- a negative form of size x with the pivot π
  have neg : ∀ (r : Prop) (π : ℝ), 0 ≤ π → (∀ l x : ℝ, 0 < x → -π < l → (l + 1) * -x < 0 ∨ (r ∧ l * -x < 0)) → (∀ l x : ℝ, 0 < x → -π < l → r → l * -x < 0) → Reach n S ω 0 r true (π + n 0) := fun r π hπ h1 h2 y hy => by
    obtain ⟨x, x1, x2⟩ := exists_between (max_lt hy (by linarith : π < π + n 0))
    have x3 := (le_max_left _ _).trans_lt x1; have x4 := (le_max_right _ _).trans_lt x1
    have x0 : 0 < x := by linarith
    obtain ⟨z, z0, z1, h⟩ := small_ph hω0 x ((π + n 0 - x) / (2 * n 0)) x0 (div_pos (by linarith) (by linarith))
    rw [lt_div_iff₀ (by linarith)] at z1
    have hl : -π < -((x + π - n 0 * (1 - z)) / 2) := by linarith
    refine ⟨x, x3, fun _ => -((x + π - n 0 * (1 - z)) / 2), fun _ => -x, fun _ => z, ⟨by simp, fun u _ => h true, ?_, fun u hu => by omega, h1 _ _ x0 hl, fun u hu => by omega, fun hr => ⟨0, le_rfl, h2 _ _ x0 hl hr, fun u hu => by omega⟩⟩⟩
    rw [abs_of_pos (by nlinarith : 0 < 1 - z), abs_lt]; constructor <;> linarith
  refine ⟨neg False 1 zero_le_one (fun l x hx hl => Or.inl (by nlinarith)) (fun _ _ _ _ h => h.elim), ?_, fun q' hq' hle y hy => ?_⟩
  · have := neg True 0 le_rfl (fun l x hx hl => Or.inr ⟨trivial, by nlinarith⟩) (fun l x hx hl _ => by nlinarith)
    rwa [zero_add] at this
  · obtain ⟨M, m1, m2⟩ := exists_between (max_lt hy hq')
    have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
    replace m2 : M * (ω - n 0) < ω * n 0 := by
      rcases le_or_gt ω (n 0) with h | h
      · have : 0 < ω * n 0 := by positivity
        have : M * (ω - n 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos m4.le (by linarith)
        linarith
      · have := mul_lt_mul_of_pos_right m2 (by linarith : 0 < ω - n 0); linarith
    have h3 : max 0 (M / n 0 - 1) < M / ω := max_lt (div_pos m4 hω0) (by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith), ← sub_pos]
      have : (M / ω + 1) * n 0 - M = (ω * n 0 - M * (ω - n 0)) / ω := by field_simp; ring
      rw [this]; exact div_pos (by linarith) hω0)
    obtain ⟨z, y1, y2⟩ := exists_between h3
    have y3 := (le_max_left _ _).trans_lt y1; have y4 := (le_max_right _ _).trans_lt y1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at y4; rw [lt_div_iff₀ hω0] at y2
    refine ⟨M, m3, fun _ => (M - n 0 * (1 + z)) / 2, fun _ => M, fun _ => -z, ⟨by simp, fun u _ => by nlinarith, ?_, fun u hu => by omega, Or.inr ⟨trivial, by nlinarith⟩, fun u hu => by omega, fun _ => ⟨0, le_rfl, by nlinarith, fun u hu => by omega⟩⟩⟩
    rw [abs_of_pos (by linarith : 0 < 1 - -z), abs_lt]; constructor <;> linarith

include hn in
/-- before the tier of both signs: alternating signs from tier 0 -/
theorem reach_B (hS : ∀ u, S u) (hω : 0 < ω) (t : ℕ) : Reach n S ω t False (decide (t % 2 = 0)) (1 + BB (fun u => (n u : ℝ)) t) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction t with
  | zero => exact (reach0 n hn hω).1
  | succ t ih =>
    have h := ih
    have h0 := (BB_ge _ hN t).2.1
    have h1 := hN (t + 1)
    unfold BB
    rcases Nat.mod_two_eq_zero_or_one t with p | p
    · rw [decide_eq_true p] at h
      rw [decide_eq_false (by omega), ite_eq_left p]
      have := (h.fromN n hn (hS _) hω (by linarith)).1
      convert this using 1; ring
    · rw [decide_eq_false (by omega)] at h
      rw [decide_eq_true (by omega), ite_eq_right (by omega)]
      have := (h.fromP n hn hω (by linarith)).1
      convert this using 1; ring

include hn in
/-- alternating signs to the last tier -/
theorem reach_alt (hS : ∀ u, S u) (hω : 0 < ω) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → 0 < q → Reach n S ω t True b q →
    Reach n S ω (t + k) True true (pr (fun u => (n u : ℝ)) k t * q + AA (fun u => (n u : ℝ)) k t) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction k with
  | zero => intro t b q hb _ H; have : b = true := hb.1 rfl; subst this; simpa [pr, AA] using H
  | succ k ih =>
    intro t b q hb hq H
    have hN' := hN (t + 1)
    rw [show t + (k + 1) = t + 1 + k by omega]; unfold pr AA
    cases b with
    | true =>
      have p : k % 2 = 1 := by have := hb.2 rfl; omega
      rw [ite_eq_left p]
      have := ih (t + 1) false _ ⟨fun h => by omega, fun h => by cases h⟩ (by positivity) (H.fromN n hn (hS _) hω hq).1
      convert this using 1; ring
    | false =>
      have p : k % 2 = 0 := by
        by_contra h; have := hb.1 (by omega); cases this
      rw [ite_eq_right (by omega), add_zero]
      have := ih (t + 1) true _ ⟨fun _ => rfl, fun _ => p⟩ (by positivity) (H.fromP n hn hω hq).1
      convert this using 1; ring
end

/-! ### the network -/

/-- the external enzymes: `none` = K on every tier, `some t` = the phosphatase of tier t -/
def ext23 (L : ℕ) : ℕ → Finset (Option (Fin (L + 1))) := fun t => insert none (univ.filter fun e => ∃ s : Fin (L + 1), s.1 = t ∧ e = some s)

theorem mem_ext23 (L t : ℕ) (e : Option (Fin (L + 1))) : e ∈ ext23 L t ↔ e = none ∨ ∃ s : Fin (L + 1), s.1 = t ∧ e = some s := by simp [ext23]

def net23 (L : ℕ) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path (L + 1) n (ext23 L) hn ⟨none, by simp [ext23]⟩
  (fun e => match e with
    | none => ⟨0, Nat.succ_pos L, by simp [ext23]⟩
    | some s => ⟨s.1, s.2, by simp [ext23]⟩)

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (L : ℕ) (W : ℝ)

/-- the phosphatase of tier t -/
def ph (v : Option (Fin (L + 1)) → ℝ) (t : ℕ) : ℝ := if h : t < L + 1 then v (some ⟨t, h⟩) else 0

/-- what the test says about the numbers -/
theorem facts (v : Option (Fin (L + 1)) → ℝ) (lo hi a : ℕ → ℝ) (H : PTest (L + 1) n (ext23 L) W v lo hi a) :
    (∀ u w : ℝ, u < w → (u ≤ v none ∧ v none ≤ w) → (u ≤ ph L v 0 ∧ ph L v 0 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)) ∧
    (∀ t < L, ∀ u w : ℝ, u < w → (u ≤ v none ∧ v none ≤ w) → (u ≤ a t ∧ a t ≤ w) → (u ≤ ph L v (t + 1) ∧ ph L v (t + 1) ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)) ∧
    (∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (v none) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t))) ∧
    (∃ t ≤ L, Sr (W + 1) (lo t) (hi t) (v none)) ∧ ∀ t ≤ L, Sr (W + 1) (lo t) (hi t) (ph L v t) := by
  have ev : ∀ t (ht : t < L + 1), ph L v t = v (some ⟨t, ht⟩) := fun t ht => dite_eq_left ht
  have hull : ∀ t (ht : t < L + 1) (u w : ℝ), (u ≤ v none ∧ v none ≤ w) → (u ≤ ph L v t ∧ ph L v t ≤ w) → ∀ e ∈ ext23 L t, u ≤ v e ∧ v e ≤ w := fun t ht u w h1 h2 e he => by
    rcases (mem_ext23 L t e).1 he with rfl | ⟨s, rfl, rfl⟩
    · exact h1
    · rw [ev s.1 ht] at h2; exact h2
  refine ⟨fun u w huw h1 h2 => H.1.width 0 (Nat.succ_pos L) u w huw (hull 0 (Nat.succ_pos L) u w h1 h2) (fun h => absurd h (lt_irrefl _)),
    fun t ht u w huw h1 h2 h3 => H.1.width (t + 1) (by omega) u w huw (hull (t + 1) (by omega) u w h1 h3) (fun _ => h2), ?_⟩
  let c : ℕ → Prop := fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (v none) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t))
  have r := H.2 (fun e => match e with
      | none => ∃ t ≤ L, Sr (W + 1) (lo t) (hi t) (v none)
      | some s => c s.1 ∧ Sr (W + 1) (lo s.1) (hi s.1) (v (some s))) c
    ⟨fun t ht h1 h2 => Or.inl ⟨h1, h2⟩, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht h1 h2 => Or.inr (Or.inr (Or.inl ⟨t, rfl, h2⟩)),
     fun t ht h1 h2 => Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))⟩
  · obtain ⟨r1, r2⟩ := r
    exact ⟨fun t ht => r2 t (by omega), r1 none, fun t ht => by rw [ev t (by omega)]; exact (r1 (some ⟨t, by omega⟩)).2⟩
  · rcases (mem_ext23 L t e).1 he with rfl | ⟨s, rfl, rfl⟩
    · exact Or.inr (Or.inl h2)
    · exact h1.1
  · rcases (mem_ext23 L t e).1 he with rfl | ⟨s, rfl, rfl⟩
    · exact ⟨t, by omega, h2⟩
    · exact ⟨h1, h2⟩

/-- with K at 0, no form is explained by the next tier unless it is 0 -/
theorem zero_e (N ω a l h e : ℝ) (hN : 1 ≤ N) (hω : N + 1 ≤ ω) (hs : Sr ω l h a) (he : Sr ω l h e) (c : (l ≤ 0 ∧ 0 ≤ h) ∨ Er l h a)
    (w : ∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) : a = 0 := by
  -- it is enough to exclude a > 0
  have pos : ∀ a l h e : ℝ, Sr ω l h a → Sr ω l h e → (l ≤ 0 ∧ 0 ≤ h) ∨ Er l h a →
      (∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) → ¬ 0 < a := fun a l h e hs he c w ha => by
    have h1 : l ≤ -(ω * a) := by rcases hs with h' | h'; exacts [h'.2, by linarith [h'.1]]
    have h2 : (N + 1) * a ≤ ω * a := mul_le_mul_of_nonneg_right hω ha.le
    have hl : -h ≤ a := by rcases c with h' | (h' | h'); exacts [by linarith [h'.2], h'.2.2, by linarith [h'.2.1]]
    rcases le_or_gt e a with g | g
    · rcases le_or_gt 0 e with g' | g'
      · have := w 0 a ha ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ⟨g', g⟩; nlinarith
      · have := w e a (by linarith) ⟨g'.le, ha.le⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, g⟩
        have h3 : -(ω * e) ≤ h := by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2]
        have h4 : (N + 1) * -e ≤ ω * -e := mul_le_mul_of_nonneg_right hω (by linarith)
        nlinarith
    · have := w 0 e (by linarith) ⟨le_rfl, by linarith⟩ ⟨ha.le, g.le⟩ ⟨by linarith, le_rfl⟩
      have h3 : l ≤ -(ω * e) := by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]]
      have h4 : (N + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω (by linarith)
      nlinarith
  rcases lt_trichotomy a 0 with h' | h' | h'
  · refine absurd (neg_pos.2 h') (pos (-a) (-h) (-l) (-e) (Sr_neg hs) (Sr_neg he) ?_ fun u w' huw h0 h1 h2 => ?_)
    · rcases c with c | c | c
      · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith [c.2.1]
      · exact Or.inr (Or.inl ⟨by linarith [c.1], by linarith [c.2.1], by linarith [c.2.2]⟩)
    · have := w (-w') (-u) (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩; linarith
  · exact h'
  · exact absurd h' (pos a l h e hs he c w)

include hn in
/-- z_K = 0: everything is 0 -/
theorem zero (hω : ∀ t ≤ L, (n t : ℝ) + 1 ≤ W + 1) (v : Option (Fin (L + 1)) → ℝ) (lo hi a : ℕ → ℝ) (H : PTest (L + 1) n (ext23 L) W v lo hi a) (h0 : v none = 0) :
    (∀ e, v e = 0) ∧ ∀ t < L + 1, lo t = 0 ∧ hi t = 0 := by
  obtain ⟨w0, w, c, -, he⟩ := facts n L W v lo hi a H
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have nE : ∀ l h, ¬ Er l h (v none) := fun l h h' => by rw [h0] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
  rw [h0] at w0 w
  have hm := fun t (ht : t ≤ L) => H.1.mem t (by omega)
  have key : ∀ k t, t + k + 1 = L → Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t) → a t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht h
      refine zero_e (n (t + 1)) (W + 1) (a t) _ _ _ (hN _) (hω _ (by omega)) h (he (t + 1) (by omega)) ?_ (w t (by omega))
      rcases c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨h, _⟩
      exacts [Or.inl h, absurd h (nE _ _), Or.inr (by obtain rfl : t = u := by omega
                                                      exact h), by omega]
    | succ k ih =>
      intro t ht h
      refine zero_e (n (t + 1)) (W + 1) (a t) _ _ _ (hN _) (hω _ (by omega)) h (he (t + 1) (by omega)) ?_ (w t (by omega))
      have m := hm (t + 1) (by omega)
      rcases c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
      exacts [Or.inl h, absurd h (nE _ _), Or.inr (by obtain rfl : t = u := by omega
                                                      exact h), Or.inl (by rw [ih (t + 1) (by omega) h] at m; exact m)]
  have mixed : ∀ t ≤ L, (∀ u, t = u + 1 → a u = 0) → lo t ≤ 0 ∧ 0 ≤ hi t := fun t ht hu => by
    rcases c t ht with h | h | ⟨u, hu', h⟩ | ⟨h1, h⟩
    · exact h
    · exact absurd h (nE _ _)
    · rw [hu u hu'] at h; rcases h with h | h <;> linarith [h.2.1]
    · have := key (L - t - 1) t (by omega) h
      have m := hm t ht; rw [this] at m; exact m
  have all : ∀ t ≤ L, ph L v t = 0 ∧ lo t = 0 ∧ hi t = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      have m0 := mixed 0 (Nat.zero_le _) (fun u hu => by omega)
      exact zero_y (n 0) (W + 1) (lo 0) (hi 0) _ (hN 0) (by linarith [hω 0 (Nat.zero_le _)]) m0.1 m0.2 (he 0 (Nat.zero_le _)) w0
    | succ t ih =>
      intro ht
      obtain ⟨-, p, q⟩ := ih (by omega)
      have m := hm t (by omega)
      have ha : a t = 0 := le_antisymm (by linarith) (by linarith)
      have hx := mixed (t + 1) ht (fun u hu => by obtain rfl : t = u := by omega
                                                  exact ha)
      exact zero_y (n (t + 1)) (W + 1) (lo (t + 1)) (hi (t + 1)) _ (hN _) (by linarith [hω (t + 1) ht]) hx.1 hx.2 (he (t + 1) ht)
        (fun u w' huw x y => w t (by omega) u w' huw x (by rw [ha]; exact x) y)
  refine ⟨fun e => ?_, fun t ht => (all t (by omega)).2⟩
  cases e with
  | none => exact h0
  | some s => have := (all s.1 (by omega)).1; rwa [show ph L v s.1 = v (some s) from dite_eq_left s.2] at this

/-- **a reached value above W + 1 at the last tier forces every law** -/
theorem unsafe23 (hL : 1 ≤ L) (q : ℝ) (hq : W + 1 < q) (H : Reach n (fun _ => True) (W + 1) L True true q) :
    ∃ (z : (net23 L n hn).Free → ℝ) (d : Fin (L + 1) → (net23 L n hn).Free → Prop), (net23 L n hn).Kin z ∧ (∀ l, (net23 L n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  obtain ⟨x, hx, l, h, e, R⟩ := H (W + 1) hq
  have hN : ∀ u, (0 : ℝ) < n u := fun u => by exact_mod_cast hn u
  have ab : ∀ u w p q : ℝ, u ≤ p ∧ p ≤ w → u ≤ q ∧ q ≤ w → |p - q| ≤ w - u := fun u w p q a b => abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have m0 : ∀ t, (none : Option (Fin (L + 1))) ∈ ext23 L t := fun t => (mem_ext23 L t _).2 (Or.inl rfl)
  have mt : ∀ t (ht : t < L + 1), (some ⟨t, ht⟩ : Option (Fin (L + 1))) ∈ ext23 L t := fun t ht => (mem_ext23 L t _).2 (Or.inr ⟨⟨t, ht⟩, rfl, rfl⟩)
  refine path_unsafe (Nat.succ_pos L) W (fun j => match j with
    | none => 1
    | some s => e s.1) l h (fun t j => j = none ∧ t ≠ L) (fun t ht u w huw hE hU => ?_) (fun cE cT C => ?_)
  · have e0 := hE none (m0 t); have e1 := hE _ (mt t ht)
    simp only at e0 e1
    rcases Nat.eq_zero_or_pos t with t0 | t0
    · subst t0
      exact R.w0.trans_le (mul_le_mul_of_nonneg_left (ab u w 1 _ e0 e1) (hN 0).le)
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rcases R.w s (by omega) with ⟨_, h'⟩ | h'
      · exact h'.trans_le (mul_le_mul_of_nonneg_left (ab u w (h s) 1 (hU t0) e0) (hN _).le)
      · exact h'.trans_le (mul_le_mul_of_nonneg_left (ab u w (h s) _ (hU t0) e1) (hN _).le)
  · obtain ⟨i, hi, h1, h2⟩ := R.m trivial
    have Ti : cT i := C.m i (by omega) h1
    have up : ∀ t, i ≤ t → t ≤ L → cT t := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base => intro _; exact Ti
      | succ t hit ih => intro ht; exact C.eU t (by omega) (ih (by omega)) (Or.inl (h2 t (by omega) hit))
    have hK : cE none := C.s L (by omega) none (m0 L) (by simp) (up L hi le_rfl) (Or.inr (by
      have := R.top; simp only [ite_true] at this; simp only [this]; linarith))
    have all : ∀ t ≤ L, cT t := by
      intro t
      induction t with
      | zero =>
        intro _
        rcases R.c0 with h | ⟨_, h⟩
        · exact C.e 0 (by omega) none (m0 0) ⟨rfl, by omega⟩ hK (Or.inl h)
        · exact C.m 0 (by omega) h
      | succ t ih =>
        intro ht
        rcases R.c t (by omega) with h | ⟨_, h⟩
        · exact C.eU t (by omega) (ih (by omega)) (Or.inl h)
        · exact C.m _ (by omega) h
    refine ⟨fun j => ?_, fun t ht => all t (by omega)⟩
    cases j with
    | none => exact hK
    | some s => exact C.s s.1 s.2 (some s) (mt s.1 s.2) (by simp) (all s.1 (by omega)) (Or.inr (R.s s.1 (by omega)))
end

set_option maxHeartbeats 1000000 in
/-- **Theorem 23 of the paper**: a kinase on every tier of a path of L + 1 ≥ 2 tiers -/
theorem Theorem23 (L : ℕ) (hL : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net23 L n hn).Exact (W23 (fun u => (n u : ℝ)) L) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨⟨q, p, M, Q, G⟩, hω⟩ := tgt_of_ge (fun u => (n u : ℝ)) hN L hL _ le_rfl
  have pW : 0 < W23 (fun u => (n u : ℝ)) L := by have := hω 0 (Nat.zero_le _); have := hN 0; linarith
  refine exact_of _ pW (path_safe _ pW (fun v lo hi a hd hc => ?_)) (fun W hW hlt => ?_)
  · generalize W23 (fun u => (n u : ℝ)) L = W at *
    have H : PTest (L + 1) n (ext23 L) W v lo hi a := ⟨hd, hc⟩
    refine zero n hn L W (fun t ht => by have := hω t ht; have := hN t; linarith) v lo hi a H ?_
    refine normalize n W (fun _ => True) none (fun v lo hi a H hv _ => ?_) (fun _ _ _ h => h) v lo hi a H trivial
    obtain ⟨w0, w, c, s, he⟩ := facts n L W v lo hi a H
    rw [hv] at w0 w
    refine core (n := fun u => (n u : ℝ)) (L := L) (ω := W + 1) (lo := lo) (hi := hi) (a := a) (e := ph L v) ⟨fun t ht => H.1.mem t (by omega), w0, w, fun t ht => ?_, ?_, he, ?_⟩ hN hω hL G
    · rcases c t ht with h | h | h
      · exact Or.inl h
      · rw [hv] at h; rcases h with h | h; exacts [Or.inr (Or.inl ⟨h.1, h.2.2⟩), by linarith [h.2.1]]
      · exact Or.inr (Or.inr h)
    · obtain ⟨t, ht, h⟩ := s
      rw [hv] at h; rcases h with h | h; exacts [⟨t, ht, by linarith [h.2]⟩, by linarith [h.1]]
    · obtain ⟨t, ht, h⟩ := H.mixed (by omega); exact ⟨t, by omega, h⟩
  · -- the unsafe side
    have hω0 : 0 < W + 1 := by linarith
    have fin : ∀ i ≤ L, ∀ (b : Bool) (q : ℝ), ((L - i) % 2 = 0 ↔ b = true) → 0 < q → Reach n (fun _ => True) (W + 1) i True b q →
        W + 1 < pr (fun u => (n u : ℝ)) (L - i) i * q + AA (fun u => (n u : ℝ)) (L - i) i →
        ∃ (z : (net23 L n hn).Free → ℝ) (d : Fin (L + 1) → (net23 L n hn).Free → Prop), (net23 L n hn).Kin z ∧ (∀ l, (net23 L n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := fun i hi b q hb hq H h => by
      have := reach_alt n hn (fun _ => trivial) hω0 (L - i) i b q hb hq H
      rw [show i + (L - i) = L by omega] at this
      exact unsafe23 n hn L W hL _ h this
    have B1 : ∀ t, 1 ≤ BB (fun u => (n u : ℝ)) t := fun t => (BB_ge _ hN t).2.1
    -- the linear forms
    by_cases hlin : ∃ i ≤ L, ¬ (L % 2 = 1 ∧ i % 2 = 0) ∧ W + 1 < n i * (Bp (fun u => (n u : ℝ)) i + 1 + if i % 2 = 1 then 1 else 0) * pr (fun u => (n u : ℝ)) (L - i) i + AA (fun u => (n u : ℝ)) (L - i) i
    · obtain ⟨i, hi, hp, h⟩ := hlin
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        exact fin 0 hi true (n 0) (by simp; omega) (by linarith [hN 0]) (reach0 n hn hω0).2.1 (by simp only [Bp] at h; norm_num at h; rw [Nat.sub_zero]; linarith)
      · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
        have r := reach_B n hn (fun _ => trivial) hω0 t
        have h1 := hN (t + 1); have h2 := B1 t
        rcases Nat.mod_two_eq_zero_or_one t with p | p
        · rw [decide_eq_true p] at r
          rw [ite_eq_left (by omega)] at h; simp only [Bp] at h
          exact fin (t + 1) hi (decide ((L - (t + 1)) % 2 = 0)) _ (by simp) (by positivity) ((r.fromN n hn trivial hω0 (by linarith)).2 _) (by linarith)
        · rw [decide_eq_false (by omega)] at r
          rw [ite_eq_right (by omega)] at h; simp only [Bp] at h
          exact fin (t + 1) hi true _ (by simp; omega) (by positivity) (r.fromP n hn hω0 (by linarith)).2.1 (by linarith)
    · push Not at hlin
      obtain ⟨i, hi, h⟩ := (Finset.lt_sup'_iff _).1 hlt
      have hi := mem_range.1 hi
      by_cases hp : L % 2 = 1 ∧ i % 2 = 0
      · simp only [KK, hp, and_self, ite_true] at h
        have g := hlin (i + 1) (by omega) (by omega)
        have p1 := pr_pos _ hN (L - (i + 1)) (i + 1); have p2 := AA_nonneg _ hN (L - (i + 1)) (i + 1)
        have p3 := pr_pos _ hN (L - i) i; have p4 := AA_nonneg _ hN (L - i) i
        have b1 := (BB_ge _ hN i).1; have b2 := Bp_nonneg _ hN i
        have h1 := hN (i + 1); have h2 := hN i
        rw [ite_eq_left (by omega)] at g; simp only [Bp] at g
        have big : (n i : ℝ) < W + 1 := by
          have k1 : BB (fun u => (n u : ℝ)) i + 1 + 1 ≤ n (i + 1) * (BB (fun u => (n u : ℝ)) i + 1 + 1) := le_mul_of_one_le_left (by linarith) h1
          have k2 := le_mul_of_one_le_right (by linarith : 0 ≤ (n (i + 1) : ℝ) * (BB (fun u => (n u : ℝ)) i + 1 + 1)) p1
          linarith
        have k0 : 0 ≤ (n i : ℝ) * ((Bp (fun u => (n u : ℝ)) i + 1) * pr (fun u => (n u : ℝ)) (L - i) i) := by positivity
        have k := fun hb => rt_lt _ _ _ (W + 1) (by linarith) hb big (lt_sub_iff_add_lt.1 h)
        replace k := k (by linarith)
        have hd : 0 < W + 1 - n i := by linarith
        have q0 : 0 < (W + 1) * (n i * (1 + Bp (fun u => (n u : ℝ)) i)) / (W + 1 - n i) := by positivity
        refine fin i (by omega) false _ ⟨fun h => by omega, fun h => by cases h⟩ q0 ?_ (by
          rw [← sub_lt_iff_lt_add, mul_div_assoc', lt_div_iff₀ hd]; linarith)
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          exact (reach0 n hn hω0).2.2 _ q0 (by rw [mul_div_cancel₀ _ hd.ne']; simp [Bp])
        · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
          have r := reach_B n hn (fun _ => trivial) hω0 t
          rw [decide_eq_false (by omega)] at r
          exact (r.fromP n hn hω0 (by linarith [B1 t])).2.2 big
      · simp only [KK, hp, ite_false] at h
        linarith [hlin i (by omega) (fun h1 h2 => hp ⟨h1, h2⟩)]
end EL.Gen.AllK
