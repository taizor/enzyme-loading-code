/-
  **Theorem 23 of the paper: a kinase K on every tier of a path of T = L + 1 ≥ 2 tiers**; every tier has its own phosphatase.
-/
import EnzymeLoadingLean.AllKSafe
import EnzymeLoadingLean.Shared

set_option Elab.async false

namespace EL.Gen.AllK
open Finset

/-! ### the threshold -/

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

/-! ### the unsafe side -/

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) {ω : ℝ}

include hn in
/-- before the tier of both signs: alternating signs from tier 0 -/
theorem reach_B (hω : 0 < ω) (t : ℕ) : Reach n (fun _ => True) (fun _ => True) ω t False (decide (t % 2 = 0)) (1 + BB (fun u => (n u : ℝ)) t) := by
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
      have := (h.fromN n hn trivial hω (by linarith)).1
      convert this using 1; ring
    · rw [decide_eq_false (by omega)] at h
      rw [decide_eq_true (by omega), ite_eq_right (by omega)]
      have := (h.flip n hn trivial hω false (by linarith)).1
      simp only [Bool.not_false] at this
      convert this using 1; ring

include hn in
/-- alternating signs to the last tier -/
theorem reach_alt (hω : 0 < ω) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → 0 < q → Reach n (fun _ => True) (fun _ => True) ω t True b q →
    Reach n (fun _ => True) (fun _ => True) ω (t + k) True true (pr (fun u => (n u : ℝ)) k t * q + AA (fun u => (n u : ℝ)) k t) := by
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
      have := ih (t + 1) false _ ⟨fun h => by omega, fun h => by cases h⟩ (by positivity) (H.fromN n hn trivial hω hq).1
      convert this using 1; ring
    | false =>
      have p : k % 2 = 0 := by
        by_contra h; have := hb.1 (by omega); cases this
      rw [ite_eq_right (by omega), add_zero]
      have := ih (t + 1) true _ ⟨fun _ => rfl, fun _ => p⟩ (by positivity) (H.flip n hn trivial hω false hq).1
      try simp only [Bool.not_false] at this
      convert this using 1; ring
end

set_option maxHeartbeats 1000000 in
/-- **Theorem 23**: a kinase on every tier of a path of L + 1 ≥ 2 tiers -/
theorem Theorem23 (L : ℕ) (hL : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net23 (L + 1) L.succ_pos n hn).Exact (W23 (fun u => (n u : ℝ)) L) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨⟨q, p, M, Q, G⟩, hω⟩ := tgt_of_ge (fun u => (n u : ℝ)) hN L hL _ le_rfl
  have pW : 0 < W23 (fun u => (n u : ℝ)) L := by have := hω 0 (Nat.zero_le _); have := hN 0; linarith
  refine exact_of _ pW (shared_safe n _ _ _ _ _ hn _ _ _ (.inr trivial) pW (fun t ht => by have := hω t (by omega); have := hN t; linarith) fun y e lo hi a F hy mix => ?_) (fun W hW hlt => ?_)
  · obtain rfl := hy id
    exact core ⟨fun t ht => F.mem t (by omega), fun u w huw h1 h2 => F.w0 u w huw h2 (fun _ => h2) (fun _ => h1), fun t ht u w huw h1 h2 h3 => F.w t (by omega) u w huw h2 (fun _ => h3) (fun _ => h1),
      F.rules.1, F.rules.2, fun t ht => F.he t (by omega) trivial, mix.imp fun t h => ⟨by omega, h.2⟩⟩ hN hω hL G
  · -- the unsafe side
    have hω0 : 0 < W + 1 := by linarith
    have fin : ∀ i ≤ L, ∀ (b : Bool) (q : ℝ), ((L - i) % 2 = 0 ↔ b = true) → 0 < q → Reach n (fun _ => True) (fun _ => True) (W + 1) i True b q →
        W + 1 < pr (fun u => (n u : ℝ)) (L - i) i * q + AA (fun u => (n u : ℝ)) (L - i) i →
        ∃ (z : (net23 (L + 1) L.succ_pos n hn).Free → ℝ) (d : Fin (L + 1) → (net23 (L + 1) L.succ_pos n hn).Free → Prop), (net23 (L + 1) L.succ_pos n hn).Kin z ∧ (∀ l, (net23 (L + 1) L.succ_pos n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := fun i hi b q hb hq H h => by
      have := reach_alt n hn hω0 (L - i) i b q hb hq H
      rw [show i + (L - i) = L by omega] at this
      exact unsafe_shared _ _ _ _ n hn _ _ _ (.inr trivial) W hW 0 L (Nat.zero_le _) (Nat.lt_succ_self _) (cfg_span hn hL trivial trivial _ h (by simpa using this))
    have B1 : ∀ t, 1 ≤ BB (fun u => (n u : ℝ)) t := fun t => (BB_ge _ hN t).2.1
    -- the linear forms
    by_cases hlin : ∃ i ≤ L, ¬ (L % 2 = 1 ∧ i % 2 = 0) ∧ W + 1 < n i * (Bp (fun u => (n u : ℝ)) i + 1 + if i % 2 = 1 then 1 else 0) * pr (fun u => (n u : ℝ)) (L - i) i + AA (fun u => (n u : ℝ)) (L - i) i
    · obtain ⟨i, hi, hp, h⟩ := hlin
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        exact fin 0 hi true (n 0) (by simp; omega) (by linarith [hN 0]) (reach0 n hn hω0).2.1 (by simp only [Bp] at h; norm_num at h; rw [Nat.sub_zero]; linarith)
      · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
        have r := reach_B n hn hω0 t
        have h1 := hN (t + 1); have h2 := B1 t
        rcases Nat.mod_two_eq_zero_or_one t with p | p
        · rw [decide_eq_true p] at r
          rw [ite_eq_left (by omega)] at h; simp only [Bp] at h
          exact fin (t + 1) hi (decide ((L - (t + 1)) % 2 = 0)) _ (by simp) (by positivity) ((r.fromN n hn trivial hω0 (by linarith)).2 _) (by linarith)
        · rw [decide_eq_false (by omega)] at r
          rw [ite_eq_right (by omega)] at h; simp only [Bp] at h
          exact fin (t + 1) hi true _ (by simp; omega) (by positivity) (r.flip n hn trivial hω0 false (by linarith)).2.1 (by linarith)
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
          have r := reach_B n hn hω0 t
          rw [decide_eq_false (by omega)] at r
          exact (r.flip n hn trivial hω0 false (by linarith [B1 t])).2.2 _ q0 (le_of_eq (mul_div_cancel₀ _ hd.ne'))
      · simp only [KK, hp, ite_false] at h
        linarith [hlin i (by omega) (fun h1 h2 => hp ⟨h1, h2⟩)]
end EL.Gen.AllK
