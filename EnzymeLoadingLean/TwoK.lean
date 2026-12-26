/-
  **Theorem 22 of the paper: a kinase K on two tiers a < b of a path**, in addition to the top forms of the tiers above them.
-/
import EnzymeLoadingLean.TwoKSafe
import EnzymeLoadingLean.AllK

set_option Elab.async false

namespace EL.Gen.TwoK
open Finset

/-! ### the threshold -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)

theorem pr_prod (k t : ℕ) : pr n k t = ∏ j ∈ range k, (n (t + 1 + j) + 1) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [pr, ih, prod_range_succ', mul_comm]
    congr 1; exact prod_congr rfl fun j _ => by rw [show t + 1 + 1 + j = t + 1 + (j + 1) by omega]

include hn in
theorem prod_ge (s : Finset ℕ) : 1 ≤ ∏ j ∈ s, (n j + 1) ∧ (s.Nonempty → 2 ≤ ∏ j ∈ s, (n j + 1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi]; have := hn i; exact ⟨by nlinarith [ih.1], fun _ => by nlinarith [ih.1]⟩

include hn in
/-- **the numbers of the safe side** from the threshold: P is the product over the span, x = ε -/
theorem dat (L : ℕ) (hL : 1 ≤ L) (ω : ℝ) (hK : ∀ i ≤ L, n i * (∏ j ∈ (range (L + 1)).erase i, (n j + 1) + if L % 2 = 1 then 1 else 0) ≤ ω) :
    ∃ Q θ : ℕ → ℝ, ∃ R G : ℝ, ∃ g : Prop, Dat n L ω Q θ R G g := by
  set P := ∏ j ∈ range (L + 1), (n j + 1) with hP
  -- the product without one and without two tiers
  have e1 : ∀ i ≤ L, (n i + 1) * ∏ j ∈ (range (L + 1)).erase i, (n j + 1) = P := fun i hi => mul_prod_erase _ _ (mem_range.2 (by omega))
  have P1 : ∀ i ≤ L, 2 * (n i + 1) ≤ P := fun i hi => by
    have h := (prod_ge n hn ((range (L + 1)).erase i)).2 ⟨if i = 0 then 1 else 0, by rw [mem_erase, mem_range]; split_ifs <;> omega⟩
    rw [← e1 i hi]; nlinarith [hn i]
  have P2 : ∀ i ≤ L, ∀ j ≤ L, i ≠ j → (n i + 1) * (n j + 1) ≤ P ∧ (2 ≤ L → 2 * ((n i + 1) * (n j + 1)) ≤ P) := fun i hi j hj hij => by
    have hm : j ∈ (range (L + 1)).erase i := mem_erase.2 ⟨hij.symm, mem_range.2 (by omega)⟩
    have h1 := e1 i hi; rw [← mul_prod_erase _ _ hm, ← mul_assoc] at h1
    have h2 := prod_ge n hn (((range (L + 1)).erase i).erase j)
    have h3 : 0 < (n i + 1) * (n j + 1) := by have := hn i; have := hn j; positivity
    refine ⟨by rw [← h1]; nlinarith [h2.1], fun hL2 => ?_⟩
    have := h2.2 (by
      by_contra hc; rw [not_nonempty_iff_eq_empty] at hc
      have c1 := card_erase_of_mem hm; have c2 := card_erase_of_mem (mem_range.2 (by omega : i < L + 1)); rw [hc, card_empty, c2, card_range] at c1; omega)
    rw [← h1]; nlinarith
  have Pos : 0 < P := by have := P1 0 (Nat.zero_le _); have := hn 0; linarith
  have k : ∀ i ≤ L, n i * P + (if L % 2 = 1 then n i * (n i + 1) else 0) ≤ ω * (n i + 1) := fun i hi => by
    have h := mul_le_mul_of_nonneg_right (hK i hi) (by linarith [hn i] : 0 ≤ n i + 1)
    rw [← e1 i hi]; split_ifs at h ⊢ <;> linarith
  have k0 : ∀ i ≤ L, n i * P ≤ ω * (n i + 1) := fun i hi => by have h := k i hi; have h1 := hn i; split_ifs at h <;> nlinarith
  have hω : ∀ i ≤ L, 2 * n i + 1 ≤ ω := fun i hi => by
    have h := k i hi; have h1 := P1 i hi; have h2 := hn i
    refine le_of_mul_le_mul_right (?_ : _ ≤ ω * (n i + 1)) (by linarith)
    rcases Nat.mod_two_eq_zero_or_one L with p | p
    · have h3 := (P2 i hi (if i = 0 then 1 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega)).2 (by omega)
      have h4 := hn (if i = 0 then 1 else 0)
      rw [ite_eq_right (by omega)] at h; nlinarith
    · rw [ite_eq_left p] at h; nlinarith
  have hd : ∀ i ≤ L, 0 < ω - n i := fun i hi => by linarith [hω i hi, hn i]
  have ω0 : 0 < ω := by linarith [hω 0 (Nat.zero_le _), hn 0]
  let Q : ℕ → ℝ := fun t => pr n (L - t) t
  let θ : ℕ → ℝ := fun i => ω * n i / ((ω - n i) * (n i + 1))
  have Q1 : ∀ t, 1 ≤ Q t := fun t => AllK.pr_pos n hn _ _
  have Qs : ∀ t < L, Q t = (n (t + 1) + 1) * Q (t + 1) := fun t ht => by simp only [Q]; rw [show L - t = L - (t + 1) + 1 by omega]; rfl
  have Q0 : (n 0 + 1) * Q 0 = P := by
    simp only [Q, Nat.sub_zero]; rw [pr_prod, hP, prod_range_succ', mul_comm]; congr 1; exact prod_congr rfl fun j _ => by rw [show 0 + 1 + j = j + 1 by omega]
  have QP : ∀ t ≤ L, (n t + 1) * Q t ≤ P := by
    intro t
    induction t with
    | zero => intro _; exact Q0.le
    | succ t ih => intro ht; have := ih (by omega); rw [Qs t (by omega)] at this; have h1 := Q1 (t + 1); have h2 := hn t; have h3 := hn (t + 1); nlinarith [mul_nonneg (by linarith : 0 ≤ n (t + 1) + 1) (by linarith : 0 ≤ Q (t + 1))]
  have th : ∀ i ≤ L, (ω - n i) * (θ i * (n i + 1)) = ω * n i := fun i hi => by have := hd i hi; have := hn i; simp only [θ]; field_simp
  have θle : ∀ i ≤ L, ∀ z u : ℝ, ω * n i * z ≤ u * ((ω - n i) * (n i + 1)) → θ i * z ≤ u := fun i hi z u h => by
    simp only [θ]; rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (hd i hi) (by linarith [hn i]))]; exact h
  have θ2 : ∀ i ≤ L, ∀ j ≤ L, ∀ z u : ℝ, ω * n i * (ω * n j) * z ≤ u * ((ω - n i) * (n i + 1) * ((ω - n j) * (n j + 1))) → θ j * (θ i * z) ≤ u := fun i hi j hj z u h => by
    have a1 := mul_pos (hd i hi) (by linarith [hn i] : 0 < n i + 1); have a2 := mul_pos (hd j hj) (by linarith [hn j] : 0 < n j + 1)
    have : θ j * (θ i * z) = ω * n i * (ω * n j) * z / ((ω - n i) * (n i + 1) * ((ω - n j) * (n j + 1))) := by
      simp only [θ]; have := hd i hi; have := hd j hj; have := hn i; have := hn j; field_simp
    rw [this, div_le_iff₀ (mul_pos a1 a2)]; exact h
  -- two tiers with both signs never help: θ_i θ_j ≤ 1
  have two : ∀ N M : ℝ, 1 ≤ N → 1 ≤ M → N * M + N + M ≤ ω → ω * N * (ω * M) * ω ≤ ω * ((ω - N) * (N + 1) * ((ω - M) * (M + 1))) := fun N M hN hM h => by
    have h1 : 0 ≤ ω * ((N + M + 1) * (ω - (N * M + N + M)) + N * M) + N * M * ((N + 1) * (M + 1)) := by
      have : 0 ≤ (N + M + 1) * (ω - (N * M + N + M)) := mul_nonneg (by linarith) (by linarith)
      positivity
    have h2 := mul_nonneg ω0.le h1
    linarith
  -- the unrooted value may be larger than ω for an odd number of tiers
  have two' : ∀ N M : ℝ, 1 ≤ N → 1 ≤ M → M ≤ N → 2 * ((N + 1) * (M + 1)) ≤ P → N * P ≤ ω * (N + 1) → ω * N * (ω * M) * P ≤ ω * ((ω - N) * (N + 1) * ((ω - M) * (M + 1))) := fun N M hN hM hMN h1 h2 => by
    have h3 : 2 * N * (M + 1) ≤ ω := le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < N + 1)
    have h4 : (N + M) * (M + 1) ≤ ω := by nlinarith
    have h5 : M * (ω * ω) ≤ (ω - N) * ((ω - M) * (M + 1)) := by nlinarith [mul_nonneg ω0.le (by linarith : 0 ≤ ω - (N + M) * (M + 1)), mul_nonneg (mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ M)) (by linarith : 0 ≤ M + 1)]
    calc _ = ω * ω * M * (N * P) := by ring
      _ ≤ ω * ω * M * (ω * (N + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ω * (N + 1) * (M * (ω * ω)) := by ring
      _ ≤ ω * (N + 1) * ((ω - N) * ((ω - M) * (M + 1))) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have Qω : ∀ t ≤ L, Q t ≤ ω := fun t ht => by
    have h1 := k0 t ht; have h2 := QP t ht; have h3 := hn t; have h4 := Q1 t
    refine le_of_mul_le_mul_right (?_ : _ ≤ ω * (n t + 1)) (by linarith)
    have : P ≤ n t * P := le_mul_of_one_le_left Pos.le h3
    linarith
  rcases Nat.mod_two_eq_zero_or_one L with p | p
  · -- an odd number of tiers
    refine ⟨Q, θ, max P ω, 1, False, ⟨by simp only [Q, Nat.sub_self]; rfl, Qs, th, hω, le_max_right _ _, False.elim, fun i hi => ?_, fun i j hij hj => ?_, False.elim, fun t ht => ⟨Qω t ht.le, Or.inr ?_⟩, fun h => by omega, fun _ => ⟨by rw [Q0]; exact le_max_left _ _, ?_⟩⟩⟩
    · rcases max_cases P ω with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact k0 i hi
      · nlinarith
    · have h1 := (P2 i (by omega) j hj hij.ne).2 (by omega)
      have ni := hn i; have nj := hn j
      refine θ2 i (by omega) j hj _ _ ?_
      rcases max_cases P ω with ⟨e, _⟩ | ⟨e, h⟩ <;> rw [e]
      · rcases le_total (n j) (n i) with h' | h'
        · exact two' _ _ ni nj h' h1 (k0 i (by omega))
        · have := two' _ _ nj ni h' (by linarith) (k0 j hj); linarith
      · exact two _ _ ni nj (by nlinarith)
    · have h1 := QP t ht.le; have h2 := hn t; have h3 := hd t ht.le
      have h4 : θ t * P ≤ θ t * max P ω := mul_le_mul_of_nonneg_left (le_max_left _ _) (by simp only [θ]; positivity)
      refine lt_of_lt_of_le ?_ h4
      simp only [θ]; rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      have h5 : (ω - n t) * ((n t + 1) * Q t) ≤ (ω - n t) * P := mul_le_mul_of_nonneg_left h1 h3.le
      have h6 : ω * P ≤ ω * n t * P := mul_le_mul_of_nonneg_right (by nlinarith) Pos.le
      have h7 : 0 < n t * P := by positivity
      linarith
    · have := k0 0 (Nat.zero_le _); rw [← Q0] at this
      exact le_of_mul_le_mul_right (by linarith) (by linarith [hn 0] : 0 < n 0 + 1)
  · -- an even number of tiers
    refine ⟨Q, θ, ω, P, True, ⟨by simp only [Q, Nat.sub_self]; rfl, Qs, th, hω, le_rfl, fun _ => Pos, fun i hi => by nlinarith, fun i j hij hj => ?_, fun _ j hj => θle j hj _ _ ?_, fun t ht => ⟨Qω t ht.le, Or.inl ⟨trivial, ?_⟩⟩,
      fun _ => ⟨trivial, Q0.le⟩, fun h => by omega⟩⟩
    · have h1 := (P2 i (by omega) j hj hij.ne).1
      have ni := hn i; have nj := hn j
      have k1 := k i (by omega); have k2 := k j hj; rw [ite_eq_left p] at k1 k2
      have k3 : n i * (n j + 2) ≤ ω := le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < n i + 1)
      have k4 : n j * (n i + 2) ≤ ω := le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < n j + 1)
      exact θ2 i (by omega) j hj _ _ (two _ _ ni nj (by linarith))
    · have k1 := k j hj; rw [ite_eq_left p] at k1
      have := mul_le_mul_of_nonneg_left (by linarith : n j * P ≤ (ω - n j) * (n j + 1)) ω0.le
      linarith
    · have h1 := QP t ht.le; have h2 := hn t; have h3 := Q1 t; nlinarith
end

/-- **the safe side of Theorem 22** -/
theorem safe22 (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : 0 < W) (h : W22 (fun t => (n t : ℝ)) T (by omega) a b ≤ W) :
    (net22 T a b hab hb n hn).Safe (1 / W) := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have h1 : ∀ i < T, (if a ≤ i ∧ i ≤ b then K22 (fun t => (n t : ℝ)) a b i else (n i : ℝ) - 1) ≤ W := fun i hi =>
    (Finset.le_sup' (fun i => if a ≤ i ∧ i ≤ b then K22 (fun t => (n t : ℝ)) a b i else (n i : ℝ) - 1) (mem_range.2 hi)).trans h
  have out : ∀ t < T, ¬ (a ≤ t ∧ t ≤ b) → (n t : ℝ) ≤ W + 1 := fun t ht hc => by have := h1 t ht; rw [ite_eq_right hc] at this; linarith
  -- the span
  obtain ⟨Q, θ, R, G, g, D⟩ := dat (fun t => (n (a + t) : ℝ)) (fun t => hN _) (b - a) (by omega) (W + 1) (fun i hi => by
    have := h1 (a + i) (by omega); rw [ite_eq_left (by omega)] at this; simp only [K22] at this
    have e : ∏ j ∈ (Icc a b).erase (a + i), ((n j : ℝ) + 1) = ∏ j ∈ (range (b - a + 1)).erase i, ((n (a + j) : ℝ) + 1) := by
      symm
      refine prod_bij (fun j _ => a + j) (fun j hj => ?_) (fun j _ j' _ h => by omega) (fun j hj => ?_) (fun _ _ => rfl)
      · rw [mem_erase, mem_range] at hj; rw [mem_erase, mem_Icc]; omega
      · rw [mem_erase, mem_Icc] at hj; exact ⟨j - a, by rw [mem_erase, mem_range]; omega, by omega⟩
    rw [e] at this; linarith)
  have inn : ∀ t < T, (n t : ℝ) ≤ W + 1 := fun t ht => by
    by_cases hc : a ≤ t ∧ t ≤ b
    · have := D.hω (t - a) (by omega); simp only [show a + (t - a) = t by omega] at this; linarith [hN t]
    · exact out t ht hc
  refine shared_safe n _ _ _ _ _ hn _ _ _ (.inr trivial) hW inn fun y e lo hi c F _ _ => ?_
  have F1 := drop_lasts hN b (T - (b + 1)) (fun t h1 h2 => out t (by omega) (by omega)) (fun t h1 (h2 : t = a ∨ t = b) => by omega) (by rw [show b + 1 + (T - (b + 1)) = T by omega]; exact F)
  obtain ⟨y', F2⟩ := drop_firsts (b - a) a hN (fun t ht => out t (by omega) (by omega)) (fun t h1 (h2 : t = a ∨ t = b) => by omega) (by rw [show a + (b - a) + 1 = b + 1 by omega]; exact F1)
  exact core F2 (fun t => by omega) (by omega) (fun t => hN _) D

/-! ### the unsafe side -/

section
variable (m : ℕ → ℕ) (hm : ∀ t, 1 ≤ m t) {S : ℕ → Prop} {ω : ℝ}
include hm

/-- alternating signs from tier 0 -/
theorem reach_U (hω : 0 < ω) (t : ℕ) : Reach m S (fun _ => True) ω t False (decide (t % 2 = 0)) (∏ j ∈ range (t + 1), ((m j : ℝ) + 1)) := by
  have P0 : ∀ s : Finset ℕ, 0 < ∏ j ∈ s, ((m j : ℝ) + 1) := fun s => prod_pos fun j _ => by positivity
  induction t with
  | zero => have := (reach0 m hm (S := S) (O := fun _ => True) hω).1; rw [prod_range_one, add_comm]; exact this
  | succ t ih =>
    have := (ih.flip m hm trivial hω _ (P0 _)).1
    rw [prod_range_succ, mul_comm]
    convert this using 1
    rcases Nat.mod_two_eq_zero_or_one t with p | p
    · rw [decide_eq_true p, decide_eq_false (by omega : ¬ (t + 1) % 2 = 0)]; rfl
    · rw [decide_eq_false (by omega : ¬ t % 2 = 0), decide_eq_true (by omega : (t + 1) % 2 = 0)]; rfl

/-- alternating signs to the last tier -/
theorem reach_alt (hω : 0 < ω) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → 0 < q → Reach m S (fun _ => True) ω t True b q →
    Reach m S (fun _ => True) ω (t + k) True true (pr (fun u => (m u : ℝ)) k t * q) := by
  induction k with
  | zero => intro t b q hb _ H; have : b = true := hb.1 rfl; subst this; simpa [pr] using H
  | succ k ih =>
    intro t b q hb hq H
    have := ih (t + 1) (!b) _ (by cases b <;> simp at hb ⊢ <;> omega) (by positivity) (H.flip m hm trivial hω _ hq).1
    rw [show t + (k + 1) = t + 1 + k by omega, pr]
    convert this using 1; ring

/-- **every form K_i is reached** -/
theorem reach_K (L : ℕ) (hL : 1 ≤ L) (hS : S L) (hω : 0 < ω) (i : ℕ) (hi : i ≤ L)
    (h : ω < m i * (∏ j ∈ (range (L + 1)).erase i, ((m j : ℝ) + 1) + if L % 2 = 1 then 1 else 0)) : ∃ q, ω < q ∧ Reach m S (fun _ => True) ω L True true q := by
  have hN : ∀ u, (1 : ℝ) ≤ m u := fun u => by exact_mod_cast hm u
  have P0 : ∀ s : Finset ℕ, 0 < ∏ j ∈ s, ((m j : ℝ) + 1) := fun s => prod_pos fun j _ => by positivity
  -- the product splits at i
  have sp : ∏ j ∈ (range (L + 1)).erase i, ((m j : ℝ) + 1) = (∏ j ∈ range i, ((m j : ℝ) + 1)) * pr (fun u => (m u : ℝ)) (L - i) i := by
    have e1 := mul_prod_erase (range (L + 1)) (fun j => (m j : ℝ) + 1) (mem_range.2 (by omega : i < L + 1))
    have e2 := prod_range_add (fun j => (m j : ℝ) + 1) (i + 1) (L - i)
    rw [show i + 1 + (L - i) = L + 1 by omega, prod_range_succ _ i, ← pr_prod (fun u => (m u : ℝ))] at e2
    rw [e2] at e1
    exact mul_left_cancel₀ (by linarith [hN i] : (m i : ℝ) + 1 ≠ 0) (by linarith)
  set s := pr (fun u => (m u : ℝ)) (L - i) i with hs
  have s1 : 1 ≤ s := AllK.pr_pos _ hN _ _
  have p0 := P0 (range i)
  rw [sp] at h
  have fin : ∀ (b : Bool) (q : ℝ), ((L - i) % 2 = 0 ↔ b = true) → 0 < q → Reach m S (fun _ => True) ω i True b q → ω < s * q → ∃ q, ω < q ∧ Reach m S (fun _ => True) ω L True true q := fun b q hb hq H h => by
    have := reach_alt m hm hω (L - i) i b q hb hq H
    rw [show i + (L - i) = L by omega] at this; exact ⟨_, h, this⟩
  -- the size with the factor ω/(ω - n)
  have big : ∀ X : ℝ, 0 < X → ω < m i * (X * s + 1) → ∃ q' : ℝ, 0 < q' ∧ (ω - m i) * q' ≤ ω * (m i * X) ∧ ω < s * q' := fun X hX h => by
    have := hN i
    rcases le_or_gt ω (m i) with h' | h'
    · refine ⟨2 * ω, by linarith, ?_, by nlinarith⟩
      have : (ω - m i) * (2 * ω) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have : 0 < ω * (m i * X) := by positivity
      linarith
    · have hd : 0 < ω - m i := by linarith
      refine ⟨ω * (m i * X) / (ω - m i), by positivity, by rw [mul_div_cancel₀ _ hd.ne'], ?_⟩
      rw [mul_div_assoc', lt_div_iff₀ hd]
      have := mul_lt_mul_of_pos_left (by linarith : ω - m i < m i * (X * s)) hω
      linarith
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [prod_range_zero, one_mul] at h
    rcases Nat.mod_two_eq_zero_or_one L with p | p
    · rw [ite_eq_right (by omega), add_zero] at h
      exact fin true (m 0) (by simp; omega) (by linarith [hN 0]) (reach0 m hm hω).2.1 (by linarith)
    · rw [ite_eq_left p] at h
      obtain ⟨q', q1, q2, q3⟩ := big 1 one_pos (by rw [one_mul]; exact h)
      exact fin false q' (by simp; omega) q1 ((reach0 m hm hω).2.2 q' q1 (by rw [mul_one] at q2; exact q2)) q3
  · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    have r := reach_U m hm (S := S) hω t
    have f := r.flip m hm trivial hω _ p0
    rcases Nat.mod_two_eq_zero_or_one L with p | p
    · rw [ite_eq_right (by omega), add_zero] at h
      refine fin _ _ ?_ (by have := hN (t + 1); positivity) f.2.1 (by linarith)
      rcases Nat.mod_two_eq_zero_or_one t with p' | p'
      · rw [decide_eq_true p']; simp; omega
      · rw [decide_eq_false (by omega)]; simp; omega
    · rw [ite_eq_left p] at h
      rcases Nat.lt_or_eq_of_le hi with h1 | h1
      · obtain ⟨q', q1, q2, q3⟩ := big _ p0 h
        refine fin _ q' ?_ q1 (f.2.2 q' q1 q2) q3
        rw [decide_eq_true_iff]; omega
      · -- the last tier, after a negative form
        rw [decide_eq_true (by omega)] at r
        have e : s = 1 := by rw [hs, h1, Nat.sub_self]; rfl
        rw [e, mul_one] at h
        exact fin true _ (by simp; omega) (by have := hN (t + 1); positivity) ((r.fromN m hm (h1 ▸ hS) hω p0).2 true) (by rw [e]; linarith)
end

/-- **Theorem 22 of the paper**: a kinase on the tiers a < b of a path of T tiers -/
theorem Theorem22 (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net22 T a b hab hb n hn).Exact (W22 (fun t => (n t : ℝ)) T (by omega) a b) := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have pW : 0 < W22 (fun t => (n t : ℝ)) T (by omega) a b := by
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => if a ≤ i ∧ i ≤ b then K22 (fun t => (n t : ℝ)) a b i else (n i : ℝ) - 1) (mem_range.2 (by omega : a < T)))
    simp only [le_refl, hab.le, and_self, ite_true, K22]
    have h1 := (prod_ge (fun t => (n t : ℝ)) hN ((Icc a b).erase a)).2 ⟨b, by rw [mem_erase, mem_Icc]; omega⟩
    have h2 := hN a
    split_ifs <;> nlinarith
  refine exact_of _ pW (safe22 T a b hab hb n hn _ pW le_rfl) (fun W hW hlt => ?_)
  have hω : 0 < W + 1 := by linarith
  obtain ⟨i, hi, h⟩ := (Finset.lt_sup'_iff _).1 hlt
  have hi := mem_range.1 hi
  by_cases hc : a ≤ i ∧ i ≤ b
  · rw [ite_eq_left hc] at h; simp only [K22] at h
    have e : ∏ j ∈ (Icc a b).erase i, ((n j : ℝ) + 1) = ∏ j ∈ (range (b - a + 1)).erase (i - a), ((n (a + j) : ℝ) + 1) := by
      symm
      refine prod_bij (fun j _ => a + j) (fun j hj => ?_) (fun j _ j' _ h => by omega) (fun j hj => ?_) (fun _ _ => rfl)
      · rw [mem_erase, mem_range] at hj; rw [mem_erase, mem_Icc]; omega
      · rw [mem_erase, mem_Icc] at hj; exact ⟨j - a, by rw [mem_erase, mem_range]; omega, by omega⟩
    rw [e] at h
    obtain ⟨q, h1, h2⟩ := reach_K (fun t => n (a + t)) (fun t => hn _) (S := fun t => a + t = a ∨ a + t = b) (b - a) (by omega) (.inr (by omega)) hω (i - a) (by omega) (by
      simp only [show a + (i - a) = i by omega]; linarith)
    exact unsafe_shared T _ _ _ n hn _ _ _ (.inr trivial) W hW a b hab.le hb (cfg_span hn hab (.inl rfl) (.inr rfl) q h1 h2)
  · rw [ite_eq_right hc] at h
    exact unsafe_shared T _ _ _ n hn _ _ _ (.inr trivial) W hW i i le_rfl hi (cfg_out hω i (by omega) trivial (by omega) (by linarith))
end EL.Gen.TwoK
