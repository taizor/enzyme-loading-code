/-
  **Theorem 22 of the paper: a kinase K on two tiers a < b of a path**, in addition to the top forms of the tiers above them.
-/
import EnzymeLoadingLean.TwoKSafe
import EnzymeLoadingLean.AllK

set_option Elab.async false

namespace EL.Gen.TwoK
open Finset

/-! ### the threshold -/

/-- K_i of the paper on the span a .. b: n_i (∏_{j ≠ i} (n_j + 1) + ε) - 1, with ε = 1 for an even number of tiers in the span and 0 for an odd one -/
noncomputable def K22 (n : ℕ → ℝ) (a b i : ℕ) : ℝ := n i * (∏ j ∈ (Icc a b).erase i, (n j + 1) + if (b - a) % 2 = 1 then 1 else 0) - 1
/-- **W\* of Theorem 22** for T tiers: K_i on the span and n_t - 1 outside -/
noncomputable def W22 (n : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (a b : ℕ) : ℝ :=
  (range T).sup' ⟨0, mem_range.2 hT⟩ (fun i => if a ≤ i ∧ i ≤ b then K22 n a b i else n i - 1)

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)

theorem pr_prod (k t : ℕ) : AllK.pr n k t = ∏ j ∈ range k, (n (t + 1 + j) + 1) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [AllK.pr, ih, prod_range_succ', mul_comm]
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
  let Q : ℕ → ℝ := fun t => AllK.pr n (L - t) t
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

/-! ### the network -/

/-- the external enzymes: `inl none` = K, `inl (some t)` = the phosphatase of tier t, `inr _` = the kinase of tier 0, present if a > 0 only -/
abbrev Enz (T a : ℕ) : Type := Option (Fin T) ⊕ {_x : Unit // 0 < a}

open Classical in
noncomputable def ext22 (T a b : ℕ) : ℕ → Finset (Enz T a) := fun t =>
  univ.filter fun e => (e = .inl none ∧ (t = a ∨ t = b)) ∨ (∃ s : Fin T, s.1 = t ∧ e = .inl (some s)) ∨ (t = 0 ∧ ∃ x, e = .inr x)

theorem mem_ext22 (T a b t : ℕ) (e : Enz T a) : e ∈ ext22 T a b t ↔ (e = .inl none ∧ (t = a ∨ t = b)) ∨ (∃ s : Fin T, s.1 = t ∧ e = .inl (some s)) ∨ (t = 0 ∧ ∃ x, e = .inr x) := by
  simp [ext22]

/-- T tiers, K on the tiers a < b < T -/
noncomputable def net22 (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path T n (ext22 T a b) hn
  ⟨.inl (some ⟨0, by omega⟩), (mem_ext22 _ _ _ _ _).2 (Or.inr (Or.inl ⟨_, rfl, rfl⟩))⟩
  (fun e => match e with
    | .inl none => ⟨a, by omega, (mem_ext22 _ _ _ _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    | .inl (some s) => ⟨s.1, s.2, (mem_ext22 _ _ _ _ _).2 (Or.inr (Or.inl ⟨s, rfl, rfl⟩))⟩
    | .inr x => ⟨0, by omega, (mem_ext22 _ _ _ _ _).2 (Or.inr (Or.inr ⟨rfl, x, rfl⟩))⟩)

section
variable (n : ℕ → ℕ) (T a b : ℕ) (W : ℝ)

/-- the phosphatase of tier t, and the kinase of tier 0 -/
def ph (v : Enz T a → ℝ) (t : ℕ) : ℝ := if h : t < T then v (.inl (some ⟨t, h⟩)) else 0
def k0 (v : Enz T a → ℝ) : ℝ := if h : 0 < a then v (.inr ⟨(), h⟩) else ph T a v 0

theorem facts (hT : 0 < T) (Kz : Prop) (v : Enz T a → ℝ) (lo hi c : ℕ → ℝ) (H : PTest T n (ext22 T a b) W v lo hi c) :
    NT T (fun t => (n t : ℝ)) (W + 1) (fun t => t = a ∨ t = b) Kz (v (.inl none)) (k0 T a v) (ph T a v) lo hi c := by
  have ev : ∀ t (ht : t < T), ph T a v t = v (.inl (some ⟨t, ht⟩)) := fun t ht => dite_eq_left ht
  have ek : ∀ x, k0 T a v = v (.inr x) := fun x => dite_eq_left x.2
  have own := H.2 (fun e => match e with
      | .inl none => True
      | .inl (some s) => Sr (W + 1) (lo s.1) (hi s.1) (v (.inl (some s)))
      | .inr x => Sr (W + 1) (lo 0) (hi 0) (v (.inr x))) (fun _ => True)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun t ht e he _ h => by
      rcases (mem_ext22 _ _ _ _ _).1 he with ⟨rfl, _⟩ | ⟨s, rfl, rfl⟩ | ⟨rfl, x, rfl⟩
      exacts [trivial, h, h], fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  have he : ∀ t < T, Sr (W + 1) (lo t) (hi t) (ph T a v t) := fun t ht => by rw [ev t ht]; exact own.1 (.inl (some ⟨t, ht⟩))
  refine ⟨H.1.mem, fun u w huw h1 h2 h3 => H.1.width 0 hT u w huw (fun e he => ?_) (fun h => absurd h (lt_irrefl _)), fun t ht u w huw h1 h2 h3 => H.1.width (t + 1) ht u w huw (fun e he => ?_) (fun _ => h1), he, ?_, fun cK cT C => ?_⟩
  · rcases (mem_ext22 _ _ _ _ _).1 he with ⟨rfl, h⟩ | ⟨s, h, rfl⟩ | ⟨_, x, rfl⟩
    · exact h3 h
    · rw [ev 0 hT] at h2; obtain rfl : s = ⟨0, hT⟩ := Fin.ext h
      exact h2
    · rw [ek x] at h1; exact h1
  · rcases (mem_ext22 _ _ _ _ _).1 he with ⟨rfl, h⟩ | ⟨s, h, rfl⟩ | ⟨h, _⟩
    · exact h3 h
    · rw [ev _ ht] at h2; obtain rfl : s = ⟨t + 1, ht⟩ := Fin.ext h
      exact h2
    · omega
  · by_cases h : 0 < a
    · rw [ek ⟨(), h⟩]; exact own.1 (.inr ⟨(), h⟩)
    · rw [show k0 T a v = ph T a v 0 from dite_eq_right h]; exact he 0 hT
  · have r := H.2 (fun e => match e with
        | .inl none => cK
        | .inl (some s) => cT s.1
        | .inr _ => cT 0) cT
      ⟨C.m, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, C.eU, C.sU⟩
    · exact ⟨r.1 (.inl none), r.2⟩
    · rcases (mem_ext22 _ _ _ _ _).1 he with ⟨rfl, h⟩ | ⟨s, rfl, rfl⟩ | ⟨rfl, x, rfl⟩
      exacts [C.eK t ht h h1 h2, h1, h1]
    · rcases (mem_ext22 _ _ _ _ _).1 he with ⟨rfl, h⟩ | ⟨s, rfl, rfl⟩ | ⟨rfl, x, rfl⟩
      exacts [C.sK t ht h h1 h2, h1, h1]
end

/-- removing the last tiers -/
theorem drop_lasts {n : ℕ → ℝ} {ω : ℝ} {S : ℕ → Prop} {k y : ℝ} {e lo hi c : ℕ → ℝ} (hn : ∀ t, 1 ≤ n t) (b : ℕ) (d : ℕ) (hω : ∀ t, b < t → t ≤ b + d → n t ≤ ω) (hS : ∀ t, b < t → ¬ S t)
    (H : NT (b + 1 + d) n ω S False k y e lo hi c) : NT (b + 1) n ω S False k y e lo hi c := by
  induction d with
  | zero => exact H
  | succ d ih =>
    refine ih (fun t h1 h2 => hω t h1 (by omega)) ?_
    have := NT.drop_last (T := b + d) (by rw [show b + d + 2 = b + 1 + (d + 1) by omega]; exact H) (hn _) (hω _ (by omega) (by omega)) (fun h => absurd h (hS _ (by omega)))
    rwa [show b + 1 + d = b + d + 1 by omega]

/-- removing the first tiers -/
theorem drop_firsts {ω : ℝ} {k : ℝ} (L a : ℕ) : ∀ {n : ℕ → ℝ} {S : ℕ → Prop} {y : ℝ} {e lo hi c : ℕ → ℝ}, (∀ t, 1 ≤ n t) → (∀ t < a, n t ≤ ω) → (∀ t < a, ¬ S t) →
    NT (a + L + 1) n ω S False k y e lo hi c → ∃ y', NT (L + 1) (fun t => n (a + t)) ω (fun t => S (a + t)) False k y' (fun t => e (a + t)) (fun t => lo (a + t)) (fun t => hi (a + t)) (fun t => c (a + t)) := by
  induction a with
  | zero => intro n S y e lo hi c _ _ _ H; simp only [Nat.zero_add] at H ⊢; exact ⟨y, H⟩
  | succ a ih =>
    intro n S y e lo hi c hn hω hS H
    have h := NT.drop_first (T := a + L) (by rw [show a + L + 2 = a + 1 + L + 1 by omega]; exact H) (hn 0) (hω 0 (by omega)) (hS 0 (by omega))
    obtain ⟨y', h'⟩ := ih (n := fun t => n (t + 1)) (fun t => hn _) (fun t ht => hω _ (by omega)) (fun t ht => hS _ (by omega)) h
    refine ⟨y', ?_⟩
    simpa only [show ∀ t, a + t + 1 = a + 1 + t from fun t => by omega] using h'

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
  refine path_safe _ hW (fun v lo hi c hd hc => ?_)
  have H : PTest T n (ext22 T a b) W v lo hi c := ⟨hd, hc⟩
  have v0 : v (.inl none) = 0 := by
    refine normalize n W (fun _ => True) (.inl none) (fun v lo hi c H hv _ => ?_) (fun _ _ _ h => h) v lo hi c H trivial
    have F := facts n T a b W (by omega) False v lo hi c H
    rw [hv] at F
    have F1 := drop_lasts (S := fun t => t = a ∨ t = b) hN b (T - (b + 1)) (fun t h1 h2 => out t (by omega) (by omega)) (fun t h1 h2 => by omega) (by rw [show b + 1 + (T - (b + 1)) = T by omega]; exact F)
    obtain ⟨y', F2⟩ := drop_firsts (S := fun t => t = a ∨ t = b) (b - a) a hN (fun t ht => out t (by omega) (by omega)) (fun t h1 h2 => by omega) (by rw [show a + (b - a) + 1 = b + 1 by omega]; exact F1)
    exact core F2 (fun t => by omega) (by omega) (fun t => hN _) D
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  obtain ⟨z1, z2⟩ := NT.zero hN T' inn trivial v0 (facts n (T' + 1) a b W (by omega) True v lo hi c H)
  refine ⟨fun e => ?_, fun t ht => ⟨(z2 t ht).1, (z2 t ht).2.1⟩⟩
  rcases e with (_ | s) | x
  · exact v0
  · have := (z2 s.1 s.2).2.2; rwa [show ph (T' + 1) a v s.1 = v (.inl (some s)) from dite_eq_left s.2] at this
  · rwa [show k0 (T' + 1) a v = v (.inr x) from dite_eq_left x.2] at z1
end EL.Gen.TwoK
