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

/-! ### the unsafe side: a configuration on some tiers extends to all tiers -/

/-- the strict rules on the tiers p .. q -/
structure NS (S : ℕ → Prop) (ω k : ℝ) (dK dU : ℕ → Prop) (l h : ℕ → ℝ) (p q : ℕ) (cK : Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t, p ≤ t → t ≤ q → l t * h t < 0 → cT t
  eK : ∀ t, p ≤ t → t ≤ q → S t → dK t → cK → ((l t + k) * h t < 0 ∨ (h t + k) * l t < 0) → cT t
  sK : ∀ t, p ≤ t → t ≤ q → S t → ¬ dK t → cT t → ((l t + ω * k) * k < 0 ∨ (h t + ω * k) * k < 0) → cK
  eU : ∀ t, p ≤ t → t + 1 ≤ q → dU (t + 1) → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)
  sU : ∀ t, p ≤ t → t + 1 ≤ q → ¬ dU (t + 1) → cT (t + 1) → ((l (t + 1) + ω * h t) * h t < 0 ∨ (h (t + 1) + ω * h t) * h t < 0) → cT t

/-- values on the tiers p .. q for which every law of these tiers is forced; y drives tier p; with a = 0 there is no such enzyme on tier 0 -/
structure Cfg (n : ℕ → ℕ) (S : ℕ → Prop) (a : ℕ) (ω : ℝ) (p q : ℕ) (k y : ℝ) (dK dU : ℕ → Prop) (l h e : ℕ → ℝ) : Prop where
  w : ∀ t, p ≤ t → t ≤ q → ∀ u w : ℝ, u < w → (u ≤ (if t = p then y else h (t - 1)) ∧ (if t = p then y else h (t - 1)) ≤ w) → (u ≤ e t ∧ e t ≤ w) → (S t → u ≤ k ∧ k ≤ w) → |h t - l t| < n t * (w - u)
  se : ∀ t, p ≤ t → t ≤ q → (l t + ω * e t) * e t < 0 ∨ (h t + ω * e t) * e t < 0
  sy : (l p + ω * y) * y < 0 ∨ (h p + ω * y) * y < 0
  hq : h q ≠ 0
  ye : a = 0 → p = 0 → y = e p
  x : ∀ cK cT, NS S ω k dK dU l h p q cK cT → (∀ t, p ≤ t → t ≤ q → cT t) ∧ ((∃ t, p ≤ t ∧ t ≤ q ∧ S t) → cK)

section
variable {n : ℕ → ℕ} {S : ℕ → Prop} {a : ℕ} {ω : ℝ} {p q : ℕ} {k y : ℝ} {dK dU : ℕ → Prop} {l h e : ℕ → ℝ}

/-- K is free as long as it acts on none of the tiers -/
theorem Cfg.free (C : Cfg n S a ω p q k y dK dU l h e) (hs : ¬ ∃ t, p ≤ t ∧ t ≤ q ∧ S t) (k' : ℝ) (dK' : ℕ → Prop) : Cfg n S a ω p q k' y dK' dU l h e :=
  ⟨fun t h1 h2 u w huw a1 a2 _ => C.w t h1 h2 u w huw a1 a2 (fun h => absurd ⟨t, h1, h2, h⟩ hs), C.se, C.sy, C.hq, C.ye,
   fun cK cT N => C.x cK cT ⟨N.m, fun t h1 h2 h => absurd ⟨t, h1, h2, h⟩ hs, fun t h1 h2 h => absurd ⟨t, h1, h2, h⟩ hs, N.eU, N.sU⟩⟩

theorem half_sr (hω : 0 < ω) (z : ℝ) (hz : z ≠ 0) : (z + ω * (-z / (2 * ω))) * (-z / (2 * ω)) < 0 := by
  have h1 : ω * (-z / (2 * ω)) = -z / 2 := by field_simp
  have h2 : (z + -z / 2) * (-z / (2 * ω)) = -(z ^ 2 / (4 * ω)) := by field_simp; ring
  rw [h1, h2]; have := sq_pos_of_ne_zero hz; have : 0 < z ^ 2 / (4 * ω) := by positivity
  linarith

/-- one more tier before p: it is constant -/
theorem Cfg.up' (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) (C : Cfg n S a ω (p + 1) q k y dK dU l h e) (hpq : p + 1 ≤ q)
    (hs : (∃ t, p + 1 ≤ t ∧ t ≤ q ∧ S t) ∨ (k = -y / (2 * ω) ∧ ¬ dK p)) :
    Cfg n S a ω p q k (-y / (2 * ω)) dK (fun t => t ≠ p + 1 ∧ dU t) (Function.update l p y) (Function.update h p y) (Function.update e p (-y / (2 * ω))) := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, p + 1 ≤ u → Function.update f p z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f p z p = z := fun f z => Function.update_self _ _ _
  have y0 : y ≠ 0 := by rintro rfl; rcases C.sy with h | h <;> simp at h
  have hv := half_sr hω y y0
  refine ⟨fun t h1 h2 u w huw a1 a2 a3 => ?_, fun t h1 h2 => ?_, Or.inl (by rw [g']; exact hv), by rw [g _ _ q hpq]; exact C.hq, fun _ _ => (g' _ _).symm, fun cK cT N => ?_⟩
  · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    · rw [g _ _ t h3, g _ _ t h3]; rw [g _ _ t h3] at a2
      refine C.w t h3 h2 u w huw ?_ a2 a3
      rw [ite_eq_right (by omega)] at a1
      by_cases h4 : t = p + 1
      · subst h4; rw [show p + 1 - 1 = p by omega, g'] at a1; simpa using a1
      · rw [ite_eq_right h4]; rwa [g _ _ (t - 1) (by omega)] at a1
    · rw [g', g', sub_self, abs_zero]; have : (1 : ℝ) ≤ n p := by exact_mod_cast hn p
      exact mul_pos (by linarith) (by linarith)
  · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
    · rw [g _ _ t h3, g _ _ t h3, g _ _ t h3]; exact C.se t h3 h2
    · rw [g', g']; exact Or.inl hv
  · have r := C.x cK cT ⟨fun t h1 h2 h => N.m t (by omega) h2 (by rwa [g _ _ t h1, g _ _ t h1]), fun t h1 h2 hS hd hc h => N.eK t (by omega) h2 hS hd hc (by rwa [g _ _ t h1, g _ _ t h1]),
      fun t h1 h2 hS hd hc h => N.sK t (by omega) h2 hS hd hc (by rwa [g _ _ t h1, g _ _ t h1]),
      fun t h1 h2 hd hc h => N.eU t (by omega) h2 ⟨by omega, hd⟩ hc (by rwa [g _ _ t h1, g _ _ (t + 1) (by omega), g _ _ (t + 1) (by omega)]),
      fun t h1 h2 hd hc h => N.sU t (by omega) h2 (fun hh => hd hh.2) hc (by rwa [g _ _ t h1, g _ _ (t + 1) (by omega), g _ _ (t + 1) (by omega)])⟩
    have cp : cT p := N.sU p le_rfl hpq (fun hh => hh.1 rfl) (r.1 (p + 1) le_rfl hpq) (by rw [g', g _ _ (p + 1) le_rfl, g _ _ (p + 1) le_rfl]; exact C.sy)
    refine ⟨fun t h1 h2 => ?_, fun ⟨t, h1, h2, h3⟩ => ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h3 | rfl; exacts [r.1 t h3 h2, cp]
    · rcases hs with hs | ⟨hk, hd⟩
      · exact r.2 hs
      · rcases Nat.lt_or_eq_of_le h1 with h4 | rfl
        · exact r.2 ⟨t, h4, h2, h3⟩
        · exact N.sK p le_rfl h2 h3 hd cp (Or.inl (by rw [g', hk]; exact hv))

/-- one more tier after q: it is constant -/
theorem Cfg.down' (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) (C : Cfg n S a ω p q k y dK dU l h e) (hpq : p ≤ q)
    (hs : (∃ t, p ≤ t ∧ t ≤ q ∧ S t) ∨ (k = -(-h q / 2) / (2 * ω) ∧ ¬ dK (q + 1))) :
    Cfg n S a ω p (q + 1) k y dK (fun t => t = q + 1 ∨ dU t) (Function.update l (q + 1) (-h q / 2)) (Function.update h (q + 1) (-h q / 2)) (Function.update e (q + 1) (-(-h q / 2) / (2 * ω))) := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, u ≤ q → Function.update f (q + 1) z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f (q + 1) z (q + 1) = z := fun f z => Function.update_self _ _ _
  have z0 : -h q / 2 ≠ 0 := by have := C.hq; intro hh; apply this; linarith
  have hv := half_sr hω _ z0
  refine ⟨fun t h1 h2 u w huw a1 a2 a3 => ?_, fun t h1 h2 => ?_, by rw [g _ _ p hpq, g _ _ p hpq]; exact C.sy, by rw [g']; exact z0, fun h1 h2 => by rw [g _ _ p hpq]; exact C.ye h1 h2, fun cK cT N => ?_⟩
  · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · have h3 : t ≤ q := by omega
      rw [g _ _ t h3, g _ _ t h3]; rw [g _ _ t h3] at a2; rw [g _ _ (t - 1) (by omega)] at a1
      exact C.w t h1 h3 u w huw a1 a2 a3
    · rw [g', g', sub_self, abs_zero]; have : (1 : ℝ) ≤ n (q + 1) := by exact_mod_cast hn _
      exact mul_pos (by linarith) (by linarith)
  · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · have h3 : t ≤ q := by omega
      rw [g _ _ t h3, g _ _ t h3, g _ _ t h3]; exact C.se t h1 h3
    · rw [g', g']; exact Or.inl hv
  · have r := C.x cK cT ⟨fun t h1 h2 h => N.m t h1 (by omega) (by rwa [g _ _ t h2, g _ _ t h2]), fun t h1 h2 hS hd hc h => N.eK t h1 (by omega) hS hd hc (by rwa [g _ _ t h2, g _ _ t h2]),
      fun t h1 h2 hS hd hc h => N.sK t h1 (by omega) hS hd hc (by rwa [g _ _ t h2, g _ _ t h2]),
      fun t h1 h2 hd hc h => N.eU t h1 (by omega) (Or.inr hd) hc (by rwa [g _ _ t (by omega), g _ _ (t + 1) h2, g _ _ (t + 1) h2]),
      fun t h1 h2 hd hc h => N.sU t h1 (by omega) (fun hh => hh.elim (by omega) hd) hc (by rwa [g _ _ t (by omega), g _ _ (t + 1) h2, g _ _ (t + 1) h2])⟩
    have cq : cT (q + 1) := N.eU q hpq le_rfl (Or.inl rfl) (r.1 q hpq le_rfl) (Or.inl (by
      rw [g', g', g _ _ q le_rfl]; have := sq_pos_of_ne_zero C.hq; nlinarith))
    refine ⟨fun t h1 h2 => ?_, fun ⟨t, h1, h2, h3⟩ => ?_⟩
    · rcases Nat.lt_or_eq_of_le h2 with h3 | rfl; exacts [r.1 t h1 (by omega), cq]
    · rcases hs with hs | ⟨hk, hd⟩
      · exact r.2 hs
      · rcases Nat.lt_or_eq_of_le h2 with h4 | rfl
        · exact r.2 ⟨t, h1, by omega, h3⟩
        · exact N.sK (q + 1) h1 le_rfl h3 hd cq (Or.inl (by rw [g', hk]; exact hv))
end

/-- there are such values on the tiers p .. q -/
def HasCfg (n : ℕ → ℕ) (S : ℕ → Prop) (a : ℕ) (ω : ℝ) (p q : ℕ) : Prop := ∃ k y dK dU l h e, Cfg n S a ω p q k y dK dU l h e

theorem HasCfg.up {n : ℕ → ℕ} {S : ℕ → Prop} {a : ℕ} {ω : ℝ} (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) {q : ℕ} (p : ℕ) (hpq : p ≤ q) (H : HasCfg n S a ω p q) : HasCfg n S a ω 0 q := by
  induction p with
  | zero => exact H
  | succ p ih =>
    obtain ⟨k, y, dK, dU, l, h, e, C⟩ := H
    refine ih (by omega) ?_
    by_cases hs : ∃ t, p + 1 ≤ t ∧ t ≤ q ∧ S t
    · exact ⟨_, _, _, _, _, _, _, C.up' hn hω hpq (Or.inl hs)⟩
    · exact ⟨_, _, _, _, _, _, _, (C.free hs _ (fun _ => False)).up' hn hω hpq (Or.inr ⟨rfl, id⟩)⟩

theorem HasCfg.down {n : ℕ → ℕ} {S : ℕ → Prop} {a : ℕ} {ω : ℝ} (hn : ∀ t, 1 ≤ n t) (hω : 0 < ω) {p q : ℕ} (hpq : p ≤ q) (H : HasCfg n S a ω p q) (d : ℕ) : HasCfg n S a ω p (q + d) := by
  induction d with
  | zero => exact H
  | succ d ih =>
    obtain ⟨k, y, dK, dU, l, h, e, C⟩ := ih
    show HasCfg n S a ω p (q + d + 1)
    by_cases hs : ∃ t, p ≤ t ∧ t ≤ q + d ∧ S t
    · exact ⟨_, _, _, _, _, _, _, C.down' hn hω (by omega) (Or.inl hs)⟩
    · exact ⟨_, _, _, _, _, _, _, (C.free hs _ (fun _ => False)).down' hn hω (by omega) (Or.inr ⟨rfl, id⟩)⟩

/-- **values on some tiers give values on the network** -/
theorem unsafe22 (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : 0 < W) (p q : ℕ) (hpq : p ≤ q) (hq : q < T)
    (H : HasCfg n (fun t => t = a ∨ t = b) a (W + 1) p q) :
    ∃ (z : (net22 T a b hab hb n hn).Free → ℝ) (d : Fin T → (net22 T a b hab hb n hn).Free → Prop), (net22 T a b hab hb n hn).Kin z ∧ (∀ l, (net22 T a b hab hb n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  have hω : 0 < W + 1 := by linarith
  have H1 := (H.up hn hω p hpq).down hn hω (Nat.zero_le q) (T - 1 - q)
  rw [show q + (T - 1 - q) = T - 1 by omega] at H1
  obtain ⟨k, y, dK, dU, l, h, e, C⟩ := H1
  have mK : ∀ t, t = a ∨ t = b → (.inl none : Enz T a) ∈ ext22 T a b t := fun t ht => (mem_ext22 _ _ _ _ _).2 (Or.inl ⟨rfl, ht⟩)
  have mP : ∀ t (ht : t < T), (.inl (some ⟨t, ht⟩) : Enz T a) ∈ ext22 T a b t := fun t ht => (mem_ext22 _ _ _ _ _).2 (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
  have mE : ∀ x, (.inr x : Enz T a) ∈ ext22 T a b 0 := fun x => (mem_ext22 _ _ _ _ _).2 (Or.inr (Or.inr ⟨rfl, x, rfl⟩))
  refine path_unsafeU (by omega) W (fun j => match j with
    | .inl none => k
    | .inl (some s) => e s.1
    | .inr _ => y) l h (fun t j => j = .inl none ∧ dK t) dU (fun t ht u w huw hE hU => ?_) (fun cE cT N => ?_)
  · have h2 := hE _ (mP t ht)
    refine C.w t (Nat.zero_le _) (by omega) u w huw ?_ h2 (fun hs => hE _ (mK t hs))
    by_cases h0 : t = 0
    · subst h0; rw [ite_eq_left rfl]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · rw [C.ye ha rfl]; exact h2
      · exact hE _ (mE ⟨(), ha⟩)
    · rw [ite_eq_right h0]; exact hU (by omega)
  · have r := C.x (cE (.inl none)) cT ⟨fun t _ h2 h => N.m t (by omega) h, fun t _ h2 hS hd hc h => N.e t (by omega) _ (mK t hS) ⟨rfl, hd⟩ hc h,
      fun t _ h2 hS hd hc h => N.s t (by omega) _ (mK t hS) (fun hh => hd hh.2) hc h, fun t _ h2 hd hc h => N.eU t (by omega) hd hc h, fun t _ h2 hd hc h => N.sU t (by omega) hd hc h⟩
    refine ⟨fun j => ?_, fun t ht => r.1 t (Nat.zero_le _) (by omega)⟩
    rcases j with (_ | s) | x
    · exact r.2 ⟨a, Nat.zero_le _, by omega, Or.inl rfl⟩
    · exact N.s s.1 s.2 _ (mP s.1 s.2) (by simp) (r.1 _ (Nat.zero_le _) (by omega)) (C.se _ (Nat.zero_le _) (by omega))
    · exact N.s 0 (by omega) _ (mE x) (by simp) (r.1 _ (Nat.zero_le _) (by omega)) C.sy

/-- a tier with more than W + 1 sites, outside the span -/
theorem cfg_out {n : ℕ → ℕ} {S : ℕ → Prop} {a : ℕ} {ω : ℝ} (hω : 0 < ω) (t : ℕ) (hS : ¬ S t) (ht : a = 0 → t ≠ 0) (h : ω < n t) : HasCfg n S a ω t t := by
  obtain ⟨c, c1, c2⟩ := exists_between ((div_lt_one (by linarith : (0 : ℝ) < n t)).2 h)
  have c0 : 0 < c := (div_pos hω (by linarith)).trans c1
  rw [div_lt_iff₀ (by linarith)] at c1
  have e1 : ω * (c / ω) = c := by field_simp
  have p0 : 0 < c / ω := div_pos c0 hω
  refine ⟨0, -(c / ω), fun _ => True, fun _ => True, fun _ => -1, fun _ => 1, fun _ => c / ω, ⟨fun s h1 h2 u w huw a1 a2 _ => ?_, fun s _ _ => Or.inl (by rw [e1]; nlinarith), Or.inr (by rw [show 1 + ω * -(c / ω) = 1 - c by rw [mul_neg, e1]; ring]; nlinarith), one_ne_zero, fun h1 h2 => absurd h2 (ht h1),
    fun cK cT N => ⟨fun s h1 h2 => N.m s h1 h2 (by norm_num), fun ⟨s, h1, h2, h3⟩ => absurd h3 (by obtain rfl : s = t := by omega
                                                                                                   exact hS)⟩⟩⟩
  obtain rfl : s = t := by omega
  rw [ite_eq_left rfl] at a1
  have h3 : 2 < n s * (2 * (c / ω)) := by
    have : n s * (2 * (c / ω)) = 2 * (c * n s) / ω := by ring
    rw [this, lt_div_iff₀ hω]; linarith
  have h4 : (n s : ℝ) * (2 * (c / ω)) ≤ n s * (w - u) := mul_le_mul_of_nonneg_left (by linarith [a1.1, a2.2]) (by linarith)
  norm_num; linarith

/-- a reached value above W + 1 on the last tier of the span -/
theorem cfg_span {n : ℕ → ℕ} (hn : ∀ t, 1 ≤ n t) {a b : ℕ} (hab : a < b) {ω : ℝ} (q : ℝ) (hq : ω < q)
    (H : AllK.Reach (fun t => n (a + t)) (fun t => t = b - a) ω (b - a) True true q) : HasCfg n (fun t => t = a ∨ t = b) a ω a b := by
  obtain ⟨x, hx, l, h, e, R⟩ := H ω hq
  have hN : ∀ u, (0 : ℝ) < n u := fun u => by exact_mod_cast hn u
  have ab : ∀ u w p q : ℝ, u ≤ p ∧ p ≤ w → u ≤ q ∧ q ≤ w → |p - q| ≤ w - u := fun u w p q a b => abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  have top : h (b - a) = -x := by have := R.top; simpa using this
  obtain ⟨i, hi, h1, h2⟩ := R.m trivial
  have hhq : h (b - a) ≠ 0 := by
    rcases Nat.lt_or_eq_of_le hi with h3 | h3
    · have := h2 (b - a - 1) (by omega) (by omega); rw [show b - a - 1 + 1 = b - a by omega] at this
      intro h0; rw [h0] at this; simp at this
    · rw [← h3]; intro h0; rw [h0] at h1; simp at h1
  refine ⟨1, e 0, fun t => t ≠ b, fun _ => True, fun t => l (t - a), fun t => h (t - a), fun t => e (t - a), ⟨fun t t1 t2 u w huw a1 a2 a3 => ?_, fun t t1 t2 => Or.inr (R.s _ (by omega)), Or.inr (by simpa using R.s 0 (Nat.zero_le _)), hhq, fun _ _ => by simp, fun cK cT N => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le t1 with h0 | rfl
    · rw [ite_eq_right (by omega)] at a1
      have k := R.w (t - a - 1) (by omega)
      simp only [show t - a - 1 + 1 = t - a by omega, show a + (t - a) = t by omega, show t - 1 - a = t - a - 1 by omega] at k a1
      rcases k with ⟨hS, k⟩ | k
      · exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w _ 1 a1 (a3 (Or.inr (by omega)))) (hN _).le)
      · exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w _ _ a1 a2) (hN _).le)
    · have k := R.w0; simp only [Nat.sub_self, Nat.add_zero] at k a2 ⊢
      exact k.trans_le (mul_le_mul_of_nonneg_left (ab u w 1 _ (a3 (Or.inl rfl)) a2) (hN _).le)
  · have sh : ∀ t, a + t - a = t := fun t => by omega
    have sh' : ∀ t, a + t + 1 - a = t + 1 := fun t => by omega
    have Ti : cT (a + i) := N.m (a + i) (by omega) (by omega) (by simp only [sh]; exact h1)
    have up : ∀ t, i ≤ t → t ≤ b - a → cT (a + t) := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base => intro _; exact Ti
      | succ t hit ih => intro ht; exact N.eU (a + t) (by omega) (by omega) trivial (ih (by omega)) (Or.inl (by simp only [sh, sh']; exact h2 t (by omega) hit))
    have hK : cK := N.sK b (by omega) le_rfl (Or.inr rfl) (by simp) (by have := up (b - a) hi le_rfl; rwa [show a + (b - a) = b by omega] at this) (Or.inr (by rw [top]; linarith))
    have all : ∀ t ≤ b - a, cT (a + t) := by
      intro t
      induction t with
      | zero =>
        intro _
        rcases R.c0 with h | ⟨_, h⟩
        · exact N.eK a le_rfl hab.le (Or.inl rfl) (by omega) hK (Or.inl (by simpa using h))
        · exact N.m a le_rfl hab.le (by simpa using h)
      | succ t ih =>
        intro ht
        rcases R.c t (by omega) with h | ⟨_, h⟩
        · exact N.eU (a + t) (by omega) (by omega) trivial (ih (by omega)) (Or.inl (by simp only [sh, sh']; exact h))
        · exact N.m (a + (t + 1)) (by omega) (by omega) (by simp only [sh]; exact h)
    exact ⟨fun t t1 t2 => by have := all (t - a) (by omega); rwa [show a + (t - a) = t by omega] at this, fun _ => hK⟩

section
variable (m : ℕ → ℕ) (hm : ∀ t, 1 ≤ m t) {S : ℕ → Prop} {ω : ℝ}
include hm

/-- alternating signs from tier 0 -/
theorem reach_U (hω : 0 < ω) (t : ℕ) : AllK.Reach m S ω t False (decide (t % 2 = 0)) (∏ j ∈ range (t + 1), ((m j : ℝ) + 1)) := by
  have P0 : ∀ s : Finset ℕ, 0 < ∏ j ∈ s, ((m j : ℝ) + 1) := fun s => prod_pos fun j _ => by positivity
  induction t with
  | zero => have := (AllK.reach0 m hm (S := S) hω).1; rw [prod_range_one, add_comm]; exact this
  | succ t ih =>
    have := (ih.flip m hm hω _ (P0 _)).1
    rw [prod_range_succ, mul_comm]
    convert this using 1
    rcases Nat.mod_two_eq_zero_or_one t with p | p
    · rw [decide_eq_true p, decide_eq_false (by omega : ¬ (t + 1) % 2 = 0)]; rfl
    · rw [decide_eq_false (by omega : ¬ t % 2 = 0), decide_eq_true (by omega : (t + 1) % 2 = 0)]; rfl

/-- alternating signs to the last tier -/
theorem reach_alt (hω : 0 < ω) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → 0 < q → AllK.Reach m S ω t True b q →
    AllK.Reach m S ω (t + k) True true (AllK.pr (fun u => (m u : ℝ)) k t * q) := by
  induction k with
  | zero => intro t b q hb _ H; have : b = true := hb.1 rfl; subst this; simpa [AllK.pr] using H
  | succ k ih =>
    intro t b q hb hq H
    have := ih (t + 1) (!b) _ (by cases b <;> simp at hb ⊢ <;> omega) (by positivity) (H.flip m hm hω _ hq).1
    rw [show t + (k + 1) = t + 1 + k by omega, AllK.pr]
    convert this using 1; ring

/-- **every form K_i is reached** -/
theorem reach_K (L : ℕ) (hL : 1 ≤ L) (hS : S L) (hω : 0 < ω) (i : ℕ) (hi : i ≤ L)
    (h : ω < m i * (∏ j ∈ (range (L + 1)).erase i, ((m j : ℝ) + 1) + if L % 2 = 1 then 1 else 0)) : ∃ q, ω < q ∧ AllK.Reach m S ω L True true q := by
  have hN : ∀ u, (1 : ℝ) ≤ m u := fun u => by exact_mod_cast hm u
  have P0 : ∀ s : Finset ℕ, 0 < ∏ j ∈ s, ((m j : ℝ) + 1) := fun s => prod_pos fun j _ => by positivity
  -- the product splits at i
  have sp : ∏ j ∈ (range (L + 1)).erase i, ((m j : ℝ) + 1) = (∏ j ∈ range i, ((m j : ℝ) + 1)) * AllK.pr (fun u => (m u : ℝ)) (L - i) i := by
    have e1 := mul_prod_erase (range (L + 1)) (fun j => (m j : ℝ) + 1) (mem_range.2 (by omega : i < L + 1))
    have e2 := prod_range_add (fun j => (m j : ℝ) + 1) (i + 1) (L - i)
    rw [show i + 1 + (L - i) = L + 1 by omega, prod_range_succ _ i, ← pr_prod (fun u => (m u : ℝ))] at e2
    rw [e2] at e1
    exact mul_left_cancel₀ (by linarith [hN i] : (m i : ℝ) + 1 ≠ 0) (by linarith)
  set s := AllK.pr (fun u => (m u : ℝ)) (L - i) i with hs
  have s1 : 1 ≤ s := AllK.pr_pos _ hN _ _
  have p0 := P0 (range i)
  rw [sp] at h
  have fin : ∀ (b : Bool) (q : ℝ), ((L - i) % 2 = 0 ↔ b = true) → 0 < q → AllK.Reach m S ω i True b q → ω < s * q → ∃ q, ω < q ∧ AllK.Reach m S ω L True true q := fun b q hb hq H h => by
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
      exact fin true (m 0) (by simp; omega) (by linarith [hN 0]) (AllK.reach0 m hm hω).2.1 (by linarith)
    · rw [ite_eq_left p] at h
      obtain ⟨q', q1, q2, q3⟩ := big 1 one_pos (by rw [one_mul]; exact h)
      exact fin false q' (by simp; omega) q1 ((AllK.reach0 m hm hω).2.2 q' q1 (by rw [mul_one] at q2; exact q2)) q3
  · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    have r := reach_U m hm (S := S) hω t
    have f := r.flip m hm hω _ p0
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
    obtain ⟨q, h1, h2⟩ := reach_K (fun t => n (a + t)) (fun t => hn _) (S := fun t => t = b - a) (b - a) (by omega) rfl hω (i - a) (by omega) (by
      simp only [show a + (i - a) = i by omega]; linarith)
    exact unsafe22 T a b hab hb n hn W hW a b hab.le hb (cfg_span hn hab q h1 h2)
  · rw [ite_eq_right hc] at h
    exact unsafe22 T a b hab hb n hn W hW i i le_rfl hi (cfg_out hω i (by omega) (by omega) (by linarith))
end EL.Gen.TwoK
