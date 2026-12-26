/-
  **Theorem 20 of the paper** (with Theorems 18 and 19 as T = 2, 3): one phosphatase on every tier of a path of T ≥ 2 tiers.
-/
import EnzymeLoadingLean.OnePSafe

set_option Elab.async false

namespace EL.Gen
open Finset

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) {ω : ℝ}

include hn in
/-- before a tier of both signs -/
theorem reach_q (hω : 0 < ω) (t : ℕ) : Reach n (fun _ => True) (fun _ => False) ω t False true (1 + (qp (fun u => (n u : ℝ)) t).1) ∧
    (1 ≤ t → Reach n (fun _ => True) (fun _ => False) ω t False false (1 + (qp (fun u => (n u : ℝ)) t).2) ∧ 0 < (qp (fun u => (n u : ℝ)) t).2) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction t with
  | zero => exact ⟨(reach0 n hn hω).1, fun h => by omega⟩
  | succ t ih =>
    obtain ⟨q1, q2⟩ := qp_ge (fun u => (n u : ℝ)) hN t
    have hN' := hN (t + 1)
    have a := ih.1.fromNN n hn trivial hω (by linarith) id
    have b := (ih.1.fromN n hn trivial hω (by linarith)).1
    refine ⟨?_, fun _ => ⟨by unfold qp; convert b using 1; ring, by unfold qp; positivity⟩⟩
    unfold qp
    rw [← max_add_add_left]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [max_eq_left (by simp [qp]; positivity)]; convert a using 1; ring
    · obtain ⟨p1, p2⟩ := ih.2 h
      refine Reach.max n (by convert a using 1; ring) (by convert (p1.fromPK n hn trivial hω (by linarith)).1 using 1; ring)

include hn in
/-- the first tier of both signs -/
theorem reach_p (hω : 0 < ω) (t : ℕ) (b : Bool) : Reach n (fun _ => True) (fun _ => False) ω (t + 1) True b (pv (fun u => (n u : ℝ)) (t + 1)) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨q1, q2⟩ := qp_ge (fun u => (n u : ℝ)) hN t
  obtain ⟨r1, r2⟩ := reach_q n hn hω t
  have a := (r1.fromN n hn trivial hω (by linarith)).2 b
  have hN' := hN (t + 1)
  rw [show pv (fun u => (n u : ℝ)) (t + 1) = max ((n (t + 1) : ℝ) * ((qp (fun u => (n u : ℝ)) t).1 + 2)) (n (t + 1) * (qp (fun u => (n u : ℝ)) t).2) from rfl]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    rw [max_eq_left (by simp only [qp, mul_zero]; positivity)]; convert a using 1; ring
  · obtain ⟨p1, p2⟩ := r2 h
    exact Reach.max n (by convert a using 1; ring) (by convert (p1.fromPK n hn trivial hω (by linarith)).2 b using 1; ring)

include hn in
/-- alternating signs to the last tier -/
theorem reach_alt (hω : 0 < ω) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → 0 < 1 + q → (b = false → 0 < q) → Reach n (fun _ => True) (fun _ => False) ω t True b (1 + q) →
    Reach n (fun _ => True) (fun _ => False) ω (t + k) True true (1 + alt (fun u => (n u : ℝ)) k t q) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction k with
  | zero => intro t b q hb _ _ H; have : b = true := hb.1 rfl; subst this; exact H
  | succ k ih =>
    intro t b q hb hq hq' H
    have hN' := hN (t + 1)
    rw [show t + (k + 1) = t + 1 + k by omega]; unfold alt
    cases b with
    | true =>
      have p : k % 2 = 1 := by have := hb.2 rfl; omega
      rw [ite_eq_left p]
      have h1 : 0 < ((n (t + 1) : ℝ) + 1) * q + 2 * n (t + 1) := by nlinarith
      exact ih (t + 1) false _ ⟨fun h => by omega, fun h => by cases h⟩ (by linarith) (fun _ => h1) (by convert (H.fromN n hn trivial hω hq).1 using 1; ring)
    | false =>
      have p : k % 2 = 0 := by
        by_contra h; have := hb.1 (by omega); cases this
      rw [ite_eq_right (by omega), add_zero]
      have h0 := hq' rfl
      have h1 : 0 < ((n (t + 1) : ℝ) + 1) * q := by positivity
      exact ih (t + 1) true _ ⟨fun _ => rfl, fun _ => p⟩ (by linarith) (fun h => by cases h) (by convert (H.fromPK n hn trivial hω (by linarith)).1 using 1; ring)
end

/-- the thresholds are large -/
theorem W20_big (n : ℕ → ℝ) (hN : ∀ u, 1 ≤ n u) (L : ℕ) (hL : 1 ≤ L) : n 0 + 1 ≤ W20 n L ∧ ∀ t < L, 3 * n (t + 1) - 1 ≤ W20 n L := by
  obtain ⟨q, pp, R, P, δ, G, r1, r2, r3⟩ := tgt_of_ge n hN L hL _ le_rfl
  have mono : ∀ k t, t + k = L → R t ≤ R L := by
    intro k
    induction k with
    | zero => intro t h; rw [← h]; exact le_rfl
    | succ k ih => intro t h; have := G.Rpos hN t (by omega); have := ih (t + 1) (by omega); linarith
  refine ⟨?_, fun t ht => ?_⟩
  · have h1 := G.Rf 0 hL; have h3 := mono (L - 1) 1 (by omega); have := hN 0; have := hN (0 + 1)
    rw [← r1]; rw [G.q0] at h1; simp only [zero_add] at *; nlinarith
  · have h1 := G.Rf t ht; have h2 := (G.q1 t).1; have h3 := mono (L - (t + 1)) (t + 1) (by omega); have := hN (t + 1)
    rw [← r1]; nlinarith

theorem W20_size (n : ℕ → ℝ) (hN : ∀ u, 1 ≤ n u) (L : ℕ) (hL : 1 ≤ L) : 0 < W20 n L ∧ ∀ t ≤ L, n t ≤ W20 n L := by
  obtain ⟨b0, b⟩ := W20_big n hN L hL
  refine ⟨by have := hN 0; linarith, fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos t with h | h
  · rw [h]; linarith
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have := b s (by omega); have := hN (s + 1); linarith

/-- **the safe side**: tiers 0 .. L with the shared enzyme 1 and no enzyme of their own -/
theorem nt20 {n : ℕ → ℝ} (hN : ∀ u, 1 ≤ n u) (L : ℕ) (hL : 1 ≤ L) {W : ℝ} (hW : W20 n L ≤ W) {S O : ℕ → Prop} (hS : ∀ t ≤ L, S t) (hO : ∀ t ≤ L, ¬ O t)
    {y : ℝ} {e lo hi a : ℕ → ℝ} (F : NT (L + 1) n (W + 1) S O False 1 y e lo hi a) (mix : ∃ t < L + 1, lo t ≤ 0 ∧ 0 ≤ hi t) : False := by
  obtain ⟨q, pp, R, P, δ, G, r1, r2, r3⟩ := tgt_of_ge n hN L hL W hW
  obtain ⟨b0, b⟩ := W20_big n hN L hL
  exact core20 ⟨fun t ht => F.mem t (by omega), fun u w huw h1 h2 => F.w0 u w huw h2 (fun h => absurd h (hO 0 (Nat.zero_le _))) (fun _ => h1),
    fun t ht u w huw h1 h2 => F.w t (by omega) u w huw h2 (fun h => absurd h (hO _ ht)) (fun _ => h1), F.rules.1, F.rules.2, F.hy, mix.imp fun t h => ⟨by omega, h.2⟩⟩ hN
    (fun t ht => by have := b t ht; have := hN (t + 1); linarith) (by linarith) hL G (by linarith) r2 r3

/-- **the unsafe side**: below W* the last tier reaches a value above W + 1 -/
theorem reach20 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (L : ℕ) (hL : 1 ≤ L) (W : ℝ) (hW : 0 < W) (hlt : W < W20 (fun u => (n u : ℝ)) L) :
    ∃ q, W + 1 < q ∧ Reach n (fun _ => True) (fun _ => False) (W + 1) L True true q := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  have hD : 0 < (n 0 : ℝ) ^ 2 * pr (fun u => (n u : ℝ)) L 0 := mul_pos (by have := hN 0; positivity) (pr_pos _ hN _ _)
  have hω0 : 0 < W + 1 := by linarith
  have fin : ∀ (t : ℕ) (b : Bool) (q : ℝ), t ≤ L → ((L - t) % 2 = 0 ↔ b = true) → 0 < 1 + q → (b = false → 0 < q) → Reach n (fun _ => True) (fun _ => False) (W + 1) t True b (1 + q) → W < alt (fun u => (n u : ℝ)) (L - t) t q →
      ∃ q, W + 1 < q ∧ Reach n (fun _ => True) (fun _ => False) (W + 1) L True true q := fun t b q ht h1 h2 h3 H h => by
    have := reach_alt n hn hω0 (L - t) t b q h1 h2 h3 H
    rw [show t + (L - t) = L by omega] at this
    exact ⟨_, by linarith, this⟩
  by_cases hlin : ∃ t ≤ L, (t = 0 → L % 2 = 0) ∧ W < alt (fun u => (n u : ℝ)) (L - t) t (pv (fun u => (n u : ℝ)) t - 1)
  · obtain ⟨t, ht, h0, h⟩ := hlin
    rcases Nat.eq_zero_or_pos t with h4 | h4
    · subst h4
      have := hN 0
      exact fin 0 true _ ht ⟨fun _ => rfl, fun _ => h0 rfl⟩ (by simp only [pv]; linarith) (fun h => by cases h) (by convert (reach0 n hn hω0).2.1 using 1; simp only [pv]; ring) h
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have p : 2 ≤ pv (fun u => (n u : ℝ)) (s + 1) := by
        have := (qp_ge (fun u => (n u : ℝ)) hN s).1; have := hN (s + 1)
        unfold pv; exact le_max_of_le_left (by nlinarith)
      exact fin (s + 1) (decide ((L - (s + 1)) % 2 = 0)) _ ht (by simp) (by linarith) (fun _ => by linarith) (by convert reach_p n hn hω0 s _ using 1; ring) h
  · push Not at hlin
    -- an even number of tiers, and W is below the root R_T
    have h1 := hlin 1 hL (fun h => by omega)
    have h2 : pv (fun u => (n u : ℝ)) 1 - 1 ≤ W := by
      have h3 := (alt_le_iff (fun u => (n u : ℝ)) hN W (L - 1) 1 _).1 h1
      have : ∀ k t, 0 ≤ tg (fun u => (n u : ℝ)) W k t → tg (fun u => (n u : ℝ)) W k t ≤ W := by
        intro k
        induction k with
        | zero => intro t _; exact le_rfl
        | succ k ih =>
          intro t h
          have hp := hN (t + 1)
          unfold tg at h ⊢
          have h5 : 0 ≤ (if k % 2 = 1 then 2 * (n (t + 1) : ℝ) else 0) := by split_ifs <;> linarith
          have h6 : 0 ≤ tg (fun u => (n u : ℝ)) W k (t + 1) := by
            by_contra hc; push Not at hc
            exact absurd h (not_le.2 (div_neg_of_neg_of_pos (by linarith) (by linarith)))
          have h7 := ih (t + 1) h6
          rw [div_le_iff₀ (by linarith)]; nlinarith
      have p : 2 ≤ pv (fun u => (n u : ℝ)) 1 := by
        have := hN 0; have := hN 1
        simp only [pv, qp]; exact le_max_of_le_left (by nlinarith)
      exact h3.trans (this _ _ (by linarith))
    have he : (n 0 : ℝ) - 1 < W := by
      have := hN 0; have := hN 1
      have h4 : (n 1 : ℝ) * (n 0 + 2) ≤ pv (fun u => (n u : ℝ)) 1 := by simp only [pv, qp]; exact le_max_left _ _
      nlinarith
    have hodd : L % 2 = 1 ∧ W < root2 (alt (fun u => (n u : ℝ)) L 0 (n 0 - 1)) (n 0 - 1) ((n 0 : ℝ) ^ 2 * pr (fun u => (n u : ℝ)) L 0) := by
      rcases lt_max_iff.1 hlt with h | h
      · obtain ⟨t, ht, h⟩ := (Finset.lt_sup'_iff _).1 h
        have ht := mem_range.1 ht
        have h0 : t = 0 ∧ L % 2 = 1 := by
          by_contra hc
          exact absurd (hlin t (by omega) (fun h0 => by by_contra h'; exact hc ⟨h0, by omega⟩)) (not_le.2 h)
        obtain ⟨rfl, hp⟩ := h0
        exact ⟨hp, h.trans_le (root2_ge _ _ _ _ hD.le le_rfl).1⟩
      · by_cases hp : L % 2 = 1
        · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
        · rw [ite_eq_right hp] at h; linarith
    obtain ⟨hp, hr⟩ := hodd
    have h3 := root2_lt _ _ _ _ hD he hr
    have hd : 0 < W + 1 - n 0 := by linarith
    have hq : 0 < (n 0 : ℝ) ^ 2 / (W + 1 - n 0) := div_pos (by have := hN 0; positivity) hd
    have := hN 0
    refine fin 0 false (n 0 - 1 + (n 0 : ℝ) ^ 2 / (W + 1 - n 0)) (Nat.zero_le _) ⟨fun h => by omega, fun h => by cases h⟩ (by linarith) (fun _ => by linarith)
      ((reach0 n hn hω0).2.2 _ (by linarith) (by rw [show 1 + ((n 0 : ℝ) - 1 + (n 0 : ℝ) ^ 2 / (W + 1 - n 0)) = n 0 + (n 0 : ℝ) ^ 2 / (W + 1 - n 0) by ring, mul_add, mul_div_cancel₀ _ hd.ne']; linarith)) ?_
    rw [Nat.sub_zero, alt_affine _ L 0 _ (n 0 - 1), add_sub_cancel_left, ← mul_div_assoc, ← sub_lt_iff_lt_add', lt_div_iff₀ hd]
    linarith

/-- a run of tiers with one phosphatase anywhere in a path -/
theorem cfg20 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (a L : ℕ) (hL : 1 ≤ L) {S O : ℕ → Prop} (E : Prop) (hS : ∀ t ≤ L, S (a + t)) (hO : ∀ t ≤ L, ¬ O (a + t)) (W : ℝ) (hW : 0 < W)
    (hlt : W < W20 (fun u => (n (a + u) : ℝ)) L) : HasCfg n S O E (W + 1) a (a + L) := by
  obtain ⟨q, h1, h2⟩ := reach20 (fun u => n (a + u)) (fun _ => hn _) L hL W hW hlt
  refine cfg_span hn (a := a) (by omega) (by simpa only [Nat.add_zero] using hS 0 (Nat.zero_le _)) (hS L le_rfl) q h1 ?_
  rw [Nat.add_sub_cancel_left]
  exact h2.congr (fun u hu _ => hS u hu) (fun u hu => ⟨False.elim, hO u hu⟩)

/-- **Theorem 20 of the paper**: one phosphatase on every tier of a path of L + 1 ≥ 2 tiers -/
theorem Theorem20 (L : ℕ) (hL : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net20 (L + 1) L.succ_pos n hn).Exact (W20 (fun u => (n u : ℝ)) L) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨pW, b⟩ := W20_size (fun u => (n u : ℝ)) hN L hL
  refine exact_of _ pW (shared_safe n _ _ _ _ _ hn _ _ _ (.inl trivial) pW (fun t ht => by have := b t (by omega); linarith)
    fun y e lo hi a F _ mix => nt20 hN L hL le_rfl (fun _ _ => trivial) (fun _ _ => id) F mix) (fun W hW hlt => ?_)
  have C := cfg20 n hn 0 L hL (S := fun _ => True) (O := fun _ => False) True (fun _ _ => trivial) (fun _ _ => id) W hW (by simpa only [Nat.zero_add] using hlt)
  rw [Nat.zero_add] at C
  exact unsafe_shared _ _ _ _ n hn _ _ _ (.inl trivial) W hW 0 L (Nat.zero_le _) (Nat.lt_succ_self _) C

/-! ### the words of the paper -/

/-- the values of the words of (f | g m)* on the tiers 1 .. t -/
inductive WordA (n : ℕ → ℝ) : ℕ → ℝ → Prop
  | nil : WordA n 0 (n 0)
  | f {t v} : WordA n t v → WordA n (t + 1) (n (t + 1) * (v + 2))
  | gm {t v} : WordA n t v → WordA n (t + 2) ((n (t + 2) + 1) * ((n (t + 1) + 1) * v + 2 * n (t + 1)))

/-- the values of the words P of Theorem 20: empty, or (f | g m)* (f | g f₀) -/
inductive WordP (n : ℕ → ℝ) : ℕ → ℝ → Prop
  | nil : WordP n 0 (n 0)
  | f {t v} : WordA n t v → WordP n (t + 1) (n (t + 1) * (v + 2))
  | gf {t v} : WordA n t v → WordP n (t + 2) (n (t + 2) * ((n (t + 1) + 1) * v + 2 * n (t + 1)))

theorem qp_word (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (t : ℕ) : IsGreatest {v | WordA n t v} (qp n t).1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t with
    | 0 => exact ⟨.nil, fun v hv => by cases hv; exact le_rfl⟩
    | 1 =>
      have e : (qp n 1).1 = n 1 * (n 0 + 2) := max_eq_left (by have := hn 0; have := hn 1; simp only [qp, mul_zero, zero_add]; positivity)
      rw [e]
      exact ⟨.f .nil, fun v hv => by cases hv with | f h => cases h; exact le_rfl⟩
    | t + 2 =>
      have h1 := ih (t + 1) (by omega); have h0 := ih t (by omega)
      have := hn (t + 1); have := hn (t + 2)
      have e : (qp n (t + 2)).1 = max (n (t + 2) * ((qp n (t + 1)).1 + 2)) ((n (t + 2) + 1) * ((n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))) := rfl
      rw [e]
      refine ⟨?_, fun v hv => ?_⟩
      · rcases max_choice (n (t + 2) * ((qp n (t + 1)).1 + 2)) ((n (t + 2) + 1) * ((n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))) with h | h <;> rw [h]
        exacts [.f h1.1, .gm h0.1]
      · cases hv with
        | f h => exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith [h1.2 h]) (by linarith))
        | gm h => exact le_max_of_le_right (mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left (h0.2 h) (by linarith : 0 ≤ n (t + 1) + 1); linarith) (by linarith))

/-- `pv n t` is the largest value of a word P on t tiers, so that W20 is the maximum of the paper: a word P, then d, then the one word
of (m | ε)(g m)* that fits the remaining tiers (`alt`) -/
theorem pv_word (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (t : ℕ) : IsGreatest {v | WordP n t v} (pv n t) := by
  match t with
  | 0 => exact ⟨.nil, fun v hv => by cases hv; exact le_rfl⟩
  | 1 =>
    have e : pv n 1 = n 1 * (n 0 + 2) := max_eq_left (by have := hn 0; have := hn 1; simp only [qp, mul_zero, zero_add]; positivity)
    rw [e]
    exact ⟨.f .nil, fun v hv => by cases hv with | f h => cases h; exact le_rfl⟩
  | t + 2 =>
    have h1 := qp_word n hn (t + 1); have h0 := qp_word n hn t
    have := hn (t + 1); have := hn (t + 2)
    have e : pv n (t + 2) = max (n (t + 2) * ((qp n (t + 1)).1 + 2)) (n (t + 2) * ((n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))) := rfl
    rw [e]
    refine ⟨?_, fun v hv => ?_⟩
    · rcases max_choice (n (t + 2) * ((qp n (t + 1)).1 + 2)) (n (t + 2) * ((n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))) with h | h <;> rw [h]
      exacts [.f h1.1, .gf h0.1]
    · cases hv with
      | f h => exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith [h1.2 h]) (by linarith))
      | gf h => exact le_max_of_le_right (mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left (h0.2 h) (by linarith : 0 ≤ n (t + 1) + 1); linarith) (by linarith))

/-- **Theorem 19 of the paper**: three tiers; the four forms -/
theorem Theorem19 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (net20 3 three_pos n hn).Exact
    (max (max ((n 2 + 1) * ((n 0 + 1) * (n 1 + 1) - 2)) ((n 2 + 1) * (n 1 * (n 0 + 2) - 1)))
      (max (n 2 * ((n 0 + 2) * (n 1 + 1) - 2) - 1) (n 2 * ((n 0 + 2) * n 1 + 2) - 1)) : ℝ) := by
  have h := Theorem20 2 (by decide) n hn
  have e : W20 (fun u => (n u : ℝ)) 2 = (max (max ((n 2 + 1) * ((n 0 + 1) * (n 1 + 1) - 2)) ((n 2 + 1) * (n 1 * (n 0 + 2) - 1)))
      (max (n 2 * ((n 0 + 2) * (n 1 + 1) - 2) - 1) (n 2 * ((n 0 + 2) * n 1 + 2) - 1)) : ℝ) := by
    have h0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
    have h1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
    have h2 : (1 : ℝ) ≤ n 2 := by exact_mod_cast hn 2
    have p1 : pv (fun u => (n u : ℝ)) 1 = n 1 * (n 0 + 2) := by
      simp only [pv, qp, mul_zero]; exact max_eq_left (by positivity)
    have p2 : pv (fun u => (n u : ℝ)) 2 = n 2 * max (((n 0 : ℝ) + 2) * n 1 + 2) (((n 0 : ℝ) + 2) * (n 1 + 1) - 2) := by
      simp only [pv, qp, mul_zero, zero_add]
      rw [max_eq_left (a := (n 1 : ℝ) * (n 0 + 2)) (by positivity), mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n 2)]
      congr 1 <;> ring
    have r : W20 (fun u => (n u : ℝ)) 2 = max ((range 3).sup' ⟨0, by simp⟩ (fun t => alt (fun u => (n u : ℝ)) (2 - t) t (pv (fun u => (n u : ℝ)) t - 1))) 0 := rfl
    have a0 : alt (fun u => (n u : ℝ)) (2 - 0) 0 (pv (fun u => (n u : ℝ)) 0 - 1) = (n 2 + 1) * ((n 0 + 1) * (n 1 + 1) - 2) := by simp only [alt, pv]; norm_num; left; ring
    have a1 : alt (fun u => (n u : ℝ)) (2 - 1) 1 (pv (fun u => (n u : ℝ)) 1 - 1) = (n 2 + 1) * (n 1 * (n 0 + 2) - 1) := by rw [p1]; simp only [alt]; norm_num
    have a2 : alt (fun u => (n u : ℝ)) (2 - 2) 2 (pv (fun u => (n u : ℝ)) 2 - 1) = max ((n 2 : ℝ) * ((n 0 + 2) * (n 1 + 1) - 2) - 1) ((n 2 : ℝ) * ((n 0 + 2) * n 1 + 2) - 1) := by
      rw [p2, mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n 2), max_comm, ← max_sub_sub_right]; rfl
    rw [r, ← a0, ← a1, ← a2]
    apply le_antisymm
    · refine max_le (Finset.sup'_le _ _ fun t ht => ?_) ?_
      · have := mem_range.1 ht
        interval_cases t
        exacts [le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), le_max_right _ _]
      · refine le_max_of_le_left (le_max_of_le_right ?_); rw [a1]; exact mul_nonneg (by linarith) (by nlinarith)
    · refine le_max_of_le_left (max_le (max_le ?_ ?_) ?_)
      · exact Finset.le_sup' (fun t => alt (fun u => (n u : ℝ)) (2 - t) t (pv (fun u => (n u : ℝ)) t - 1)) (by simp : 0 ∈ range 3)
      · exact Finset.le_sup' (fun t => alt (fun u => (n u : ℝ)) (2 - t) t (pv (fun u => (n u : ℝ)) t - 1)) (by simp : 1 ∈ range 3)
      · exact Finset.le_sup' (fun t => alt (fun u => (n u : ℝ)) (2 - t) t (pv (fun u => (n u : ℝ)) t - 1)) (by simp : 2 ∈ range 3)
  rw [e] at h; exact h
end EL.Gen
