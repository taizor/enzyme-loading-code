/-
  **Theorems 18, 21 and 24: two tiers with a shared phosphatase, a shared kinase, or both.**

  In all three the number of the shared enzyme is normalized to 1.  Tier 0 then has a top value a < H₀ (or -a < 1 + n₀), and tier 1
  cannot reach -ω = -(W + 1).
-/
import EnzymeLoadingLean.PathTest

set_option Elab.async false

namespace EL.Gen
open Finset

/-! ### the unsafe side, common to the three theorems -/

set_option maxHeartbeats 1000000 in
/-- the two families of tangent vectors.  Enzyme 0 is the shared one (z = 1); s is the value of the other enzyme of tier 0 -/
theorem unsafe_two {ε : Type} [Fintype ε] [DecidableEq ε] (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (ext : ℕ → Finset ε) (h0 : (ext 0).Nonempty) (hext : ∀ e, ∃ t < 2, e ∈ ext t)
    (K S : ε) (hKS : K ≠ S) (m0 : K ∈ ext 0 ∧ S ∈ ext 0) (m0' : ∀ e ∈ ext 0, e = K ∨ e = S) (m1 : K ∈ ext 1) (W : ℝ) (hW : 0 < W) (r : ℝ)
    (hcase : (W + 1 < n 1 * (n 0 + 2)) ∨
      (∃ s, 0 < s ∧ (W + 1) * s < n 0 * (1 + s) ∧ 1 < n 0 * (1 + s) ∧ W + 1 < n 0 * (1 + s) + n 1 * (n 0 * (1 + s) - r) ∧ (r = 1 ∨ (r = 0 ∧ ∃ P ∈ ext 1, P ≠ K ∧ P ≠ S) ∨ (r = -s ∧ S ∈ ext 1)))) :
    ∃ (z : (path 2 n ext hn h0 hext).Free → ℝ) (d : Fin 2 → (path 2 n ext hn h0 hext).Free → Prop),
      (path 2 n ext hn h0 hext).Kin z ∧ (∀ l, (path 2 n ext hn h0 hext).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  have N0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have N1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  rcases hcase with h | ⟨s, s0, h1, h1', h2, h3⟩
  · -- tier 0 negative, tier 1 with both signs
    obtain ⟨t, t0, c1, c2, c3⟩ := (ev0.and ((ev (fun t => 1 - (W + 4) * t) (by fun_prop) (by norm_num)).and ((ev (fun t => n 1 * (2 - t + n 0 * (1 - 2 * t)) * (1 - t) - t - (W + 1)) (by fun_prop) (by simp; linarith)).and
      (ev (fun t => 1 - 2 * t) (by fun_prop) (by norm_num))))).exists
    have tW : 0 < W * t := mul_pos hW t0
    let h : ℕ → ℝ := fun j => if j = 0 then -(1 - t) - n 0 * (1 - 2 * t) else t - n 1 * (2 - t + n 0 * (1 - 2 * t)) * (1 - t)
    let l' : ℕ → ℝ := fun j => if j = 0 then -(1 - t) else t
    have p0 : 0 < (n 0 : ℝ) * (1 - 2 * t) := by positivity
    refine path_unsafe (by norm_num) W (fun e => if e = K then 1 else t) l' h (fun j e => j = 0 ∧ e = K) (fun j hj u w huw hE hU => ?_) (fun cE cT H => ?_)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have a := hE K m0.1; have b := hE S m0.2
        simp only [ite_true, hKS.symm, ite_false] at a b
        refine width_of _ 1 t u w _ (by linarith) a b ?_ ?_ <;> simp only [h, l', ite_true] <;> nlinarith
      · have a := hE K m1; have b := hU (by norm_num)
        simp only [ite_true] at a
        simp only [h, ite_true, show 1 - 1 = 0 from rfl] at b
        have p1 : 0 < (n 1 : ℝ) * (2 - t + n 0 * (1 - 2 * t)) := mul_pos (by linarith) (by linarith)
        refine width_of _ 1 _ u w _ (by linarith) a b ?_ ?_ <;> simp only [h, l', one_ne_zero, ite_false] <;> nlinarith
    · have T1 : cT 1 := H.m 1 (by norm_num) (by simp only [h, l', one_ne_zero, ite_false]; nlinarith)
      have hK : cE K := H.s 1 (by norm_num) K m1 (by simp) T1 (by right; simp only [h, one_ne_zero, ite_false, ite_true]; nlinarith)
      have T0 : cT 0 := H.e 0 (by norm_num) K m0.1 ⟨rfl, rfl⟩ hK (by left; simp only [h, l', ite_true]; nlinarith)
      refine ⟨fun e => ?_, fun j hj => ?_⟩
      · by_cases he : e = K
        · rw [he]; exact hK
        · obtain ⟨j, hj, he'⟩ := hext e
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact H.s 0 (by norm_num) e he' (by simp [he]) T0 (by right; simp only [h, ite_true, he, ite_false]; nlinarith)
          · exact H.s 1 (by norm_num) e he' (by simp) T1 (by right; simp only [h, one_ne_zero, he, ite_false]; nlinarith)
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> assumption
  · -- tier 0 with both signs, tier 1 negative
    have hr : -s ≤ r ∧ r ≤ 1 := by rcases h3 with h | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith
    obtain ⟨t, t0, c1, c2, c3, c4, c5⟩ := (ev0.and ((ev (fun t => 1 - (W + 4) * t) (by fun_prop) (by norm_num)).and ((ev (fun t => n 0 * (1 + s) * (1 - t) - t - (W + 1) * s) (by fun_prop) (by simp; linarith)).and
      ((ev (fun t => n 0 * (1 + s) * (1 - t) - t - 1 - t) (by fun_prop) (by simp; linarith)).and
      ((ev (fun t => (n 0 * (1 + s) * (1 - t) - t) * (1 - t) + n 1 * (n 0 * (1 + s) * (1 - t) - t - r - t) * (1 - t) - (W + 1)) (by fun_prop) (by simp; linarith)).and
      (ev (fun t => s - t) (by fun_prop) (by simpa using s0))))))).exists
    have tW : 0 < W * t := mul_pos hW t0
    set h0' := (n 0 : ℝ) * (1 + s) * (1 - t) - t with hh0
    let h : ℕ → ℝ := fun j => if j = 0 then h0' else -(h0' * (1 - t)) - n 1 * (h0' - r - t) * (1 - t)
    let l' : ℕ → ℝ := fun j => if j = 0 then -t else -(h0' * (1 - t))
    have hh : 1 < h0' := by linarith
    have p1 : 0 < (n 1 : ℝ) * (h0' - r - t) := mul_pos (by linarith) (by linarith [hr.2])
    have p2 : 0 < h0' * (1 - t) := mul_pos (by linarith) (by nlinarith)
    have p3 : 0 < (n 0 : ℝ) * (1 + s) := by positivity
    have p4 := mul_pos p1 (show 0 < 1 - t by nlinarith)
    refine path_unsafe (by norm_num) W (fun e => if e = K then 1 else if e = S then -s else t) l' h (fun j e => False) (fun j hj u w huw hE hU => ?_) (fun cE cT H => ?_)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have a := hE K m0.1; have b := hE S m0.2
        simp only [ite_true, hKS.symm, ite_false] at a b
        refine width_of _ 1 (-s) u w _ (by linarith) a b ?_ ?_ <;> simp only [h, l', ite_true] <;> rw [hh0] <;> nlinarith
      · have a := hU (by norm_num)
        simp only [h, ite_true, show 1 - 1 = 0 from rfl] at a
        have b : u ≤ r + t ∧ r ≤ w := by
          have hk := hE K m1
          simp only [ite_true] at hk
          rcases h3 with e | ⟨e, P, hP, e1, e2⟩ | ⟨e, hS⟩
          · rw [e]; constructor <;> linarith [hk.1, hk.2]
          · have := hE P hP
            simp only [e1, e2, ite_false] at this
            rw [e]; constructor <;> linarith [this.1, this.2]
          · have := hE S hS
            simp only [hKS.symm, ite_false, ite_true] at this
            rw [e]; constructor <;> linarith [this.1, this.2]
        have q : (n 1 : ℝ) * (h0' - r - t) ≤ n 1 * (w - u) := mul_le_mul_of_nonneg_left (by linarith [a.2, b.1]) (by linarith)
        rw [abs_lt]; simp only [h, l', one_ne_zero, ite_false]
        constructor <;> nlinarith
    · have T0 : cT 0 := H.m 0 (by norm_num) (by simp only [h, l', ite_true]; nlinarith)
      have T1 : cT 1 := H.eU 0 (by norm_num) T0 (by
        left; simp only [h, l', ite_true, zero_add, one_ne_zero, ite_false]
        have := mul_pos (by linarith : 0 < h0') t0
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith))
      have hK : cE K := H.s 1 (by norm_num) K m1 (by simp) T1 (by right; simp only [h, one_ne_zero, ite_false, ite_true]; nlinarith)
      have hS : cE S := H.s 0 (by norm_num) S m0.2 (by simp) T0 (by right; simp only [h, ite_true, hKS.symm, ite_false]; nlinarith)
      refine ⟨fun e => ?_, fun j hj => ?_⟩
      · by_cases he : e = K
        · rw [he]; exact hK
        by_cases he2 : e = S
        · rw [he2]; exact hS
        obtain ⟨j, hj, he'⟩ := hext e
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact absurd (m0' e he') (by tauto)
        · exact H.s 1 (by norm_num) e he' (by simp) T1 (by right; simp only [h, one_ne_zero, he, he2, ite_false]; nlinarith)
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> assumption

/-! ### the safe side -/

/-- the rule (S) for a value y on a tier with the extremes l, h -/
def Sr (ω l h y : ℝ) : Prop := (0 ≤ y ∧ l ≤ -(ω * y)) ∨ (y ≤ 0 ∧ -(ω * y) ≤ h)

/-- tier 0 with the enzymes 1 and y -/
theorem tier0 (N ω l h y : ℝ) (hN : 1 ≤ N) (hω : N + 1 ≤ ω) (w : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ y ∧ y ≤ w) → h - l < N * (w - u)) (hy : Sr ω l h y) :
    (l ≤ 0 → 0 ≤ h → -l < N ∧ (ω - N) * h < ω * N) ∧ (h < 0 → -h ≤ 1 → -l < 1 + N) := by
  rcases le_or_gt 0 y with y0 | y0
  · rcases le_total y 1 with y1 | y1
    · have := w 0 1 one_pos ⟨zero_le_one, le_rfl⟩ ⟨y0, y1⟩
      exact ⟨fun a b => ⟨by linarith, by nlinarith⟩, fun a b => by linarith⟩
    · have h1 := w 0 y (by linarith) ⟨zero_le_one, y1⟩ ⟨y0, le_rfl⟩
      have h2 : l ≤ -(ω * y) := by rcases hy with h | h; exacts [h.2, by linarith [h.1]]
      constructor
      · intro a b; exfalso; nlinarith
      · intro a b; exfalso; nlinarith
  · have h1 := w y 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have h2 : -(ω * y) ≤ h := by
      rcases hy with h' | h'; exacts [by linarith [h'.1], h'.2]
    exact ⟨fun a b => ⟨by nlinarith, by nlinarith⟩, fun a b => by nlinarith⟩

/-- the common shape of the test with the shared enzyme at 1: tier 0 (l0, h0, top a), tier 1 (l1, h1) -/
structure Norm (ω l0 h0 a l1 h1 : ℝ) (E0 : Prop) : Prop where
  m0 : l0 ≤ a ∧ a ≤ h0
  m1 : l1 ≤ h1
  c0 : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ E0 ∨ Sr ω l1 h1 a
  c1 : (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ -h1 ≤ 1) ∨ (h1 < 0 ∧ 0 < a ∧ -h1 ≤ a) ∨ (0 < l1 ∧ (l1 ≤ 1 ∨ (a < 0 ∧ l1 ≤ -a)))
  s : l0 ≤ -ω ∨ l1 ≤ -ω
  mix : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (l1 ≤ 0 ∧ 0 ≤ h1)

/-- the value of the top form is small if it is explained by tier 1 -/
theorem small_a (N ω a l1 h1 b : ℝ) (hN : 1 ≤ N) (hω : 2 * N + 1 ≤ ω) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hm : l1 ≤ h1) (h : Sr ω l1 h1 a)
    (w : ∀ x, 1 ≤ x → |a| ≤ x → h1 - l1 < N * (x + b) ∨ h1 - l1 < N * (x + x))
    (c1 : (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ -h1 ≤ 1) ∨ (h1 < 0 ∧ 0 < a ∧ -h1 ≤ a) ∨ (0 < l1 ∧ (l1 ≤ 1 ∨ (a < 0 ∧ l1 ≤ -a)))) : -1 < a ∧ a < 1 := by
  by_contra hc
  have ha : 1 ≤ |a| := by
    by_contra h'; push Not at h'; exact hc (abs_lt.1 h')
  have hw : h1 - l1 < 2 * N * |a| := by rcases w |a| ha le_rfl with h | h <;> nlinarith
  rcases abs_cases a with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at hw ha
  · have h2 : l1 ≤ -(ω * a) := by rcases h with h | h; exacts [h.2, by linarith [h.1]]
    rcases c1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> nlinarith
  · have h2 : -(ω * a) ≤ h1 := by rcases h with h | h; exacts [by linarith [h.1], h.2]
    rcases c1 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | ⟨_, h⟩⟩ <;> nlinarith

/-- **the arithmetic of Theorem 18** -/
theorem core18 (N0 N1 ω l0 h0 a l1 h1 e : ℝ) (hN0 : 1 ≤ N0) (hN1 : 1 ≤ N1) (A : N1 * (N0 + 2) ≤ ω) (Q : (N1 + 1) * N0 * ω ≤ (ω + N1) * (ω - N0))
    (w0 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ e ∧ e ≤ w) → h0 - l0 < N0 * (w - u)) (he : Sr ω l0 h0 e)
    (w1 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → h1 - l1 < N1 * (w - u)) (H : Norm ω l0 h0 a l1 h1 False) : False := by
  have hω : N0 + 2 ≤ ω := by nlinarith
  have hω1 : 2 * N1 + 1 ≤ ω := by nlinarith
  obtain ⟨p1, p2⟩ := tier0 N0 ω l0 h0 e hN0 (by linarith) w0 he
  obtain ⟨⟨m1, m2⟩, m3, c0, c1, s, mix⟩ := H
  have c0' : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ (0 < l0 ∧ a < 1) := by
    rcases c0 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact h.elim
    · have := small_a N1 ω a l1 h1 1 hN1 hω1 zero_le_one le_rfl m3 h (fun x hx hax => by
        have := abs_le.1 hax
        right; have := w1 (-x) x (by linarith) ⟨by linarith, hx⟩ this; linarith) c1
      rcases le_or_gt l0 0 with h2 | h2
      · rcases le_or_gt 0 h0 with h3 | h3
        · exact Or.inl ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨h3, by linarith⟩)
      · exact Or.inr (Or.inr ⟨h2, this.2⟩)
  have hs : l1 ≤ -ω := by
    rcases s with h | h
    · exfalso; rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩
      · linarith [(p1 h2 h3).1]
      · linarith [p2 h2 h3]
      · linarith
    · exact h
  rcases le_or_gt a 1 with a1 | a1
  · rcases le_or_gt 0 a with a0 | a0
    · have := w1 0 1 one_pos ⟨zero_le_one, le_rfl⟩ ⟨a0, a1⟩
      rcases c1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> nlinarith
    · have hw := w1 a 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, a1⟩
      rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩
      · have := (p1 h2 h3).1
        have : N1 * (1 - a) ≤ N1 * (1 + N0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rcases c1 with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> linarith
      · have := p2 h2 h3
        have : N1 * (1 - a) ≤ N1 * (2 + N0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rcases mix with h | h <;> linarith [h.2]
      · linarith
  · have hw := w1 1 a a1 ⟨le_rfl, a1.le⟩ ⟨a1.le, le_rfl⟩
    rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 := (p1 h2 h3).2
      have h5 : ω < a + N1 * (a - 1) := by rcases c1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> linarith
      have h6 : (ω - N0) * a ≤ (ω - N0) * h0 := mul_le_mul_of_nonneg_left m2 (by linarith)
      have h7 := mul_lt_mul_of_pos_right h5 (by linarith : 0 < ω - N0)
      have h8 : (N1 + 1) * ((ω - N0) * a) < (N1 + 1) * (ω * N0) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      linarith
    · linarith
    · linarith

/-- tier 1 with an own phosphatase q: the bounds without it -/
theorem own (N ω l h q u w : ℝ) (hN : 1 ≤ N) (hω : N + 1 ≤ ω) (hu : u ≤ 0) (hw1 : 1 ≤ w) (hq : Sr ω l h q)
    (W : ∀ u' w' : ℝ, u' < w' → u' ≤ u → w ≤ w' → (u' ≤ q ∧ q ≤ w') → h - l < N * (w' - u')) :
    (0 ≤ h → l ≤ 0 → -l < N * (w - u) ∨ (ω - N) * w < -(N * u)) ∧ (h < 0 → -h ≤ w → -l < w + N * (w - u) ∨ (ω - N) * w < w - N * u) := by
  rcases le_or_gt 0 q with q0 | q0
  · rcases le_or_gt q w with q1 | q1
    · have := W u w (by linarith) le_rfl le_rfl ⟨by linarith, q1⟩
      exact ⟨fun _ _ => Or.inl (by linarith), fun _ _ => Or.inl (by linarith)⟩
    · have h1 := W u q (by linarith) le_rfl q1.le ⟨by linarith, le_rfl⟩
      have h2 : l ≤ -(ω * q) := by rcases hq with h' | h'; exacts [h'.2, by linarith [h'.1]]
      have h3 : (ω - N) * w ≤ (ω - N) * q := mul_le_mul_of_nonneg_left q1.le (by linarith)
      exact ⟨fun _ _ => Or.inr (by linarith), fun _ _ => Or.inr (by linarith)⟩
  · have h2 : -(ω * q) ≤ h := by rcases hq with h' | h'; exacts [by linarith [h'.1], h'.2]
    have h3 : 0 < ω * -q := mul_pos (by linarith) (by linarith)
    refine ⟨fun _ _ => Or.inl ?_, fun h' _ => by linarith⟩
    rcases le_or_gt u q with q1 | q1
    · have := W u w (by linarith) le_rfl le_rfl ⟨q1, by linarith⟩; linarith
    · have h1 := W q w (by linarith) q1.le le_rfl ⟨le_rfl, by linarith⟩
      have : (ω - N) * (u - q) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      have : ω * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu
      linarith

/-- **the arithmetic of Theorem 21** -/
theorem core21 (N0 N1 ω l0 h0 a l1 h1 e q : ℝ) (hN0 : 1 ≤ N0) (hN1 : 1 ≤ N1) (A : N1 * (N0 + 2) ≤ ω) (Q : N0 * (N1 + 2) ≤ ω)
    (w0 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ e ∧ e ≤ w) → h0 - l0 < N0 * (w - u)) (he : Sr ω l0 h0 e)
    (w1 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ q ∧ q ≤ w) → h1 - l1 < N1 * (w - u)) (hq : Sr ω l1 h1 q) (H : Norm ω l0 h0 a l1 h1 False) : False := by
  have hω : N0 + 2 ≤ ω := by nlinarith
  have hω1 : 3 * N1 ≤ ω := by nlinarith
  obtain ⟨p1, p2⟩ := tier0 N0 ω l0 h0 e hN0 (by linarith) w0 he
  obtain ⟨⟨m1, m2⟩, m3, c0, c1, s, mix⟩ := H
  have small : Sr ω l1 h1 a → a < 1 ∧ -1 < a := fun h => by
    constructor
    · by_contra ha; push Not at ha
      have h2 : l1 ≤ -(ω * a) := by rcases h with h | h; exacts [h.2, by linarith [h.1]]
      have hO := own N1 ω l1 h1 q 0 a hN1 (by linarith) le_rfl ha hq (fun u' w' h1 h2 h3 h4 => w1 u' w' h1 ⟨by linarith, by linarith⟩ ⟨by linarith, h3⟩ h4)
      rcases c1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, _, h4⟩ | ⟨h3, _⟩
      · rcases hO.1 h4 h3 with h | h <;> nlinarith
      · rcases hO.2 h3 (by linarith) with h | h <;> nlinarith
      · rcases hO.2 h3 h4 with h | h <;> nlinarith
      · nlinarith
    · by_contra ha; push Not at ha
      have h2 : -(ω * a) ≤ h1 := by rcases h with h | h; exacts [by linarith [h.1], h.2]
      -- the mirror image
      have hO := own N1 ω (-h1) (-l1) (-q) (-1) (-a) hN1 (by linarith) (by norm_num) (by linarith) (by
          rcases hq with ⟨x, y⟩ | ⟨x, y⟩
          · right; exact ⟨by linarith, by linarith⟩
          · left; exact ⟨by linarith, by linarith⟩) (fun u' w' h1 h2 h3 h4 => by
          have := w1 (-w') (-u') (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith [h4.2], by linarith [h4.1]⟩
          linarith)
      rcases c1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4, _⟩ | ⟨h3, h4⟩
      · rcases hO.1 (by linarith) (by linarith) with h | h <;> nlinarith
      · nlinarith
      · linarith
      · rcases hO.2 (by linarith) (by rcases h4 with h | h <;> linarith) with h | h <;> nlinarith
  have c0' : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ (0 < l0 ∧ a < 1) := by
    rcases c0 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact h.elim
    · have := small h
      rcases le_or_gt l0 0 with h2 | h2
      · rcases le_or_gt 0 h0 with h3 | h3
        · exact Or.inl ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨h3, by linarith⟩)
      · exact Or.inr (Or.inr ⟨h2, this.1⟩)
  have hs : l1 ≤ -ω := by
    rcases s with h | h
    · exfalso; rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩
      · linarith [(p1 h2 h3).1]
      · linarith [p2 h2 h3]
      · linarith
    · exact h
  rcases le_or_gt a 1 with a1 | a1
  · have hO := own N1 ω l1 h1 q (min a 0) 1 hN1 (by linarith) (min_le_right _ _) le_rfl hq (fun u' w' h1 h2 h3 h4 =>
      w1 u' w' h1 ⟨by linarith [min_le_right a 0], h3⟩ ⟨h2.trans (min_le_left _ _), by linarith⟩ h4)
    rcases le_or_gt 0 a with a0 | a0
    · rw [min_eq_right a0] at hO
      rcases c1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, _, h4⟩ | ⟨h3, _⟩
      · rcases hO.1 h4 h3 with h | h <;> nlinarith
      · rcases hO.2 h3 h4 with h | h <;> nlinarith
      · rcases hO.2 h3 (by linarith) with h | h <;> nlinarith
      · linarith
    · rw [min_eq_left a0.le] at hO
      rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩
      · have := (p1 h2 h3).1
        have k1 : N1 * -a ≤ N1 * N0 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rcases c1 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
        · rcases hO.1 h6 h5 with h | h <;> linarith
        · rcases hO.2 h5 h6 with h | h <;> linarith
        · linarith
        · linarith
      · have := p2 h2 h3
        have k1 : N1 * -a ≤ N1 * (1 + N0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rcases mix with h | ⟨h5, h6⟩
        · linarith [h.2]
        · rcases hO.1 h6 h5 with h | h <;> linarith
      · linarith
  · have hO := own N1 ω l1 h1 q 0 a hN1 (by linarith) le_rfl a1.le hq (fun u' w' h1 h2 h3 h4 => w1 u' w' h1 ⟨by linarith, by linarith⟩ ⟨by linarith, h3⟩ h4)
    rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 := (p1 h2 h3).2
      have h5 : ω < a + N1 * a := by
        rcases c1 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, _, h6⟩ | ⟨h5, _⟩
        · rcases hO.1 h6 h5 with h | h <;> nlinarith
        · rcases hO.2 h5 (by linarith) with h | h <;> nlinarith
        · rcases hO.2 h5 h6 with h | h <;> nlinarith
        · linarith
      have h6 : (ω - N0) * a ≤ (ω - N0) * h0 := mul_le_mul_of_nonneg_left m2 (by linarith)
      have h7 := mul_lt_mul_of_pos_right h5 (by linarith : 0 < ω - N0)
      have h8 : (N1 + 1) * ((ω - N0) * a) < (N1 + 1) * (ω * N0) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have h9 := mul_le_mul_of_nonneg_left Q (by linarith : 0 ≤ ω)
      nlinarith
    · linarith
    · linarith

/-- **the arithmetic of Theorem 24**: both enzymes 1 and y ∈ [-1, 1] act on both tiers -/
theorem core24 (N0 N1 ω l0 h0 a l1 h1 y : ℝ) (hN0 : 1 ≤ N0) (hN1 : 1 ≤ N1) (A : N1 * (N0 + 2) ≤ ω) (Q : N0 * (N1 + 2) * ω + N0 * N1 ≤ ω ^ 2) (hy : -1 ≤ y ∧ y ≤ 1)
    (w0 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ y ∧ y ≤ w) → h0 - l0 < N0 * (w - u))
    (w1 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ y ∧ y ≤ w) → h1 - l1 < N1 * (w - u)) (hs : Sr ω l0 h0 y ∨ Sr ω l1 h1 y)
    (H : Norm ω l0 h0 a l1 h1 (0 < l0 ∧ l0 ≤ -y)) : False := by
  have hωp : 0 < ω := by nlinarith
  have hω0 : N0 * (N1 + 2) ≤ ω := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hωp
    nlinarith [mul_pos (by linarith : 0 < N0) (by linarith : 0 < N1)]
  have hω : N0 + 2 ≤ ω := by nlinarith
  have hω1 : 2 * N1 + 1 ≤ ω := by nlinarith
  have hω2 : 2 * N0 + 1 ≤ ω := by nlinarith
  obtain ⟨⟨m1, m2⟩, m3, c0, c1, s, mix⟩ := H
  -- p = max (-y) 0
  obtain ⟨p, p0, p1, hyp, hp⟩ : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ -p ≤ y ∧ (p = 0 ∨ ω * p ≤ h0 ∨ ω * p ≤ h1) := by
    rcases le_or_gt 0 y with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith, Or.inl rfl⟩
    · refine ⟨-y, by linarith, by linarith, by linarith, Or.inr ?_⟩
      rcases hs with (h' | h') | (h' | h')
      · linarith [h'.1]
      · left; linarith [h'.2]
      · linarith [h'.1]
      · right; linarith [h'.2]
  have hw0 := w0 (-p) 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨hyp, hy.2⟩
  have c0' : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ (0 < l0 ∧ (l0 ≤ p ∨ a < 1)) := by
    rcases c0 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, Or.inl (by linarith [h.2])⟩)
    · have := small_a N1 ω a l1 h1 1 hN1 hω1 zero_le_one le_rfl m3 h (fun x hx hax => by
        have := abs_le.1 hax
        right; have := w1 (-x) x (by linarith) ⟨by linarith, hx⟩ this ⟨by linarith, by linarith⟩; linarith) c1
      rcases le_or_gt l0 0 with h2 | h2
      · rcases le_or_gt 0 h0 with h3 | h3
        · exact Or.inl ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨h3, by linarith⟩)
      · exact Or.inr (Or.inr ⟨h2, Or.inr this.2⟩)
  have Np : N0 * p ≤ N0 := mul_le_of_le_one_right (by linarith) p1
  have hs : l1 ≤ -ω := by
    rcases s with h | h
    · exfalso; rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩ <;> linarith
    · exact h
  rcases le_or_gt a 1 with a1 | a1
  · rcases le_or_gt (-p) a with a0 | a0
    · have := w1 (-p) 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨a0, a1⟩ ⟨hyp, hy.2⟩
      have : N1 * p ≤ N1 := mul_le_of_le_one_right (by linarith) p1
      rcases c1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> linarith
    · have hw := w1 a 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, a1⟩ ⟨by linarith, hy.2⟩
      have a00 : a < 0 := by linarith
      have hc : -l1 < 1 + N1 * (1 - a) := by rcases c1 with h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> linarith
      have T1 : ω * p ≤ h1 → N1 * (1 - a) ≤ N1 * (2 + N0 * (1 + p)) → False := fun h h' => by
        have k1 := mul_le_mul_of_nonneg_right A p0
        have k2 : N1 * (N0 + 2) + N1 * (N0 + 2) * p ≤ ω + ω * p := by linarith
        have k3 : 0 ≤ N1 * p := mul_nonneg (by linarith) p0
        linarith
      rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, _⟩
      · rcases hp with h | h | h
        · rw [h] at hw0
          have : N1 * (1 - a) ≤ N1 * (1 + N0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · have : N0 * p ≤ ω * p := mul_le_mul_of_nonneg_right (by linarith) p0
          have : N1 * (1 - a) ≤ N1 * (1 + N0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · exact T1 h (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      · have hq : N1 * (1 - a) ≤ N1 * (2 + N0 * (1 + p)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h11 : 0 ≤ h1 := by rcases mix with h | h <;> linarith [h.2]
        rcases hp with h | h | h
        · exact T1 (by rw [h, mul_zero]; exact h11) hq
        · have : 0 ≤ ω * p := by positivity
          linarith
        · exact T1 h hq
      · linarith
  · have hw := w1 (-p) a (by linarith) ⟨by linarith, a1.le⟩ ⟨by linarith, le_rfl⟩ ⟨hyp, by linarith [hy.2]⟩
    have hY : N0 < ω := by linarith
    -- the form with X = Y = N0
    have fin : a ≤ N0 * (1 + p) → ω * p ≤ N0 * (1 + p) → ω < a + N1 * (a + p) → False := fun g1 g2 g3 => by
      have k1 : (N1 + 1) * a ≤ (N1 + 1) * (N0 * (1 + p)) := mul_le_mul_of_nonneg_left g1 (by linarith)
      have k2 : ω < (N1 + 1) * N0 + ((N1 + 1) * N0 + N1) * p := by linarith
      have k3 := mul_lt_mul_of_pos_right k2 (by linarith : 0 < ω - N0)
      have k4 : ((N1 + 1) * N0 + N1) * ((ω - N0) * p) ≤ ((N1 + 1) * N0 + N1) * N0 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have two : ω * p ≤ h1 → a ≤ N0 * (1 + p) + p → 0 ≤ h1 → False := fun h h' h'' => by
      have k0 : N1 * (a + p) ≤ N1 * (N0 * (1 + p) + p + p) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have k1 := mul_le_mul_of_nonneg_right A p0
      have k3 : 0 ≤ N1 * (1 - p) := mul_nonneg (by linarith) (by linarith)
      linarith
    rcases c0' with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3 | h3⟩
    · have h5 : ω < a + N1 * (a + p) := by rcases c1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> linarith
      rcases hp with h | h | h
      · exact fin (by linarith) (by rw [h]; linarith) h5
      · exact fin (by linarith) (by linarith) h5
      · have : 0 ≤ ω * p := by positivity
        exact two h (by linarith) (by linarith)
    · linarith
    · obtain ⟨h4, h5⟩ : l1 ≤ 0 ∧ 0 ≤ h1 := by rcases mix with h | h; exacts [by linarith [h.1], h]
      have k0 : N1 * (a + p) ≤ N1 * (N0 * (1 + p) + p + p) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have k3 : 0 ≤ N1 * (1 - p) := mul_nonneg (by linarith) (by linarith)
      have k4 : 0 ≤ N1 * N0 * (1 - p) := mul_nonneg (by positivity) (by linarith)
      rcases hp with h | h | h
      · rw [h] at k0 k3; linarith
      · have k5 : (ω - N0) * p ≤ N0 + p := by linarith
        have k6 : ω < N1 * (N0 + (N0 + 2) * p) := by linarith
        have k7 : N1 * ((N0 + 2) * (1 - p)) ≤ N1 * N0 := by nlinarith
        nlinarith
      · exact two h (by linarith) h5
    · linarith
end EL.Gen
