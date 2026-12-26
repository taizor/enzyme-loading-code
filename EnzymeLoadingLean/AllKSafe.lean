/-
  **Theorem 23, safe side: a kinase K on every tier of a path** (tiers 0 .. L; every tier has its own phosphatase).

  z_K = 1.  The top form of a tier is -x (negative) or y (positive).  From a tier to the next one (N sites) x and y grow at most as
      negative → negative:  1 + N (x + 1),      negative → positive:  x + N (x + 1),      positive → negative:  (N + 1) y.
  A tier with both signs gives at most N (x + 1) for either sign, or N y (negative), ω N y / (ω - N) (positive); one must exist.

  M t is the largest value of the *right* sign at tier t, from which alternation of signs ends at ω = W + 1 on the last tier;
  Q t = ∏ (n_j + 1), j > t.  After the first tier with both signs
      right sign: ≤ M t,     wrong sign: ≤ M t (1 + 2 / Q t) (positive), ≤ (M t - 1)(1 + 1 / Q t) (negative),
  or below the bound without a tier of both signs.  Every step preserves this (`invariant`).
-/
import EnzymeLoadingLean.TwoThresholds

set_option Elab.async false

namespace EL.Gen.AllK
open Finset

/-- the numbers of the test with z_K = 1; e t is the phosphatase of tier t -/
structure Num (n : ℕ → ℝ) (L : ℕ) (ω : ℝ) (lo hi a e : ℕ → ℝ) : Prop where
  mem : ∀ t ≤ L, lo t ≤ a t ∧ a t ≤ hi t
  w0 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ e 0 ∧ e 0 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)
  w : ∀ t < L, ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a t ∧ a t ≤ w) → (u ≤ e (t + 1) ∧ e (t + 1) ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)
  c : ∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t))
  s : ∃ t ≤ L, lo t ≤ -ω
  he : ∀ t ≤ L, Sr ω (lo t) (hi t) (e t)
  mix : ∃ t ≤ L, lo t ≤ 0 ∧ 0 ≤ hi t

/-- the classes of a tier, given the form a before it -/
def Cl (l h a a' : ℝ) : Prop := (l ≤ 0 ∧ 0 ≤ h) ∨ (h < 0 ∧ -h ≤ 1) ∨ Er l h a ∨ (0 < l ∧ a' < 1)

/-- a top form that is explained by the next tier lies in (-1, 1) -/
theorem small_e (N ω a l h a' e : ℝ) (hN : 1 ≤ N) (hω : 2 * N + 1 ≤ ω) (m : l ≤ a' ∧ a' ≤ h) (hs : Sr ω l h a) (he : Sr ω l h e) (c : Cl l h a a')
    (w : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) : -1 < a ∧ a < 1 := by
  constructor
  · by_contra hc; push Not at hc
    have h1 : -(ω * a) ≤ h := by rcases hs with h' | h'; exacts [by linarith [h'.1], h'.2]
    have h2 : (2 * N + 1) * -a ≤ ω * -a := mul_le_mul_of_nonneg_right hω (by linarith)
    have hl : l ≤ -a := by
      rcases c with h' | h' | (h' | h') | h'
      exacts [by linarith [h'.1], by linarith [m.1, m.2], by linarith [h'.2.1], h'.2.2, by linarith [m.1]]
    rcases le_or_gt e 1 with g | g
    · rcases le_or_gt a e with g' | g'
      · have := w a 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ ⟨g', g⟩; nlinarith
      · have := w e 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨g'.le, by linarith⟩ ⟨le_rfl, g⟩
        have h3 : -(ω * e) ≤ h := by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2]
        have h4 : (2 * N + 1) * -e ≤ ω * -e := mul_le_mul_of_nonneg_right hω (by linarith)
        nlinarith
    · have := w a e (by linarith) ⟨by linarith, g.le⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      have h3 : l ≤ -(ω * e) := by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]]
      have h4 : (2 * N + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω (by linarith)
      nlinarith
  · by_contra hc; push Not at hc
    have h1 : l ≤ -(ω * a) := by rcases hs with h' | h'; exacts [h'.2, by linarith [h'.1]]
    have h2 : (2 * N + 1) * a ≤ ω * a := mul_le_mul_of_nonneg_right hω (by linarith)
    have hl : -h ≤ a := by
      rcases c with h' | h' | (h' | h') | h'
      exacts [by linarith [h'.2], by linarith [h'.2], h'.2.2, by linarith [h'.2.1], by linarith [h'.1, m.1, m.2]]
    rcases le_or_gt e a with g | g
    · rcases le_or_gt 0 e with g' | g'
      · have := w 0 a (by linarith) ⟨by linarith, hc⟩ ⟨by linarith, le_rfl⟩ ⟨g', g⟩; nlinarith
      · have := w e a (by linarith) ⟨by linarith, hc⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, g⟩
        have h3 : -(ω * e) ≤ h := by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2]
        have h4 : (2 * N + 1) * -e ≤ ω * -e := mul_le_mul_of_nonneg_right hω (by linarith)
        nlinarith
    · have := w 0 e (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, g.le⟩ ⟨by linarith, le_rfl⟩
      have h3 : l ≤ -(ω * e) := by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]]
      have h4 : (2 * N + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω (by linarith)
      nlinarith

/-- **one step**: x bounds the negative side of the tier before, y the positive one -/
theorem step (N ω a l h a' e x y : ℝ) (hN : 1 ≤ N) (hx : 1 ≤ x) (h1 : -a < x) (h2 : a ≤ 1 ∨ a < y) (m : l ≤ a' ∧ a' ≤ h) (hω : N * (x + 1) ≤ ω) (hω2 : 2 * N + 1 ≤ ω)
    (w : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) (he : Sr ω l h e) (c : Cl l h a a') :
    ((l ≤ 0 ∧ 0 ≤ h) ∧ ((-l < N * (x + 1) ∧ a' < N * (x + 1)) ∨ (-l < N * y ∧ (ω - N) * a' < ω * (N * y)))) ∨
    (¬ (l ≤ 0 ∧ 0 ≤ h) ∧ ((1 + N * (x + 1) ≤ ω → -l < 1 + N * (x + 1)) ∨ -l < (N + 1) * y) ∧ (a' ≤ 1 ∨ a' < x + N * (x + 1))) := by
  have hNx : N ≤ N * x := le_mul_of_one_le_right (by linarith) hx
  rcases le_or_gt a 1 with ha | ha
  · -- the hull of K and of the form before is [min a 0, 1]
    have hu : min a 0 ≤ 0 := min_le_right _ _
    have hs : N * (1 - min a 0) ≤ N * (x + 1) := mul_le_mul_of_nonneg_left (by rcases min_cases a 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith) (by linarith)
    have hma : -min a 0 < x := by rcases min_cases a 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    -- inside the hull
    have inn : min a 0 ≤ e → e ≤ 1 → h - l < N * (x + 1) := fun g g' =>
      (w (min a 0) 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨min_le_left _ _, ha⟩ ⟨g, g'⟩).trans_le hs
    -- above
    have abv : 1 < e → l ≤ -(ω * e) ∧ h - l < N * (e + x) := fun g => by
      have := w (min a 0) e (by linarith) ⟨by linarith, g.le⟩ ⟨min_le_left _ _, by linarith⟩ ⟨by linarith, le_rfl⟩
      exact ⟨by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]], this.trans (mul_lt_mul_of_pos_left (by linarith) (by linarith))⟩
    -- below
    have blw : e < min a 0 → -(ω * e) ≤ h ∧ h - l < N * (1 - e) := fun g =>
      ⟨by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2], w e 1 (by linarith) ⟨by linarith, le_rfl⟩ ⟨g.le.trans (min_le_left _ _), ha⟩ ⟨le_rfl, by linarith⟩⟩
    by_cases hm : l ≤ 0 ∧ 0 ≤ h
    · left; refine ⟨hm, Or.inl ?_⟩
      rcases lt_or_ge e (min a 0) with g | g
      · obtain ⟨b1, b2⟩ := blw g
        have g0 : e < 0 := by linarith
        have b3 : (2 * N + 1) * -e ≤ ω * -e := mul_le_mul_of_nonneg_right hω2 (by linarith)
        have b4 : -e < 1 := by nlinarith
        have b5 : N * -e < N * 1 := mul_lt_mul_of_pos_left b4 (by linarith)
        constructor <;> nlinarith
      · rcases le_or_gt e 1 with g' | g'
        · have := inn g g'; constructor <;> linarith
        · exfalso
          obtain ⟨b1, b2⟩ := abv g'
          have : N * (x + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω (by linarith)
          nlinarith [mul_nonneg (by linarith : 0 ≤ N * x) (by linarith : 0 ≤ e - 1)]
    · right; refine ⟨hm, ?_⟩
      rcases lt_or_ge h 0 with hh | hh
      · -- negative
        have hh1 : -h ≤ 1 := by
          rcases c with h' | h' | (h' | h') | h'
          exacts [absurd h' hm, h'.2, by linarith [h'.2.2], by linarith [h'.1, m.1, m.2], by linarith [h'.1, m.1, m.2]]
        refine ⟨Or.inl fun hω' => ?_, Or.inl (by linarith)⟩
        have e0 : 0 ≤ e := by rcases he with h' | h'; exacts [h'.1, by nlinarith [h'.1, h'.2]]
        rcases le_or_gt e 1 with g' | g'
        · have := inn (by linarith) g'; linarith
        · exfalso
          obtain ⟨b1, b2⟩ := abv g'
          have : (1 + N * (x + 1)) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω' (by linarith)
          nlinarith [mul_nonneg (by linarith : 0 ≤ N * x) (by linarith : 0 ≤ e - 1)]
      · -- positive
        have hl : 0 < l := by by_contra hc; push Not at hc; exact hm ⟨hc, hh⟩
        refine ⟨Or.inl fun _ => by nlinarith, ?_⟩
        rcases c with h' | h' | (h' | h') | h'
        · exact absurd h' hm
        · linarith [h'.1]
        · linarith [h'.1]
        · right
          have e0 : e ≤ 0 := by rcases he with h' | h'; exacts [by nlinarith [h'.1, h'.2], h'.1]
          rcases lt_or_ge e (min a 0) with g | g
          · obtain ⟨b1, b2⟩ := blw g
            have b0 : -a < -e := by have := min_le_left a 0; linarith
            have b3 : (2 * N + 1) * -e ≤ ω * -e := mul_le_mul_of_nonneg_right hω2 (by linarith)
            have b4 : -e < 1 := by nlinarith [h'.2.2]
            have b5 : N * -e < N * 1 := mul_lt_mul_of_pos_left b4 (by linarith)
            linarith [h'.2.2]
          · have := inn g (by linarith); linarith [h'.2.2]
        · exact Or.inl h'.2.le
  · have hy : a < y := by rcases h2 with h | h; exacts [by linarith, h]
    have hNy : N * a < N * y := mul_lt_mul_of_pos_left hy (by linarith)
    have hsN : N * 1 < N * a := mul_lt_mul_of_pos_left ha (by linarith)
    -- not above a
    have hea : -h ≤ a → e ≤ a := fun hh => by
      by_contra g; push Not at g
      have b1 : l ≤ -(ω * e) := by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]]
      have := w 1 e (by linarith) ⟨le_rfl, by linarith⟩ ⟨ha.le, g.le⟩ ⟨by linarith, le_rfl⟩
      have : (2 * N + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω2 (by linarith)
      nlinarith
    have inn : 0 ≤ e → e ≤ a → h - l < N * y := fun g g' => by
      have := w 0 a (by linarith) ⟨by linarith, ha.le⟩ ⟨by linarith, le_rfl⟩ ⟨g, g'⟩; linarith
    by_cases hm : l ≤ 0 ∧ 0 ≤ h
    · left; refine ⟨hm, Or.inr ?_⟩
      have g := hea (by linarith)
      rcases le_or_gt 0 e with g' | g'
      · have := inn g' g
        refine ⟨by linarith, ?_⟩
        have h3 : (ω - N) * a' ≤ (ω - N) * h := mul_le_mul_of_nonneg_left m.2 (by linarith)
        have h4 : (ω - N) * h ≤ ω * h := mul_le_mul_of_nonneg_right (by linarith) hm.2
        have h5 : ω * h < ω * (N * y) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        linarith
      · have b1 : -(ω * e) ≤ h := by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2]
        have b2 := w e a (by linarith) ⟨by linarith, ha.le⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, g⟩
        have b3 : N * -e ≤ ω * -e := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        refine ⟨by linarith, ?_⟩
        have h3 : (ω - N) * a' ≤ (ω - N) * h := mul_le_mul_of_nonneg_left m.2 (by linarith)
        have h4 : ω * h < ω * (N * (y - e)) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have h5 : N * -(ω * e) ≤ N * h := mul_le_mul_of_nonneg_left b1 (by linarith)
        linarith
    · right; refine ⟨hm, ?_⟩
      rcases lt_or_ge h 0 with hh | hh
      · have hh1 : -h ≤ a := by
          rcases c with h' | h' | (h' | h') | h'
          exacts [absurd h' hm, by linarith [h'.2], h'.2.2, by linarith [h'.1, m.1, m.2], by linarith [h'.1, m.1, m.2]]
        have e0 : 0 ≤ e := by rcases he with h' | h'; exacts [h'.1, by nlinarith [h'.1, h'.2]]
        exact ⟨Or.inr (by linarith [inn e0 (hea hh1)]), Or.inl (by linarith)⟩
      · have hl : 0 < l := by by_contra hc; push Not at hc; exact hm ⟨hc, hh⟩
        refine ⟨Or.inl fun _ => by nlinarith, ?_⟩
        rcases c with h' | h' | (h' | h') | h'
        exacts [absurd h' hm, by linarith [h'.1], by linarith [h'.1], by linarith [h'.2.1], Or.inl h'.2.le]

section
variable {n : ℕ → ℝ} {L : ℕ} {ω : ℝ} {lo hi a e : ℕ → ℝ}

theorem Num.small (H : Num n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t ≤ L, 2 * n t + 1 ≤ ω) (k : ℕ) :
    ∀ t, t + k + 1 = L → Sr ω (lo (t + 1)) (hi (t + 1)) (a t) → -1 < a t ∧ a t < 1 := by
  induction k with
  | zero =>
    intro t ht h
    have m := H.mem (t + 1) (by omega)
    refine small_e (n (t + 1)) ω (a t) _ _ _ _ (hn _) (hω _ (by omega)) m h (H.he _ (by omega)) ?_ (H.w t (by omega))
    rcases H.c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · omega
  | succ k ih =>
    intro t ht h
    have m := H.mem (t + 1) (by omega)
    refine small_e (n (t + 1)) ω (a t) _ _ _ _ (hn _) (hω _ (by omega)) m h (H.he _ (by omega)) ?_ (H.w t (by omega))
    rcases H.c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · have h' := ih (t + 1) (by omega) h
      rcases lt_or_ge (hi (t + 1)) 0 with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
      · rcases le_or_gt (lo (t + 1)) 0 with h2 | h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h'.2⟩))

/-- the classes without the rule (S) -/
theorem Num.cls (H : Num n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t ≤ L, 2 * n t + 1 ≤ ω) (t : ℕ) (ht : t ≤ L) :
    (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (0 < lo t ∧ a t < 1) := by
  rcases H.c t ht with h | h | h | ⟨h1, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have h' := H.small hn hω (L - t - 1) t (by omega) h
    have m := H.mem t ht
    rcases lt_or_ge (hi t) 0 with h1 | h1
    · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
    · rcases le_or_gt (lo t) 0 with h2 | h2
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h'.2⟩))

/-- the numbers of the invariant: q, p bound the negative and the positive side, less 1, before a tier with both signs -/
structure Tgt (n : ℕ → ℝ) (L : ℕ) (ω : ℝ) (q p M Q : ℕ → ℝ) : Prop where
  q0 : q 0 = n 0
  q1 : ∀ t, 1 ≤ q t ∧ 0 ≤ p t
  qf : ∀ t, n (t + 1) * (q t + 2) ≤ q (t + 1)
  qm : ∀ t, (n (t + 1) + 1) * p t + n (t + 1) ≤ q (t + 1)
  pg : ∀ t, (n (t + 1) + 1) * q t + 2 * n (t + 1) ≤ p (t + 1)
  Rf : ∀ t < L, n (t + 1) * (q t + 2) ≤ M (t + 1)
  Rm : ∀ t < L, n (t + 1) * (p t + 1) ≤ M (t + 1)
  Rk : ∀ t < L, (L - t) % 2 = 0 → ω * (n (t + 1) * (p t + 1)) ≤ (ω - n (t + 1)) * M (t + 1)
  R0 : n 0 ≤ M 0
  R0k : L % 2 = 1 → ω * n 0 ≤ (ω - n 0) * M 0
  Me : ∀ t < L, (L - t) % 2 = 0 → M (t + 1) = (n (t + 1) + 1) * M t + n (t + 1)
  Mo : ∀ t < L, (L - t) % 2 = 1 → M (t + 1) = (n (t + 1) + 1) * M t
  QL : Q L = 1
  Qs : ∀ t < L, Q t = (n (t + 1) + 1) * Q (t + 1)
  hω : ∀ t ≤ L, Q t * M t ≤ ω

/-- the invariant at tier t -/
def Inv (L : ℕ) (q p M Q : ℕ → ℝ) (lo hi a : ℕ → ℝ) (t : ℕ) : Prop :=
  ((∀ u ≤ t, ¬ (lo u ≤ 0 ∧ 0 ≤ hi u)) ∧ (t < L → -lo t < 1 + q t ∧ (a t ≤ 1 ∨ a t < 1 + p t))) ∨
  ((L - t) % 2 = 0 ∧ -lo t < M t ∧ (2 ≤ M t ∨ -lo t < q t) ∧ (a t ≤ 1 ∨ a t < p t ∨ a t < M t + 2 * (M t / Q t))) ∨
  ((L - t) % 2 = 1 ∧ (a t ≤ 1 ∨ a t < M t) ∧ (-lo t < q t ∨ -lo t < M t - 1 + (M t - 1) / Q t))

theorem Tgt.Qpos {q p M Q : ℕ → ℝ} (G : Tgt n L ω q p M Q) (hn : ∀ u, 1 ≤ n u) (k : ℕ) : ∀ t, t + k = L → 1 ≤ Q t := by
  induction k with
  | zero => intro t h; obtain rfl : t = L := by omega
            rw [G.QL]
  | succ k ih => intro t h; rw [G.Qs t (by omega)]; have := ih (t + 1) (by omega); nlinarith [hn (t + 1)]

set_option maxHeartbeats 1000000 in
/-- **the invariant is preserved** -/
theorem invariant (H : Num n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t ≤ L, 2 * n t + 1 ≤ ω) {q p M Q : ℕ → ℝ} (G : Tgt n L ω q p M Q)
    (t : ℕ) (ht : t < L) (h : Inv L q p M Q lo hi a t) : Inv L q p M Q lo hi a (t + 1) := by
  have hN := hn (t + 1)
  have hω2 := hω (t + 1) ht
  have m := H.mem t ht.le
  have m' := H.mem (t + 1) ht
  have hc : Cl (lo (t + 1)) (hi (t + 1)) (a t) (a (t + 1)) := by
    rcases H.cls hn hω (t + 1) ht with h | h | ⟨u, hu, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hw := H.w t ht; have he := H.he (t + 1) ht
  obtain ⟨q1, p1⟩ := G.q1 t
  have qf := G.qf t; have qm := G.qm t; have pg := G.pg t
  have Rf := G.Rf t ht; have Rm := G.Rm t ht
  have hQ' := G.Qpos hn (L - (t + 1)) (t + 1) (by omega)
  have hQs := G.Qs t ht
  have hM := G.hω (t + 1) ht
  have hR0 : 0 ≤ M t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; linarith [G.R0, hn 0]
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have := G.Rf u (by omega); have := (G.q1 u).1; nlinarith [hn (u + 1)]
  have Rk := G.Rk t ht; have Me := G.Me t ht; have Mo := G.Mo t ht
  have two : t + 1 < L → 2 ≤ Q (t + 1) := fun ht' => by
    have := G.Qs (t + 1) ht'; have := G.Qpos hn (L - (t + 1 + 1)) (t + 1 + 1) (by omega); have := hn (t + 1 + 1); nlinarith
  have un : (∀ u ≤ t, ¬ (lo u ≤ 0 ∧ 0 ≤ hi u)) → ¬ (lo (t + 1) ≤ 0 ∧ 0 ≤ hi (t + 1)) → ∀ u ≤ t + 1, ¬ (lo u ≤ 0 ∧ 0 ≤ hi u) := fun h1 h2 u hu => by
    rcases Nat.lt_or_eq_of_le hu with h | rfl; exacts [h1 u (by omega), h2]
  unfold Inv at h ⊢
  generalize n (t + 1) = N at *; generalize lo (t + 1) = l' at *; generalize hi (t + 1) = h' at *; generalize a (t + 1) = a' at *
  generalize e (t + 1) = e' at *; generalize M (t + 1) = M' at *; generalize Q (t + 1) = Q' at *; generalize q (t + 1) = q' at *; generalize p (t + 1) = p' at *
  generalize M t = M0 at *; generalize q t = q0 at *; generalize p t = p0 at *
  have hNq : N ≤ N * q0 := le_mul_of_one_le_right (by linarith) q1
  have hM3 : 3 * N ≤ M' := by linarith
  have hM'0 : 0 ≤ M' := by linarith
  have hMω : M' ≤ ω := (le_mul_of_one_le_left hM'0 hQ').trans hM
  have hωN : 0 < ω - N := by linarith
  have hdiv : 0 ≤ M' / Q' := by positivity
  have hq'1 : 1 ≤ q' := by linarith
  -- κ ≤ 1 + 2 / Q'
  have hκ : ∀ z : ℝ, z ≤ M' → 0 ≤ z → (ω - N) * a' < ω * z → a' < M' + 2 * (M' / Q') := fun z hz z0 h1 => by
    have k1 : N ≤ (ω - N) * (2 / Q') := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have : Q' * (3 * N) ≤ ω := (mul_le_mul_of_nonneg_left hM3 (by linarith)).trans hM
      nlinarith
    have k2 : (ω - N) * (M' + 2 * (M' / Q')) = (ω - N) * M' + (ω - N) * (2 / Q') * M' := by ring
    have k3 : N * M' ≤ (ω - N) * (2 / Q') * M' := mul_le_mul_of_nonneg_right k1 hM'0
    have k4 : ω * z ≤ ω * M' := mul_le_mul_of_nonneg_left hz (by linarith)
    exact lt_of_mul_lt_mul_left (by linarith : (ω - N) * a' < (ω - N) * (M' + 2 * (M' / Q'))) hωN.le
  rcases h with ⟨h0, h1⟩ | ⟨par, h1, h2, h3⟩ | ⟨par, h1, h2⟩
  · obtain ⟨h1, h2⟩ := h1 ht
    rcases step N ω (a t) l' h' a' e' (1 + q0) (1 + p0) hN (by linarith) (by linarith) h2 m' (by linarith) hω2 hw he hc with ⟨hm, hb⟩ | ⟨hm, hb, hc⟩
    · right
      rcases Nat.mod_two_eq_zero_or_one (L - (t + 1)) with pa | pa
      · left
        rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact ⟨pa, by linarith, Or.inl (by linarith), Or.inr (Or.inr (by linarith))⟩
        · exact ⟨pa, by linarith, Or.inl (by linarith), Or.inr (Or.inr (by exact hκ _ (by linarith) (by positivity) b2))⟩
      · right
        rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact ⟨pa, Or.inr (by linarith), Or.inl (by linarith)⟩
        · refine ⟨pa, Or.inr ?_, Or.inl (by linarith)⟩
          have := Rk (by omega)
          rw [add_comm 1 p0] at b2
          exact lt_of_mul_lt_mul_left (b2.trans_le this) hωN.le
    · left
      refine ⟨un h0 hm, fun ht' => ?_⟩
      · have hQ2 := two ht'
        have : 2 * M' ≤ ω := (mul_le_mul_of_nonneg_right hQ2 hM'0).trans hM
        constructor
        · rcases hb with hb | hb
          · have := hb (by linarith); linarith
          · linarith
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
  · -- negative is the right sign at t, positive at t + 1
    have pa : (L - (t + 1)) % 2 = 1 := by omega
    have Me := Me par; have Rk := Rk par
    right; right; refine ⟨pa, ?_⟩
    have ht' : t + 1 < L := by omega
    have hQ2 := two ht'
    have hM1 : 1 ≤ M0 := by
      rcases Nat.eq_zero_or_pos t with h | h
      all_goals nlinarith
    have hω3 : 2 * M' ≤ ω := (mul_le_mul_of_nonneg_right hQ2 hM'0).trans hM
    have hdiv' : 0 ≤ (M' - 1) / Q' := div_nonneg (by linarith) (by linarith)
    -- the negative side of tier t
    obtain ⟨x, hx1, hxM, hx, hx2⟩ : ∃ x, 1 ≤ x ∧ x ≤ M0 ∧ -lo t < x ∧ (2 ≤ M0 ∨ x ≤ q0) := by
      rcases h2 with h2 | h2
      · exact ⟨M0, hM1, le_rfl, h1, Or.inl h2⟩
      · exact ⟨min M0 q0, le_min hM1 q1, min_le_left _ _, lt_min h1 h2, Or.inr (min_le_right _ _)⟩
    have hNx : N * x ≤ N * M0 := mul_le_mul_of_nonneg_left hxM (by linarith)
    have hneg : 1 + N * (x + 1) ≤ q' ∨ 1 + N * (x + 1) ≤ M' - 1 + (M' - 1) / Q' := by
      rcases hx2 with h | h
      · right; linarith
      · left; have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ N); linarith
    have hneg' : ∀ z, z < 1 + N * (x + 1) → (z < q' ∨ z < M' - 1 + (M' - 1) / Q') := fun z hz => hneg.imp hz.trans_le hz.trans_le
    rcases (show a t ≤ 1 ∨ (1 < a t ∧ a t < p0) ∨ (1 < a t ∧ a t < M0 + 2 * (M0 / Q t)) by
        rcases le_or_gt (a t) 1 with h | h
        · exact Or.inl h
        · rcases h3 with h' | h' | h'; exacts [by linarith, Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr ⟨h, h'⟩)]) with h4 | ⟨h5, h4⟩ | ⟨h5, h4⟩
    · rcases step N ω (a t) l' h' a' e' x 0 hN hx1 (by linarith) (Or.inl h4) m' (by linarith) hω2 hw he hc with ⟨_, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith), hneg' _ (by linarith)⟩
      · refine ⟨Or.inl ?_, Or.inl (by linarith)⟩
        by_contra hh; push Not at hh; nlinarith
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ (hb (by linarith)), Or.inl (by linarith)]
    · have k : N * p0 ≤ N * (p0 + 1) := by linarith
      rcases step N ω (a t) l' h' a' e' x p0 hN hx1 (by linarith) (Or.inr h4) m' (by linarith) hω2 hw he hc with ⟨_, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith), hneg' _ (by linarith)⟩
      · refine ⟨Or.inr ?_, Or.inl (by linarith)⟩
        have : ω * (N * p0) ≤ ω * (N * (p0 + 1)) := mul_le_mul_of_nonneg_left k (by linarith)
        exact lt_of_mul_lt_mul_left (by linarith : (ω - N) * a' < (ω - N) * M') hωN.le
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ (hb (by linarith)), Or.inl (by linarith)]
    · -- the wrong sign with its excess D = 2 M / Q
      have hD : (N + 1) * (2 * (M0 / Q t)) = 2 * M0 / Q' := by rw [hQs]; field_simp
      have hD2 : 2 * M0 / Q' ≤ (M' - 1) / Q' := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      have hD3 : 2 * M0 / Q' ≤ M0 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hD0 : 0 ≤ 2 * (M0 / Q t) := by rw [hQs]; positivity
      generalize 2 * (M0 / Q t) = D at *
      have hND : 0 ≤ N * D := by positivity
      rcases step N ω (a t) l' h' a' e' x (M0 + D) hN hx1 (by linarith) (Or.inr h4) m' (by linarith) hω2 hw he hc with ⟨_, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith), hneg' _ (by linarith)⟩
      · refine ⟨Or.inr ?_, Or.inr (by linarith)⟩
        have k : ω * (N * (M0 + D)) ≤ (ω - N) * M' := by
          have k1 : (N + 1) * (N * D) ≤ N * M0 := by
            have := mul_le_mul_of_nonneg_left (hD.le.trans hD3) (by linarith : 0 ≤ N); linarith
          have k2 : ω * (N * D) ≤ ω * M0 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
          rw [Me]
          have k3 : N * ((N + 1) * M0 + N) ≤ N * ω := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith
        exact lt_of_mul_lt_mul_left (b2.trans_le k) hωN.le
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ (hb (by linarith)), Or.inr (by linarith)]
  · -- positive is the right sign at t, negative at t + 1
    have pa : (L - (t + 1)) % 2 = 0 := by omega
    have Mo := Mo par
    right; left
    have hM1 : 1 ≤ M0 := by nlinarith
    -- the negative side of tier t
    obtain ⟨x, hx1, hx, b1, b2⟩ : ∃ x, 1 ≤ x ∧ -lo t < x ∧ 1 + N * (x + 1) ≤ M' ∧ (x + N * (x + 1) ≤ p' ∨ x + N * (x + 1) ≤ M' + 2 * (M' / Q')) := by
      rcases h2 with h2 | h2
      · exact ⟨q0, q1, h2, by linarith, Or.inl (by linarith)⟩
      · rcases le_or_gt 1 (M0 - 1 + (M0 - 1) / Q t) with g | g
        · have hD : (N + 1) * ((M0 - 1) / Q t) = (M0 - 1) / Q' := by rw [hQs]; field_simp
          have hD0 : 0 ≤ (M0 - 1) / Q t := by rw [hQs]; exact div_nonneg (by linarith) (by positivity)
          have hD2 : (M0 - 1) / Q' ≤ M0 - 1 := div_le_self (by linarith) hQ'
          have hD3 : (M0 - 1) / Q' ≤ M' / Q' := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
          refine ⟨_, g, h2, ?_, Or.inr ?_⟩
          · generalize (M0 - 1) / Q t = D at *; nlinarith
          · generalize (M0 - 1) / Q t = D at *; nlinarith
        · exact ⟨1, le_rfl, by linarith, by linarith, Or.inl (by linarith)⟩
    rcases step N ω (a t) l' h' a' e' x M0 hN hx1 (by linarith) h1 m' (by linarith) hω2 hw he hc with ⟨_, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ | ⟨_, hb, hc⟩
    · exact ⟨pa, by linarith, Or.inl (by linarith), Or.inr (Or.inr (by linarith))⟩
    · exact ⟨pa, by linarith, Or.inl (by linarith), Or.inr (Or.inr (by exact hκ _ (by linarith) (by positivity) c2))⟩
    · refine ⟨pa, ?_, Or.inl (by linarith), ?_⟩
      · rcases hb with hb | hb; exacts [(hb (by linarith)).trans_le b1, by linarith]
      · rcases hc with hc | hc
        · exact Or.inl hc
        · right; exact b2.imp hc.trans_le hc.trans_le

/-- **the safe side of Theorem 23, the numbers** -/
theorem core (H : Num n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t ≤ L, 2 * n t + 1 ≤ ω) (hL : 1 ≤ L) {q p M Q : ℕ → ℝ} (G : Tgt n L ω q p M Q) : False := by
  have hn0 := hn 0
  have m := H.mem 0 (Nat.zero_le _)
  have hω0 := hω 0 (Nat.zero_le _)
  obtain ⟨p1, p2⟩ := tier0 (n 0) ω (lo 0) (hi 0) (e 0) (hn 0) (by linarith) H.w0 (H.he 0 (Nat.zero_le _))
  have hc := H.cls hn hω 0 (Nat.zero_le _)
  have R0 := G.R0
  have hQ0 : 2 ≤ Q 0 := by have := G.Qs 0 (by omega); have := G.Qpos hn (L - (0 + 1)) (0 + 1) (by omega); have := hn (0 + 1); nlinarith
  have hωM := G.hω 0 (Nat.zero_le _)
  have base : Inv L q p M Q lo hi a 0 := by
    by_cases hm : lo 0 ≤ 0 ∧ 0 ≤ hi 0
    · obtain ⟨r1, r2⟩ := p1 hm.1 hm.2
      have r2' : (ω - n 0) * a 0 ≤ (ω - n 0) * hi 0 := mul_le_mul_of_nonneg_left m.2 (by linarith)
      right
      rcases Nat.mod_two_eq_zero_or_one L with pa | pa
      · left; refine ⟨by simpa using pa, by linarith, Or.inr (by rw [G.q0]; exact r1), Or.inr (Or.inr ?_)⟩
        have k1 : n 0 ≤ (ω - n 0) * (2 / Q 0) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]
          have : Q 0 * n 0 ≤ ω := (mul_le_mul_of_nonneg_left R0 (by linarith)).trans hωM
          nlinarith
        have k2 : (ω - n 0) * (M 0 + 2 * (M 0 / Q 0)) = (ω - n 0) * M 0 + (ω - n 0) * (2 / Q 0) * M 0 := by ring
        have k3 : n 0 * M 0 ≤ (ω - n 0) * (2 / Q 0) * M 0 := mul_le_mul_of_nonneg_right k1 (by linarith)
        have k4 : ω * n 0 ≤ ω * M 0 := mul_le_mul_of_nonneg_left R0 (by linarith)
        exact lt_of_mul_lt_mul_left (by linarith : (ω - n 0) * a 0 < (ω - n 0) * (M 0 + 2 * (M 0 / Q 0))) (by linarith)
      · right
        exact ⟨by simpa using pa, Or.inr (lt_of_mul_lt_mul_left (by linarith [G.R0k pa] : (ω - n 0) * a 0 < (ω - n 0) * M 0) (by linarith)), Or.inl (by rw [G.q0]; exact r1)⟩
    · left
      refine ⟨fun u hu => by obtain rfl : u = 0 := by omega
                             exact hm, fun _ => ⟨?_, ?_⟩⟩
      · rw [G.q0]
        rcases hc with h | h | ⟨u, hu, _⟩ | h
        exacts [absurd h hm, p2 h.1 h.2, by omega, by linarith [h.1]]
      · rcases hc with h | h | ⟨u, hu, _⟩ | h
        exacts [absurd h hm, Or.inl (by linarith), by omega, Or.inl h.2.le]
  have inv : ∀ t ≤ L, Inv L q p M Q lo hi a t := by
    intro t
    induction t with
    | zero => intro _; exact base
    | succ t ih => intro ht; exact invariant H hn hω G t (by omega) (ih (by omega))
  obtain ⟨t, ht, hs⟩ := H.s
  have hQt := G.Qpos hn (L - t) t (by omega)
  have hMt := G.hω t ht
  have hMω : 0 ≤ M t → M t ≤ ω := fun h => (le_mul_of_one_le_left h hQt).trans hMt
  have hω' : 0 < ω := by linarith
  have big : t < L → 1 + q t ≤ ω := fun ht' => by
    have h1 := G.Rf t ht'; have h2 := (G.q1 t).1; have h3 := G.hω (t + 1) ht'; have h4 := G.Qpos hn (L - (t + 1)) (t + 1) (by omega); have h5 := hn (t + 1)
    have h6 : q t + 2 ≤ n (t + 1) * (q t + 2) := le_mul_of_one_le_left (by linarith) h5
    have h7 : M (t + 1) ≤ Q (t + 1) * M (t + 1) := le_mul_of_one_le_left (by linarith) h4
    linarith
  rcases inv t ht with ⟨h, h1⟩ | ⟨_, h, _⟩ | ⟨pa, _, h | h⟩
  · rcases Nat.lt_or_eq_of_le ht with ht' | rfl
    · have := big ht'; linarith [(h1 ht').1]
    · obtain ⟨u, hu, hm⟩ := H.mix
      exact h u hu hm
  · rcases le_or_gt 0 (M t) with g | g
    · linarith [hMω g]
    · linarith
  · have := big (by omega); linarith
  · have ht' : t < L := by omega
    have hQ2 : 2 ≤ Q t := by have := G.Qs t ht'; have := G.Qpos hn (L - (t + 1)) (t + 1) (by omega); have := hn (t + 1); nlinarith
    rcases le_or_gt 1 (M t) with g | g
    · have : (M t - 1) / Q t ≤ M t - 1 := div_le_self (by linarith) hQt
      nlinarith
    · have : (M t - 1) / Q t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
end
end EL.Gen.AllK
