/-
  **Theorem 20 of the paper** (with Theorems 18 and 19 as T = 2, 3): one phosphatase on every tier of a path of T ≥ 2 tiers.
-/
import EnzymeLoadingLean.OnePSafe

set_option Elab.async false

namespace EL.Gen
open Finset

/-- the network: 0 = P on every tier, 1 = the kinase E1 of tier 0 (`ext18`) -/
def netP (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path T n ext18 hn ⟨0, by simp [ext18]⟩ (fun e => ⟨0, hT, by fin_cases e <;> simp [ext18]⟩)

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (L : ℕ) (W : ℝ)

/-- what the test says about the numbers -/
theorem factsP (v : Fin 2 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest (L + 1) n ext18 W v lo hi a) :
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ v 1 ∧ v 1 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)) ∧
    (∀ t < L, ∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ a t ∧ a t ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)) ∧
    (∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (v 0) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t))) ∧
    (∃ t ≤ L, Sr (W + 1) (lo t) (hi t) (v 0)) ∧ Sr (W + 1) (lo 0) (hi 0) (v 1) := by
  refine ⟨fun u w huw h1 h2 => H.1.width 0 (by omega) u w huw (fun e he => by fin_cases e <;> assumption) (fun h => absurd h (lt_irrefl _)),
    fun t ht u w huw h1 h2 => H.1.width (t + 1) (by omega) u w huw (fun e he => by
      have : e = 0 := by simpa [ext18] using he
      rw [this]; exact h1) (fun _ => h2), ?_⟩
  let c : ℕ → Prop := fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (v 0) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t))
  have r := H.2 (fun e => if e = 0 then ∃ t ≤ L, Sr (W + 1) (lo t) (hi t) (v 0) else c 0 ∧ Sr (W + 1) (lo 0) (hi 0) (v 1)) c
    ⟨fun t ht h1 h2 => Or.inl ⟨h1, h2⟩, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht h1 h2 => Or.inr (Or.inr (Or.inl ⟨t, rfl, h2⟩)),
     fun t ht h1 h2 => Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))⟩
  · obtain ⟨r1, r2⟩ := r
    have a1 := r1 0; have a2 := r1 1
    simp at a1 a2
    exact ⟨fun t ht => r2 t (by omega), a1, a2.2⟩
  · by_cases h0 : e = 0
    · subst h0; exact Or.inr (Or.inl h2)
    · rw [ite_eq_right h0] at h1
      have : t = 0 := by by_contra h; simp [ext18, h] at he; exact h0 he
      subst this; exact h1.1
  · by_cases h0 : e = 0
    · subst h0; simp only [ite_true]; exact ⟨t, by omega, h2⟩
    · have : t = 0 := by by_contra h; simp [ext18, h] at he; exact h0 he
      subst this
      have e1 : e = 1 := by omega
      subst e1; simp only [one_ne_zero, ite_false]; exact ⟨h1, h2⟩

include hn in
/-- z_P = 0: everything is 0 -/
theorem zeroP (hω : ∀ t ≤ L, (n t : ℝ) + 1 ≤ W + 1) (v : Fin 2 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest (L + 1) n ext18 W v lo hi a) (h0 : v 0 = 0) :
    (∀ e, v e = 0) ∧ ∀ t < L + 1, lo t = 0 ∧ hi t = 0 := by
  obtain ⟨w0, w, c, -, he⟩ := factsP n L W v lo hi a H
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have nE : ∀ l h, ¬ Er l h (v 0) := fun l h h' => by rw [h0] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
  rw [h0] at w0 w
  have hm := fun t (ht : t ≤ L) => H.1.mem t (by omega)
  -- a top form that is explained by the next tier is 0
  have key : ∀ k t, t + k + 1 = L → Sr (W + 1) (lo (t + 1)) (hi (t + 1)) (a t) → a t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht h
      have m := hm (t + 1) (by omega)
      by_contra hne
      have hw := w t (by omega) (min (a t) 0) (max (a t) 0) (by rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.le]) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      have hω' := hω (t + 1) (by omega); have hN' := hN (t + 1)
      have cc : (lo (t + 1) ≤ 0 ∧ 0 ≤ hi (t + 1)) ∨ Er (lo (t + 1)) (hi (t + 1)) (a t) := by
        rcases c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨h, _⟩
        exacts [Or.inl h, absurd h (nE _ _), Or.inr (by obtain rfl : t = u := by omega
                                                        exact h), by omega]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [min_eq_left h1.le, max_eq_right h1.le] at hw
        have h2 : -((W + 1) * a t) ≤ hi (t + 1) := by rcases h with h | h; exacts [by linarith [h.1], h.2]
        rcases cc with h | h | h <;> nlinarith
      · rw [min_eq_right h1.le, max_eq_left h1.le] at hw
        have h2 : lo (t + 1) ≤ -((W + 1) * a t) := by rcases h with h | h; exacts [h.2, by linarith [h.1]]
        rcases cc with h | h | h <;> nlinarith
    | succ k ih =>
      intro t ht h
      have m := hm (t + 1) (by omega)
      by_contra hne
      have hw := w t (by omega) (min (a t) 0) (max (a t) 0) (by rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.le]) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      have hω' := hω (t + 1) (by omega); have hN' := hN (t + 1)
      have cc : (lo (t + 1) ≤ 0 ∧ 0 ≤ hi (t + 1)) ∨ Er (lo (t + 1)) (hi (t + 1)) (a t) := by
        rcases c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
        exacts [Or.inl h, absurd h (nE _ _), Or.inr (by obtain rfl : t = u := by omega
                                                        exact h), Or.inl (by rw [ih (t + 1) (by omega) h] at m; exact m)]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [min_eq_left h1.le, max_eq_right h1.le] at hw
        have h2 : -((W + 1) * a t) ≤ hi (t + 1) := by rcases h with h | h; exacts [by linarith [h.1], h.2]
        rcases cc with h | h | h <;> nlinarith
      · rw [min_eq_right h1.le, max_eq_left h1.le] at hw
        have h2 : lo (t + 1) ≤ -((W + 1) * a t) := by rcases h with h | h; exacts [h.2, by linarith [h.1]]
        rcases cc with h | h | h <;> nlinarith
  have mixed : ∀ t ≤ L, (∀ u, t = u + 1 → a u = 0) → lo t ≤ 0 ∧ 0 ≤ hi t := fun t ht hu => by
    rcases c t ht with h | h | ⟨u, hu', h⟩ | ⟨h1, h⟩
    · exact h
    · exact absurd h (nE _ _)
    · rw [hu u hu'] at h; rcases h with h | h <;> linarith [h.2.1]
    · have := key (L - t - 1) t (by omega) h
      have m := hm t ht; rw [this] at m; exact m
  have sr0 : ∀ l h : ℝ, l ≤ 0 → 0 ≤ h → Sr (W + 1) l h 0 := fun l h _ hh => Or.inr ⟨le_rfl, by linarith⟩
  have m0 := mixed 0 (Nat.zero_le _) (fun u hu => by omega)
  obtain ⟨r1, r2, r3⟩ := zero_y (n 0) (W + 1) (lo 0) (hi 0) (v 1) (hN 0) (by linarith [hω 0 (Nat.zero_le _)]) m0.1 m0.2 he w0
  have all : ∀ t ≤ L, lo t = 0 ∧ hi t = 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨r2, r3⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, q⟩ := ih (by omega)
      have m := hm t (by omega)
      have ha : a t = 0 := le_antisymm (by linarith) (by linarith)
      have hx := mixed (t + 1) ht (fun u hu => by obtain rfl : t = u := by omega
                                                  exact ha)
      have := zero_y (n (t + 1)) (W + 1) (lo (t + 1)) (hi (t + 1)) 0 (hN _) (by linarith [hω (t + 1) ht]) hx.1 hx.2 (sr0 _ _ hx.1 hx.2)
        (fun u w' huw x _ => w t (by omega) u w' huw x (by rw [ha]; exact x))
      exact this.2
  exact ⟨fun e => by fin_cases e <;> assumption, fun t ht => all t (by omega)⟩

/-! ### the unsafe side: values that can be reached -/

/-- tiers 0 .. t with the values h of the top forms: every tier is less than n |h(t-1) - 1| wide; (K) the tier is explained by P, or
(U) by the tier before; from the tier i of both signs on, (U) only -/
structure Run (W : ℝ) (t : ℕ) (r : Prop) (x e : ℝ) (l h : ℕ → ℝ) : Prop where
  top : h t = x
  e0 : e ≠ 0
  w0 : |h 0 - l 0| < n 0 * |1 - e|
  s0 : (h 0 + (W + 1) * e) * e < 0
  w : ∀ u < t, |h (u + 1) - l (u + 1)| < n (u + 1) * |h u - 1|
  c0 : (l 0 + 1) * h 0 < 0 ∨ (r ∧ l 0 * h 0 < 0)
  c : ∀ u < t, (l (u + 1) + 1) * h (u + 1) < 0 ∨ (l (u + 1) + h u) * h (u + 1) < 0 ∨ (r ∧ l (u + 1) * h (u + 1) < 0)
  m : r → ∃ i ≤ t, l i * h i < 0 ∧ ∀ u < t, i ≤ u → (l (u + 1) + h u) * h (u + 1) < 0

/-- one more tier -/
theorem Run.next {W : ℝ} {t : ℕ} {r : Prop} {x e : ℝ} {l h : ℕ → ℝ} (H : Run n W t r x e l h) (r' : Prop) (y l' : ℝ) (hw : |y - l'| < n (t + 1) * |x - 1|)
    (hr : r → r') (hc : (l' + 1) * y < 0 ∨ (l' + x) * y < 0 ∨ (r' ∧ l' * y < 0)) (hm : r' → (r ∧ (l' + x) * y < 0) ∨ l' * y < 0) :
    Run n W (t + 1) r' y e (Function.update l (t + 1) l') (Function.update h (t + 1) y) := by
  have g : ∀ (f : ℕ → ℝ) (z : ℝ) u, u ≤ t → Function.update f (t + 1) z u = f u := fun f z u hu => Function.update_of_ne (by omega) _ _
  have g' : ∀ (f : ℕ → ℝ) (z : ℝ), Function.update f (t + 1) z (t + 1) = z := fun f z => Function.update_self _ _ _
  refine ⟨g' _ _, H.e0, by rw [g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.w0, by rw [g _ _ 0 (by omega)]; exact H.s0, fun u hu => ?_, ?_, fun u hu => ?_, fun h1 => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact H.w u h2
    · rw [g', g', g _ _ u le_rfl, H.top]; exact hw
  · rw [g _ _ 0 (by omega), g _ _ 0 (by omega)]; exact H.c0.imp id (fun h => ⟨hr h.1, h.2⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h2 | rfl
    · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact (H.c u h2).imp id (fun h => h.imp id (fun h => ⟨hr h.1, h.2⟩))
    · rw [g', g', g _ _ u le_rfl, H.top]; exact hc
  · rcases hm h1 with ⟨h2, h3⟩ | h3
    · obtain ⟨i, hi, h4, h5⟩ := H.m h2
      refine ⟨i, by omega, by rw [g _ _ i hi, g _ _ i hi]; exact h4, fun u hu hiu => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with h6 | rfl
      · rw [g _ _ (u + 1) (by omega), g _ _ (u + 1) (by omega), g _ _ u (by omega)]; exact h5 u h6 hiu
      · rw [g', g', g _ _ u le_rfl, H.top]; exact h3
    · exact ⟨t + 1, le_rfl, by rw [g', g']; exact h3, fun u hu hiu => by omega⟩

/-- the values s of the negative (b = true) or u of the positive top form that can be reached come above every number below q -/
def Reach (W : ℝ) (t : ℕ) (r : Prop) (b : Bool) (q : ℝ) : Prop := ∀ y < q, ∃ x, y < x ∧ ∃ e l h, Run n W t r (if b then -(1 + x) else 1 + x) e l h

/-- the least value of s and of u -/
def low (b : Bool) : ℝ := if b then -1 else 0

/-- the steps of a chain: from a value near q to values near q' -/
theorem Reach.step {W : ℝ} {t : ℕ} {r : Prop} {b : Bool} {q : ℝ} (H : Reach n W t r b q) (r' : Prop) (b' : Bool) (q' : ℝ) (hq : low b < q)
    -- D: the width as a function of the old value, π: the pivot as a function of the old top form
    (hr : r → r') (D : ℝ → ℝ) (π : ℝ → ℝ) (hπ : ∀ x, low b < x → 0 ≤ π x) (hD : ∀ x, low b < x → D x = n (t + 1) * |(if b then -(1 + x) else 1 + x) - 1|)
    (hD0 : ∀ x, low b < x → 0 < D x) (hDc : ∀ y < q', ∃ y0 < q, ∀ x, y0 < x → low b < x → 1 + y < π x + D x)
    (hc : ∀ x, low b < x → ∀ l' : ℝ, (l' + (if b' then π x else -π x)) * (if b' then -1 else 1) < 0 →
      ((l' + 1) * (if b' then -1 else 1) < 0 ∨ (l' + (if b then -(1 + x) else 1 + x)) * (if b' then -1 else 1) < 0 ∨ (r' ∧ l' * (if b' then -1 else 1) < 0)) ∧
      (r' → (r ∧ (l' + (if b then -(1 + x) else 1 + x)) * (if b' then -1 else 1) < 0) ∨ l' * (if b' then -1 else 1) < 0)) :
    Reach n W (t + 1) r' b' q' := by
  intro y hy
  obtain ⟨y0, hy0, h1⟩ := hDc y hy
  obtain ⟨x, hx, e, l, h, hR⟩ := H (max y0 (low b)) (max_lt hy0 hq)
  have x0 : low b < x := (le_max_right _ _).trans_lt hx
  have h2 := h1 x ((le_max_left _ _).trans_lt hx) x0
  have h3 := hD0 x x0; have h4 := hπ x x0
  -- the new size M, between π and π + D and above 1 + y
  obtain ⟨M, m1, m2⟩ := exists_between (max_lt h2 (show π x < π x + D x by linarith))
  have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
  have mpos : 0 < M := by linarith
  -- the low form
  let c := (M - D x + π x) / 2
  have c1 : c < π x := by simp only [c]; linarith
  have c2 : M - D x < c := by simp only [c]; linarith
  refine ⟨M - 1, by linarith, e, ?_⟩
  cases b' with
  | true =>
    simp only [ite_true] at hc ⊢
    have h5 := hc x x0 (-c) (by nlinarith)
    refine ⟨_, _, hR.next n r' (-(1 + (M - 1))) (-c) ?_ hr ?_ ?_⟩
    · rw [← hD x x0, abs_lt]; constructor <;> linarith
    · have k : ∀ z : ℝ, z * -1 < 0 → z * -(1 + (M - 1)) < 0 := fun z hz => by nlinarith
      exact h5.1.imp (k _) (fun h => h.imp (k _) (fun h => ⟨h.1, k _ h.2⟩))
    · have k : ∀ z : ℝ, z * -1 < 0 → z * -(1 + (M - 1)) < 0 := fun z hz => by nlinarith
      exact fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hc ⊢
    have h5 := hc x x0 c (by nlinarith)
    refine ⟨_, _, hR.next n r' (1 + (M - 1)) c ?_ hr ?_ ?_⟩
    · rw [← hD x x0, abs_lt]; constructor <;> linarith
    · have k : ∀ z : ℝ, z * 1 < 0 → z * (1 + (M - 1)) < 0 := fun z hz => by nlinarith
      exact h5.1.imp (k _) (fun h => h.imp (k _) (fun h => ⟨h.1, k _ h.2⟩))
    · have k : ∀ z : ℝ, z * 1 < 0 → z * (1 + (M - 1)) < 0 := fun z hz => by nlinarith
      exact fun h => (h5.2 h).imp (fun h => ⟨h.1, k _ h.2⟩) (k _)

theorem low_neg (x : ℝ) (h : low true < x) : -1 < x := by simpa [low] using h
theorem low_pos (x : ℝ) (h : low false < x) : 0 < x := by simpa [low] using h

include hn in
/-- negative → negative through P, or through a tier of both signs -/
theorem Reach.fromN {W : ℝ} {t : ℕ} {r : Prop} {q : ℝ} (H : Reach n W t r true q) (hq : -1 < q) :
    (¬ r → Reach n W (t + 1) r true (n (t + 1) * (q + 2))) ∧ Reach n W (t + 1) r false ((n (t + 1) + 1) * q + 2 * n (t + 1)) ∧
    ∀ b', Reach n W (t + 1) True b' (n (t + 1) * (q + 2) - 1) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hq' : low true < q := by simpa [low] using hq
  have hD : ∀ x, low true < x → (n (t + 1) : ℝ) * (x + 2) = n (t + 1) * |(if true then -(1 + x) else 1 + x) - 1| := fun x hx => by
    have := low_neg x hx
    simp only [ite_true]; rw [abs_of_neg (by linarith)]; ring
  have hD0 : ∀ x, low true < x → 0 < (n (t + 1) : ℝ) * (x + 2) := fun x hx => mul_pos (by linarith) (by linarith [low_neg x hx])
  refine ⟨fun hr => ?_, ?_, fun b' => ?_⟩
  · refine H.step n r true _ hq' id (fun x => n (t + 1) * (x + 2)) (fun _ => 1) (fun _ _ => zero_le_one) hD hD0 (fun y hy => ⟨y / n (t + 1) - 2, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true] at hl ⊢; exact ⟨Or.inl hl, fun h => absurd h hr⟩
  · refine H.step n r false _ hq' id (fun x => n (t + 1) * (x + 2)) (fun x => 1 + x) (fun x hx => by linarith [low_neg x hx]) hD hD0 (fun y hy => ⟨(y - 2 * n (t + 1)) / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false] at hl ⊢; exact ⟨Or.inr (Or.inl hl), fun h => Or.inl ⟨h, hl⟩⟩
  · refine H.step n True b' _ hq' (fun _ => trivial) (fun x => n (t + 1) * (x + 2)) (fun _ => 0) (fun _ _ => le_rfl) hD hD0 (fun y hy => ⟨(y + 1) / n (t + 1) - 2, ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if b' then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩

include hn in
/-- positive → negative, or through a tier of both signs -/
theorem Reach.fromP {W : ℝ} {t : ℕ} {r : Prop} {q : ℝ} (H : Reach n W t r false q) (hq : 0 < q) :
    Reach n W (t + 1) r true ((n (t + 1) + 1) * q) ∧ ∀ b', Reach n W (t + 1) True b' (n (t + 1) * q - 1) := by
  have hN : (1 : ℝ) ≤ n (t + 1) := by exact_mod_cast hn _
  have hq' : low false < q := by simpa [low] using hq
  have hD : ∀ x, low false < x → (n (t + 1) : ℝ) * x = n (t + 1) * |(if false then -(1 + x) else 1 + x) - 1| := fun x hx => by
    have := low_pos x hx
    simp only [Bool.false_eq_true, ite_false, add_sub_cancel_left]; rw [abs_of_pos this]
  have hD0 : ∀ x, low false < x → 0 < (n (t + 1) : ℝ) * x := fun x hx => mul_pos (by linarith) (low_pos x hx)
  refine ⟨?_, fun b' => ?_⟩
  · refine H.step n r true _ hq' id (fun x => n (t + 1) * x) (fun x => 1 + x) (fun x hx => by linarith [low_pos x hx]) hD hD0 (fun y hy => ⟨y / (n (t + 1) + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false] at hl ⊢; exact ⟨Or.inr (Or.inl hl), fun h => Or.inl ⟨h, hl⟩⟩
  · refine H.step n True b' _ hq' (fun _ => trivial) (fun x => n (t + 1) * x) (fun _ => 0) (fun _ _ => le_rfl) hD hD0 (fun y hy => ⟨(y + 1) / n (t + 1), ?_, fun x hx _ => ?_⟩) (fun x _ l' hl => ?_)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)] at hx; linarith
    · have : l' * (if b' then -1 else 1) < 0 := by simpa using hl
      exact ⟨Or.inr (Or.inr ⟨trivial, this⟩), fun _ => Or.inr this⟩

theorem Reach.max {W : ℝ} {t : ℕ} {r : Prop} {b : Bool} {q q' : ℝ} (h : Reach n W t r b q) (h' : Reach n W t r b q') : Reach n W t r b (max q q') := fun y hy => by
  rcases lt_max_iff.1 hy with h1 | h1; exacts [h y h1, h' y h1]
theorem Reach.mono {W : ℝ} {t : ℕ} {r : Prop} {b : Bool} {q q' : ℝ} (h : Reach n W t r b q) (hq : q' ≤ q) : Reach n W t r b q' := fun y hy => h y (hy.trans_le hq)

include hn in
/-- tier 0, negative -/
theorem reach0 (W : ℝ) (hW : 0 < W) : Reach n W 0 False true (n 0) ∧ Reach n W 0 True true (n 0 - 1) := by
  have hN : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  constructor
  · intro y hy
    obtain ⟨x, x1, x2⟩ := exists_between (max_lt hy (by linarith : (0 : ℝ) < n 0))
    have x3 := (le_max_left _ _).trans_lt x1; have x4 := (le_max_right _ _).trans_lt x1
    obtain ⟨t, t0, c1, c2⟩ := (ev0.and ((ev (fun t => n 0 * (1 - t) - x - t) (by fun_prop) (by simp; linarith)).and (ev (fun t => 1 - (W + 2) * t) (by fun_prop) (by norm_num)))).exists
    have tW : 0 < W * t := mul_pos hW t0
    refine ⟨x, x3, t, fun _ => -(1 - t), fun _ => -(1 + x), ⟨by simp, t0.ne', ?_, by nlinarith, fun u hu => by omega, Or.inl (by nlinarith), fun u hu => by omega, fun h => h.elim⟩⟩
    rw [abs_of_pos (by linarith : 0 < 1 - t), abs_lt]; constructor <;> linarith
  · intro y hy
    obtain ⟨x, x1, x2⟩ := exists_between (max_lt hy (by linarith : (-1 : ℝ) < n 0 - 1))
    have x3 := (le_max_left _ _).trans_lt x1; have x4 := (le_max_right _ _).trans_lt x1
    obtain ⟨t, t0, c1, c2, c3⟩ := (ev0.and ((ev (fun t => n 0 * (1 - t) - 1 - x - t) (by fun_prop) (by simp; linarith)).and ((ev (fun t => 1 - (W + 2) * t) (by fun_prop) (by norm_num)).and
      (ev (fun t => 1 + x - (W + 1) * t) (by fun_prop) (by simp; linarith))))).exists
    have tW : 0 < W * t := mul_pos hW t0
    refine ⟨x, x3, t, fun _ => t, fun _ => -(1 + x), ⟨by simp, t0.ne', ?_, by nlinarith, fun u hu => by omega, Or.inr ⟨trivial, by nlinarith⟩, fun u hu => by omega, fun _ => ⟨0, le_rfl, by nlinarith, fun u hu => by omega⟩⟩⟩
    rw [abs_of_pos (by linarith : 0 < 1 - t), abs_lt]; constructor <;> linarith

include hn in
/-- tier 0, positive: up to ω n₀/(ω - n₀) - 1 -/
theorem reach0P (W : ℝ) (hd : 0 < W + 1 - n 0) : Reach n W 0 True false (n 0 - 1 + (n 0 : ℝ) ^ 2 / (W + 1 - n 0)) := by
  have hN : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  intro y hy
  have h1 : (max y 0 + 1) / n 0 - 1 < n 0 / (W + 1 - n 0) := by
    have e : (n 0 : ℝ) ^ 2 / (W + 1 - n 0) = n 0 * (n 0 / (W + 1 - n 0)) := by ring
    have p : 0 < (n 0 : ℝ) / (W + 1 - n 0) := div_pos (by linarith) hd
    rw [e] at hy
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
    rcases max_cases y 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  obtain ⟨g, g1, g2⟩ := exists_between (max_lt h1 (div_pos (by linarith) hd : 0 < (n 0 : ℝ) / (W + 1 - n 0)))
  have g3 := (le_max_left _ _).trans_lt g1; have g4 := (le_max_right _ _).trans_lt g1
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)] at g3
  rw [lt_div_iff₀ hd] at g2
  -- a top form M with max (1 + y, 1, ω g) < M < n₀ (1 + g)
  obtain ⟨M, m1, m2⟩ := exists_between (max_lt (show max y 0 + 1 < n 0 * (1 + g) by linarith) (show (W + 1) * g < n 0 * (1 + g) by linarith))
  have m3 := (le_max_left _ _).trans_lt m1; have m4 := (le_max_right _ _).trans_lt m1
  have m5 := le_max_left y 0; have m6 := le_max_right y 0
  refine ⟨M - 1, by linarith, -g, fun _ => (M - n 0 * (1 + g)) / 2, fun _ => 1 + (M - 1), ⟨by simp, by linarith [neg_ne_zero.2 g4.ne'], ?_, by nlinarith, fun u hu => by omega, Or.inr ⟨trivial, by nlinarith⟩,
    fun u hu => by omega, fun _ => ⟨0, le_rfl, by nlinarith, fun u hu => by omega⟩⟩⟩
  rw [abs_of_pos (by linarith : 0 < 1 - -g), abs_lt]; constructor <;> linarith

include hn in
/-- before a tier of both signs -/
theorem reach_q (W : ℝ) (hW : 0 < W) (t : ℕ) : Reach n W t False true (qp (fun u => (n u : ℝ)) t).1 ∧ (1 ≤ t → Reach n W t False false (qp (fun u => (n u : ℝ)) t).2 ∧ 0 < (qp (fun u => (n u : ℝ)) t).2) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction t with
  | zero => exact ⟨(reach0 n hn W hW).1, fun h => by omega⟩
  | succ t ih =>
    obtain ⟨q1, q2⟩ := qp_ge (fun u => (n u : ℝ)) hN t
    have a := ih.1.fromN n hn (by linarith)
    have hN' := hN (t + 1)
    refine ⟨?_, fun _ => ⟨a.2.1, by unfold qp; positivity⟩⟩
    unfold qp
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [max_eq_left (by simp [qp]; positivity)]; exact a.1 id
    · exact (a.1 id).max n ((ih.2 h).1.fromP n hn (ih.2 h).2).1

include hn in
/-- the first tier of both signs -/
theorem reach_p (W : ℝ) (hW : 0 < W) (t : ℕ) (b : Bool) : Reach n W (t + 1) True b (pv (fun u => (n u : ℝ)) (t + 1) - 1) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨q1, q2⟩ := qp_ge (fun u => (n u : ℝ)) hN t
  obtain ⟨r1, r2⟩ := reach_q n hn W hW t
  have a := (r1.fromN n hn (by linarith)).2.2 b
  have hN' := hN (t + 1)
  rw [show pv (fun u => (n u : ℝ)) (t + 1) = max ((n (t + 1) : ℝ) * ((qp (fun u => (n u : ℝ)) t).1 + 2)) (n (t + 1) * (qp (fun u => (n u : ℝ)) t).2) from rfl]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    rw [max_eq_left (by simp only [qp, mul_zero]; positivity)]; exact a
  · rw [← max_sub_sub_right]
    exact a.max n (((r2 h).1.fromP n hn (r2 h).2).2 b)

include hn in
/-- alternating signs to the last tier -/
theorem reach_alt (W : ℝ) (k : ℕ) : ∀ (t : ℕ) (b : Bool) (q : ℝ), (k % 2 = 0 ↔ b = true) → low b < q → Reach n W t True b q →
    Reach n W (t + k) True true (alt (fun u => (n u : ℝ)) k t q) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  induction k with
  | zero => intro t b q hb _ H; have : b = true := hb.1 rfl; subst this; exact H
  | succ k ih =>
    intro t b q hb hq H
    have hN' := hN (t + 1)
    rw [show t + (k + 1) = t + 1 + k by omega]; unfold alt
    cases b with
    | true =>
      have p : k % 2 = 1 := by have := hb.2 rfl; omega
      rw [ite_eq_left p]
      have hq' := low_neg q hq
      exact ih (t + 1) false _ ⟨fun h => by omega, fun h => by cases h⟩ (by simp only [low, Bool.false_eq_true, ite_false]; nlinarith) (H.fromN n hn hq').2.1
    | false =>
      have p : k % 2 = 0 := by
        by_contra h; have := hb.1 (by omega); cases this
      rw [ite_eq_right (by omega), add_zero]
      have hq' := low_pos q hq
      exact ih (t + 1) true _ ⟨fun _ => rfl, fun _ => p⟩ (by simp only [low, ite_true]; have : 0 < ((n (t + 1) : ℝ) + 1) * q := by positivity
                                                             linarith) (H.fromP n hn hq').1

/-- **a reached value above W at the last tier forces every law** -/
theorem unsafeP (hT : 0 < L + 1) (W : ℝ) (q : ℝ) (hq : W < q) (H : Reach n W L True true q) :
    ∃ (z : (netP (L + 1) hT n hn).Free → ℝ) (d : Fin (L + 1) → (netP (L + 1) hT n hn).Free → Prop),
      (netP (L + 1) hT n hn).Kin z ∧ (∀ l, (netP (L + 1) hT n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  obtain ⟨x, hx, e, l, h, R⟩ := H W hq
  have hN : ∀ u, (0 : ℝ) < n u := fun u => by exact_mod_cast hn u
  have ab : ∀ u w p q : ℝ, u ≤ p ∧ p ≤ w → u ≤ q ∧ q ≤ w → |p - q| ≤ w - u := fun u w p q a b => abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  refine path_unsafe hT W (fun j => if j = 0 then 1 else e) l h (fun t j => j = 0 ∧ t ≠ L) (fun t ht u w huw hE hU => ?_) (fun cE cT C => ?_)
  · have e0 := hE 0 (by simp only [ext18]; split_ifs <;> simp)
    simp only [ite_true] at e0
    rcases Nat.eq_zero_or_pos t with t0 | t0
    · subst t0
      have e1 := hE 1 (by simp [ext18])
      simp only [one_ne_zero, ite_false] at e1
      exact R.w0.trans_le (mul_le_mul_of_nonneg_left (ab u w 1 e e0 e1) (hN 0).le)
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (R.w s (by omega)).trans_le (mul_le_mul_of_nonneg_left (ab u w (h s) 1 (hU t0) e0) (hN _).le)
  · obtain ⟨i, hi, h1, h2⟩ := R.m trivial
    have m0 : ∀ t, (0 : Fin 2) ∈ ext18 t := fun t => by simp only [ext18]; split_ifs <;> simp
    have Ti : cT i := C.m i (by omega) h1
    have up : ∀ t, i ≤ t → t ≤ L → cT t := by
      intro t hit
      induction t, hit using Nat.le_induction with
      | base => intro _; exact Ti
      | succ t hit ih => intro ht; exact C.eU t (by omega) (ih (by omega)) (Or.inl (h2 t (by omega) hit))
    have hK : cE 0 := C.s L (by omega) 0 (m0 L) (by simp) (up L hi le_rfl) (Or.inr (by
      simp only [ite_true]; have := R.top; simp only [ite_true] at this; rw [this]; linarith))
    have all : ∀ t ≤ L, cT t := by
      intro t
      induction t with
      | zero =>
        intro _
        rcases R.c0 with h | ⟨_, h⟩
        · by_cases h0 : i = 0
          · rw [← h0]; exact Ti
          · exact C.e 0 (by omega) 0 (m0 0) ⟨rfl, by omega⟩ hK (Or.inl (by simpa using h))
        · exact C.m 0 (by omega) h
      | succ t ih =>
        intro ht
        rcases R.c t (by omega) with h | h | ⟨_, h⟩
        · by_cases h0 : i ≤ t + 1
          · exact up _ h0 ht
          · exact C.e (t + 1) (by omega) 0 (m0 _) ⟨rfl, by omega⟩ hK (Or.inl (by simpa using h))
        · exact C.eU t (by omega) (ih (by omega)) (Or.inl h)
        · exact C.m _ (by omega) h
    have hE : cE 1 := C.s 0 (by omega) 1 (by simp [ext18]) (by simp) (all 0 (by omega)) (Or.inr (by simpa using R.s0))
    exact ⟨fun j => by fin_cases j <;> assumption, fun t ht => all t (by omega)⟩
end

set_option maxHeartbeats 1000000 in
/-- **Theorem 20 of the paper**: one phosphatase on every tier of a path of L + 1 ≥ 2 tiers -/
theorem Theorem20 (L : ℕ) (hL : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (netP (L + 1) (Nat.succ_pos L) n hn).Exact (W20 (fun u => (n u : ℝ)) L) := by
  have hN : ∀ u, (1 : ℝ) ≤ n u := fun u => by exact_mod_cast hn u
  obtain ⟨q, pp, R, P, δ, G, r1, r2, r3⟩ := tgt_of_ge (fun u => (n u : ℝ)) hN L hL _ le_rfl
  -- W* is large
  have mono : ∀ k t, t + k = L → R t ≤ R L := by
    intro k
    induction k with
    | zero => intro t h; rw [← h]; exact le_rfl
    | succ k ih => intro t h; have := G.Rpos hN t (by omega); have := ih (t + 1) (by omega); linarith
  have big : ∀ t < L, 3 * (n (t + 1) : ℝ) - 1 ≤ W20 (fun u => (n u : ℝ)) L := fun t ht => by
    have h1 := G.Rf t ht; have h2 := (G.q1 t).1; have h3 := mono (L - (t + 1)) (t + 1) (by omega); have := hN (t + 1)
    rw [← r1]; nlinarith
  have big0 : (n 0 : ℝ) + 1 ≤ W20 (fun u => (n u : ℝ)) L := by
    have h1 := G.Rf 0 hL; have h3 := mono (L - 1) 1 (by omega); have := hN 0; have := hN (0 + 1)
    rw [← r1]; rw [G.q0] at h1; simp only [zero_add] at *; nlinarith
  have pW : 0 < W20 (fun u => (n u : ℝ)) L := by have := hN 0; linarith
  refine exact_of _ pW (path_safe _ pW (fun v lo hi a hd hc => ?_)) (fun W hW hlt => ?_)
  · generalize W20 (fun u => (n u : ℝ)) L = W at *
    have H : PTest (L + 1) n ext18 W v lo hi a := ⟨hd, hc⟩
    have hω : ∀ t < L, 2 * (n (t + 1) : ℝ) + 1 ≤ W + 1 := fun t ht => by have := big t ht; have := hN (t + 1); linarith
    refine zeroP n hn L W (fun t ht => ?_) v lo hi a H ?_
    · rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; linarith
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have := hω s (by omega); have := hN (s + 1); linarith
    · refine normalize n W (fun _ => True) 0 (fun v lo hi a H hv _ => ?_) (fun _ _ _ h => h) v lo hi a H trivial
      obtain ⟨w0, w, c, s, he⟩ := factsP n L W v lo hi a H
      rw [hv] at w0 w
      refine core20 (n := fun u => (n u : ℝ)) (L := L) (ω := W + 1) (lo := lo) (hi := hi) (a := a) (e := v 1) ⟨fun t ht => H.1.mem t (by omega), w0, w, fun t ht => ?_, ?_, he, ?_⟩ hN hω (by linarith) hL G (by linarith) r2 r3
      · rcases c t ht with h | h | h
        · exact Or.inl h
        · rw [hv] at h; rcases h with h | h; exacts [Or.inr (Or.inl ⟨h.1, h.2.2⟩), by linarith [h.2.1]]
        · exact Or.inr (Or.inr h)
      · obtain ⟨t, ht, h⟩ := s
        rw [hv] at h; rcases h with h | h; exacts [⟨t, ht, by linarith [h.2]⟩, by linarith [h.1]]
      · obtain ⟨t, ht, h⟩ := H.mixed (by omega); exact ⟨t, by omega, h⟩
  · -- the unsafe side
    have hD : 0 < (n 0 : ℝ) ^ 2 * pr (fun u => (n u : ℝ)) L 0 := mul_pos (by have := hN 0; positivity) (pr_pos _ hN _ _)
    have lin : ∀ t ≤ L, (t = 0 → L % 2 = 0) → W < alt (fun u => (n u : ℝ)) (L - t) t (pv (fun u => (n u : ℝ)) t - 1) →
      ∃ (z : (netP (L + 1) (Nat.succ_pos L) n hn).Free → ℝ) (d : Fin (L + 1) → (netP (L + 1) (Nat.succ_pos L) n hn).Free → Prop),
        (netP (L + 1) (Nat.succ_pos L) n hn).Kin z ∧ (∀ l, (netP (L + 1) (Nat.succ_pos L) n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := fun t ht h0 h => by
      have k : ∀ b : Bool, ((L - t) % 2 = 0 ↔ b = true) → low b < pv (fun u => (n u : ℝ)) t - 1 → Reach n W t True b (pv (fun u => (n u : ℝ)) t - 1) →
        ∃ (z : (netP (L + 1) (Nat.succ_pos L) n hn).Free → ℝ) (d : Fin (L + 1) → (netP (L + 1) (Nat.succ_pos L) n hn).Free → Prop),
        (netP (L + 1) (Nat.succ_pos L) n hn).Kin z ∧ (∀ l, (netP (L + 1) (Nat.succ_pos L) n hn).Forced W z d l) ∧ ∃ f, z f ≠ 0 := fun b h1 h2 h3 => by
        have := reach_alt n hn W (L - t) t b _ h1 h2 h3
        rw [show t + (L - t) = L by omega] at this
        exact unsafeP n hn L (Nat.succ_pos L) W _ h this
      rcases Nat.eq_zero_or_pos t with h4 | h4
      · subst h4
        exact k true ⟨fun _ => rfl, fun _ => h0 rfl⟩ (by simp only [low, ite_true, pv]; linarith [hN 0]) (reach0 n hn W hW).2
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have p : 2 ≤ pv (fun u => (n u : ℝ)) (s + 1) := by
          have := (qp_ge (fun u => (n u : ℝ)) hN s).1; have := hN (s + 1)
          unfold pv; exact le_max_of_le_left (by nlinarith)
        exact k (decide ((L - (s + 1)) % 2 = 0)) (by simp) (by unfold low; split_ifs <;> linarith) (reach_p n hn W hW s _)
    by_cases hlin : ∃ t ≤ L, (t = 0 → L % 2 = 0) ∧ W < alt (fun u => (n u : ℝ)) (L - t) t (pv (fun u => (n u : ℝ)) t - 1)
    · obtain ⟨t, ht, h0, h⟩ := hlin; exact lin t ht h0 h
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
      have h4 := reach_alt n hn W L 0 false _ ⟨fun h => by omega, fun h => by cases h⟩ (by
        simp only [low, Bool.false_eq_true, ite_false]
        have : 0 < (n 0 : ℝ) ^ 2 / (W + 1 - n 0) := div_pos (by have := hN 0; positivity) hd
        linarith [hN 0]) (reach0P n hn W hd)
      rw [zero_add] at h4
      refine unsafeP n hn L (Nat.succ_pos L) W _ ?_ h4
      rw [alt_affine _ L 0 _ (n 0 - 1), add_sub_cancel_left, ← mul_div_assoc, ← sub_lt_iff_lt_add', lt_div_iff₀ hd]
      linarith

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
theorem Theorem19 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : (netP 3 (by decide) n hn).Exact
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
