/-
  **Theorems 18, 21 and 24 of the paper** for the networks (`Theorem18`, `Theorem21`, `Theorem24`): the exact safe loading of two
  tiers with n₀ and n₁ sites, where tier 1 is driven by the top form of tier 0, and

    18: one phosphatase acts on both tiers;            21: one kinase acts on both tiers;            24: both do.
-/
import EnzymeLoadingLean.TwoTiers

set_option Elab.async false

namespace EL.Gen
open Finset

/-- Theorem 18: 0 = the phosphatase P (both tiers), 1 = the kinase E1 of tier 0 -/
def ext18 : ℕ → Finset (Fin 2) := fun t => if t = 0 then {0, 1} else {0}
/-- Theorem 21: 0 = the kinase K (both tiers), 1 and 2 = the phosphatases of tier 0 and tier 1 -/
def ext21 : ℕ → Finset (Fin 3) := fun t => if t = 0 then {0, 1} else {0, 2}
/-- Theorem 24: 0 = K, 1 = P, both on both tiers -/
def ext24 : ℕ → Finset (Fin 2) := fun _ => {0, 1}

def net18 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path 2 n ext18 hn ⟨0, by simp [ext18]⟩ (fun e => ⟨0, by norm_num, by fin_cases e <;> simp [ext18]⟩)
def net21 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path 2 n ext21 hn ⟨0, by simp [ext21]⟩ (fun e => by
  fin_cases e
  exacts [⟨0, by norm_num, by simp [ext21]⟩, ⟨0, by norm_num, by simp [ext21]⟩, ⟨1, by norm_num, by simp [ext21]⟩])
def net24 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path 2 n ext24 hn ⟨0, by simp [ext24]⟩ (fun e => ⟨0, by norm_num, by fin_cases e <;> simp [ext24]⟩)

/-- W* of Theorem 18: max (a, W_rr), a = n_down (n_up + 2) - 1, W_rr the largest root of
W² - (n_up - 1)(n_down + 2) W - (2 n_up - 1)(n_down + 1) -/
noncomputable def W18 (nu nd : ℝ) : ℝ := max (nd * (nu + 2) - 1) (root ((nu - 1) * (nd + 2)) ((2 * nu - 1) * (nd + 1)))
/-- W* of Theorem 21 -/
noncomputable def W21 (nA nB : ℝ) : ℝ := max (nB * (nA + 2) - 1) (nA * (nB + 2) - 1)
/-- W* of Theorem 24: W_q is the largest root of W² - (n₀(n₁ + 2) - 2) W - (2 n₀(n₁ + 1) - 1) -/
noncomputable def W24 (n0 n1 : ℝ) : ℝ := max (n1 * (n0 + 2) - 1) (root (n0 * (n1 + 2) - 2) (2 * n0 * (n1 + 1) - 1))

/-- Sr for a positive value -/
theorem Sr_neg {ω l h y : ℝ} (H : Sr ω l h y) : Sr ω (-h) (-l) (-y) := by
  rcases H with ⟨a, b⟩ | ⟨a, b⟩
  · right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith⟩

/-- a mixed tier on which all enzymes but y are 0 -/
theorem zero_y (N ω l h y : ℝ) (hN : 1 ≤ N) (hω : N ≤ ω) (hl : l ≤ 0) (hh : 0 ≤ h) (hy : Sr ω l h y)
    (w : ∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ y ∧ y ≤ w) → h - l < N * (w - u)) : y = 0 ∧ l = 0 ∧ h = 0 := by
  have y0 : y = 0 := by
    rcases lt_trichotomy y 0 with h0 | h0 | h0
    · have h1 := w y 0 h0 ⟨h0.le, le_rfl⟩ ⟨le_rfl, h0.le⟩
      have h2 : -(ω * y) ≤ h := by rcases hy with h' | h'; exacts [by linarith [h'.1], h'.2]
      nlinarith
    · exact h0
    · have h1 := w 0 y h0 ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩
      have h2 : l ≤ -(ω * y) := by rcases hy with h' | h'; exacts [h'.2, by linarith [h'.1]]
      nlinarith
  refine ⟨y0, ?_⟩
  have : h - l ≤ 0 := by
    by_contra hc; push Not at hc
    have hp : 0 < (h - l) / N := div_pos hc (by linarith)
    have h1 := w 0 ((h - l) / N) hp ⟨le_rfl, hp.le⟩ ⟨by rw [y0], by rw [y0]; exact hp.le⟩
    rw [sub_zero, mul_div_cancel₀ _ (by linarith : N ≠ 0)] at h1
    exact lt_irrefl _ h1
  constructor <;> linarith

/-- the shared enzyme at 0: everything is 0 -/
theorem zero_two (N0 N1 ω l0 h0 a l1 h1 e q : ℝ) (hN0 : 1 ≤ N0) (hN1 : 1 ≤ N1) (hω0 : N0 ≤ ω) (hω1 : N1 + 1 ≤ ω) (m0 : l0 ≤ a ∧ a ≤ h0) (m1 : l1 ≤ h1)
    (w0 : ∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ e ∧ e ≤ w) → h0 - l0 < N0 * (w - u))
    (w1 : ∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ q ∧ q ≤ w) → h1 - l1 < N1 * (w - u))
    (c0 : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ Sr ω l1 h1 a) (c1 : (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ 0 < a ∧ -h1 ≤ a) ∨ (0 < l1 ∧ a < 0 ∧ l1 ≤ -a))
    (he : Sr ω l0 h0 e) (hq : Sr ω l1 h1 q) : (e = 0 ∧ q = 0) ∧ (l0 = 0 ∧ h0 = 0) ∧ l1 = 0 ∧ h1 = 0 := by
  have pos : ∀ a l1 h1 q : ℝ, l1 ≤ h1 → 0 < a → Sr ω l1 h1 a → Sr ω l1 h1 q → (∀ u w : ℝ, u < w → (u ≤ 0 ∧ 0 ≤ w) → (u ≤ a ∧ a ≤ w) → (u ≤ q ∧ q ≤ w) → h1 - l1 < N1 * (w - u)) →
      ((l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ 0 < a ∧ -h1 ≤ a) ∨ (0 < l1 ∧ a < 0 ∧ l1 ≤ -a)) → False := by
    intro a l1 h1 q m1 a0 ha hq w1 c1
    have h2 : l1 ≤ -(ω * a) := by rcases ha with h' | h'; exacts [h'.2, by linarith [h'.1]]
    have h1neg : (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (h1 < 0 ∧ -h1 ≤ a) := by
      rcases c1 with h | h | h; exacts [Or.inl h, Or.inr ⟨h.1, h.2.2⟩, by linarith [h.2.1]]
    rcases le_or_gt 0 q with q0 | q0
    · have h3 : l1 ≤ -(ω * q) := by
        rcases hq with h' | h'; exacts [h'.2, by have : q = 0 := le_antisymm h'.1 q0; rw [this]; nlinarith]
      have hm : 0 < max a q := lt_max_of_lt_left a0
      have h4 := w1 0 (max a q) hm ⟨le_rfl, hm.le⟩ ⟨a0.le, le_max_left _ _⟩ ⟨q0, le_max_right _ _⟩
      have h5 : l1 ≤ -(ω * max a q) := by rcases max_cases a q with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      have h6 := le_max_left a q
      rcases h1neg with h | h <;> nlinarith
    · have h3 : -(ω * q) ≤ h1 := by rcases hq with h' | h'; exacts [by linarith [h'.1], h'.2]
      have h4 := w1 q a (by linarith) ⟨q0.le, a0.le⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      rcases h1neg with h | h <;> nlinarith
  have a0 : Sr ω l1 h1 a → a = 0 := fun h => by
    rcases lt_trichotomy a 0 with h' | h' | h'
    · exfalso
      refine pos (-a) (-h1) (-l1) (-q) (by linarith) (by linarith) (Sr_neg h) (Sr_neg hq) (fun u w huw x y z => ?_) ?_
      · have := w1 (-w) (-u) (by linarith) ⟨by linarith [x.2], by linarith [x.1]⟩ ⟨by linarith [y.2], by linarith [y.1]⟩ ⟨by linarith [z.2], by linarith [z.1]⟩
        linarith
      · rcases c1 with h | h | h
        · left; constructor <;> linarith [h.1, h.2]
        · right; right; exact ⟨by linarith, by linarith, by linarith⟩
        · right; left; exact ⟨by linarith, by linarith, by linarith⟩
    · exact h'
    · exact (pos a l1 h1 q m1 h' h hq w1 c1).elim
  have hm0 : l0 ≤ 0 ∧ 0 ≤ h0 := by
    rcases c0 with h | h
    · exact h
    · have := a0 h; rw [this] at m0; exact m0
  obtain ⟨r1, r2, r3⟩ := zero_y N0 ω l0 h0 e hN0 hω0 hm0.1 hm0.2 he w0
  have ha : a = 0 := le_antisymm (by linarith) (by linarith)
  have hm1 : l1 ≤ 0 ∧ 0 ≤ h1 := by rcases c1 with h | h | h; exacts [h, by linarith [h.2.1], by linarith [h.2.1]]
  obtain ⟨t1, t2, t3⟩ := zero_y N1 ω l1 h1 q hN1 (by linarith) hm1.1 hm1.2 hq (fun u w huw x y => w1 u w huw x (by rw [ha]; exact x) y)
  exact ⟨⟨r1, t1⟩, ⟨r2, r3⟩, t2, t3⟩

/-! ### from the test to the arithmetic -/

/-- the rule (E) for an enzyme value v on a tier (l, h) -/
def Er (l h v : ℝ) : Prop := (h < 0 ∧ 0 < v ∧ -h ≤ v) ∨ (0 < l ∧ v < 0 ∧ l ≤ -v)

section
variable (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ)

theorem facts18 (v : Fin 2 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest 2 n ext18 W v lo hi a) :
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ v 1 ∧ v 1 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)) ∧
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ a 0 ∧ a 0 ≤ w) → hi 1 - lo 1 < n 1 * (w - u)) ∧
    ((lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ Er (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)) ∧
    ((lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (a 0)) ∧
    (Sr (W + 1) (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (v 0)) ∧ Sr (W + 1) (lo 0) (hi 0) (v 1) := by
  refine ⟨fun u w huw h1 h2 => H.1.width 0 (by norm_num) u w huw (fun e he => by fin_cases e <;> assumption) (fun h => absurd h (lt_irrefl _)),
    fun u w huw h1 h2 => H.1.width 1 (by norm_num) u w huw (fun e he => by
      have : e = 0 := by simpa [ext18] using he
      rw [this]; exact h1) (fun _ => h2), ?_⟩
  let c0 := (lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ Er (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)
  let c1 := (lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (a 0)
  have r := H.2 (fun e => if e = 0 then Sr (W + 1) (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (v 0) else c0 ∧ Sr (W + 1) (lo 0) (hi 0) (v 1))
    (fun t => if t = 0 then c0 else c1) ⟨fun t ht h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht h1 h2 => ?_, fun t ht h1 h2 => ?_⟩
  · obtain ⟨r1, r2⟩ := r
    have a1 := r1 0; have a2 := r1 1; have a3 := r2 0 (by norm_num); have a4 := r2 1 (by norm_num)
    simp at a1 a2 a3 a4
    exact ⟨a3, a4, a1, a2.2⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp <;> exact Or.inl ⟨h1, h2⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · fin_cases e
      · simp; exact Or.inr (Or.inl h2)
      · simp at h1 ⊢; exact h1.1
    · have : e = 0 := by simpa [ext18] using he
      subst this; simp; exact Or.inr (Or.inl h2)
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · fin_cases e
      · simp; exact Or.inl h2
      · simp at h1 ⊢; exact ⟨h1, h2⟩
    · have : e = 0 := by simpa [ext18] using he
      subst this; simp; exact Or.inr h2
  · obtain rfl : t = 0 := by omega
    simp; exact Or.inr (Or.inr h2)
  · obtain rfl : t = 0 := by omega
    simp only [ite_true]; exact Or.inr (Or.inr h2)

theorem facts21 (v : Fin 3 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest 2 n ext21 W v lo hi a) :
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ v 1 ∧ v 1 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)) ∧
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ a 0 ∧ a 0 ≤ w) → (u ≤ v 2 ∧ v 2 ≤ w) → hi 1 - lo 1 < n 1 * (w - u)) ∧
    ((lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ Er (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)) ∧
    ((lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (a 0)) ∧
    (Sr (W + 1) (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (v 0)) ∧ Sr (W + 1) (lo 0) (hi 0) (v 1) ∧ Sr (W + 1) (lo 1) (hi 1) (v 2) := by
  have x0 : ∀ e ∈ ext21 0, e = 0 ∨ e = 1 := fun e he => by simpa [ext21] using he
  have x1 : ∀ e ∈ ext21 1, e = 0 ∨ e = 2 := fun e he => by simpa [ext21] using he
  refine ⟨fun u w huw h1 h2 => H.1.width 0 (by norm_num) u w huw (fun e he => by rcases x0 e he with rfl | rfl <;> assumption) (fun h => absurd h (lt_irrefl _)),
    fun u w huw h1 h2 h3 => H.1.width 1 (by norm_num) u w huw (fun e he => by rcases x1 e he with rfl | rfl <;> assumption) (fun _ => h2), ?_⟩
  let c0 := (lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ Er (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)
  let c1 := (lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (a 0)
  have r := H.2 (fun e => if e = 0 then Sr (W + 1) (lo 0) (hi 0) (v 0) ∨ Sr (W + 1) (lo 1) (hi 1) (v 0) else if e = 1 then c0 ∧ Sr (W + 1) (lo 0) (hi 0) (v 1) else c1 ∧ Sr (W + 1) (lo 1) (hi 1) (v 2))
    (fun t => if t = 0 then c0 else c1) ⟨fun t ht h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht h1 h2 => ?_, fun t ht h1 h2 => ?_⟩
  · obtain ⟨r1, r2⟩ := r
    have a1 := r1 0; have a2 := r1 1; have a5 := r1 2; have a3 := r2 0 (by norm_num); have a4 := r2 1 (by norm_num)
    simp at a1 a2 a3 a4 a5
    exact ⟨a3, a4, a1, a2.2, a5.2⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp <;> exact Or.inl ⟨h1, h2⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rcases x0 e he with rfl | rfl
      · simp; exact Or.inr (Or.inl h2)
      · simp at h1 ⊢; exact h1.1
    · rcases x1 e he with rfl | rfl
      · simp; exact Or.inr (Or.inl h2)
      · simp at h1 ⊢; exact h1.1
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rcases x0 e he with rfl | rfl
      · simp; exact Or.inl h2
      · simp at h1 ⊢; exact ⟨h1, h2⟩
    · rcases x1 e he with rfl | rfl
      · simp; exact Or.inr h2
      · simp at h1 ⊢; exact ⟨h1, h2⟩
  · obtain rfl : t = 0 := by omega
    simp; exact Or.inr (Or.inr h2)
  · obtain rfl : t = 0 := by omega
    simp only [ite_true]; exact Or.inr (Or.inr h2)

theorem facts24 (v : Fin 2 → ℝ) (lo hi a : ℕ → ℝ) (H : PTest 2 n ext24 W v lo hi a) :
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ v 1 ∧ v 1 ≤ w) → hi 0 - lo 0 < n 0 * (w - u)) ∧
    (∀ u w : ℝ, u < w → (u ≤ v 0 ∧ v 0 ≤ w) → (u ≤ a 0 ∧ a 0 ≤ w) → (u ≤ v 1 ∧ v 1 ≤ w) → hi 1 - lo 1 < n 1 * (w - u)) ∧
    ((lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ (Er (lo 0) (hi 0) (v 0) ∨ Er (lo 0) (hi 0) (v 1)) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)) ∧
    ((lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ (Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (v 1)) ∨ Er (lo 1) (hi 1) (a 0)) ∧
    ∀ e, Sr (W + 1) (lo 0) (hi 0) (v e) ∨ Sr (W + 1) (lo 1) (hi 1) (v e) := by
  refine ⟨fun u w huw h1 h2 => H.1.width 0 (by norm_num) u w huw (fun e he => by fin_cases e <;> assumption) (fun h => absurd h (lt_irrefl _)),
    fun u w huw h1 h2 h3 => H.1.width 1 (by norm_num) u w huw (fun e he => by fin_cases e <;> assumption) (fun _ => h2), ?_⟩
  let c0 := (lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ (Er (lo 0) (hi 0) (v 0) ∨ Er (lo 0) (hi 0) (v 1)) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0)
  let c1 := (lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ (Er (lo 1) (hi 1) (v 0) ∨ Er (lo 1) (hi 1) (v 1)) ∨ Er (lo 1) (hi 1) (a 0)
  have r := H.2 (fun e => Sr (W + 1) (lo 0) (hi 0) (v e) ∨ Sr (W + 1) (lo 1) (hi 1) (v e))
    (fun t => if t = 0 then c0 else c1) ⟨fun t ht h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht e he h1 h2 => ?_, fun t ht h1 h2 => ?_, fun t ht h1 h2 => ?_⟩
  · obtain ⟨r1, r2⟩ := r
    have a3 := r2 0 (by norm_num); have a4 := r2 1 (by norm_num)
    simp only [ite_true, one_ne_zero, ite_false] at a3 a4
    exact ⟨a3, a4, r1⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp <;> exact Or.inl ⟨h1, h2⟩
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> fin_cases e <;> simp only [ite_true, one_ne_zero, ite_false]
    · exact Or.inr (Or.inl (Or.inl h2))
    · exact Or.inr (Or.inl (Or.inr h2))
    · exact Or.inr (Or.inl (Or.inl h2))
    · exact Or.inr (Or.inl (Or.inr h2))
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    exacts [Or.inl h2, Or.inr h2]
  · obtain rfl : t = 0 := by omega
    simp; exact Or.inr (Or.inr h2)
  · obtain rfl : t = 0 := by omega
    simp only [ite_true]; exact Or.inr (Or.inr h2)

/-- normalization: the shared enzyme may be taken as 1 -/
theorem normalize {ε : Type} {T : ℕ} {ext : ℕ → Finset ε} (P : (ε → ℝ) → Prop) (e : ε) (h1 : ∀ v lo hi a, PTest T n ext W v lo hi a → v e = 1 → P v → False)
    (hs : ∀ v c, c ≠ 0 → P v → P (fun e => c * v e)) (v : ε → ℝ) (lo hi a : ℕ → ℝ) (H : PTest T n ext W v lo hi a) (hP : P v) : v e = 0 := by
  rcases lt_trichotomy (v e) 0 with h | h | h
  · exfalso
    have := H.neg.scale (-(v e))⁻¹ (inv_pos.2 (by linarith))
    refine h1 _ _ _ _ this (by rw [inv_neg, neg_mul_neg]; exact inv_mul_cancel₀ h.ne) ?_
    have := hs v ((v e)⁻¹) (inv_ne_zero h.ne) hP
    convert this using 2; rw [inv_neg, neg_mul_neg]
  · exact h
  · exact (h1 _ _ _ _ (H.scale (v e)⁻¹ (inv_pos.2 h)) (by field_simp) (hs v _ (inv_ne_zero h.ne') hP)).elim

theorem Norm_of (ω l0 h0 a l1 h1 v : ℝ) (E0 : Prop) (hv : v = 1) (m0 : l0 ≤ a ∧ a ≤ h0) (m1 : l1 ≤ h1)
    (c0 : (l0 ≤ 0 ∧ 0 ≤ h0) ∨ (Er l0 h0 v ∨ (h0 < 0 ∧ -h0 ≤ 1) ∨ E0) ∨ Sr ω l1 h1 a)
    (c1 : (l1 ≤ 0 ∧ 0 ≤ h1) ∨ (Er l1 h1 v ∨ (h1 < 0 ∧ -h1 ≤ 1) ∨ (0 < l1 ∧ l1 ≤ 1)) ∨ Er l1 h1 a)
    (s : Sr ω l0 h0 v ∨ Sr ω l1 h1 v) (mix : ∃ t < 2, (if t = 0 then l0 else l1) ≤ 0 ∧ 0 ≤ (if t = 0 then h0 else h1)) : Norm ω l0 h0 a l1 h1 E0 := by
  subst hv
  refine ⟨m0, m1, ?_, ?_, ?_, ?_⟩
  · rcases c0 with h | (h | h | h) | h
    · exact Or.inl h
    · rcases h with h | h; exacts [Or.inr (Or.inl ⟨h.1, h.2.2⟩), by linarith [h.2.1]]
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases c1 with h | (h | h | h) | h
    · exact Or.inl h
    · rcases h with h | h; exacts [Or.inr (Or.inl ⟨h.1, h.2.2⟩), by linarith [h.2.1]]
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, Or.inl h.2⟩))
    · rcases h with h | h; exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr ⟨h.1, Or.inr h.2⟩))]
  · rcases s with (h | h) | (h | h)
    · left; linarith [h.2]
    · linarith [h.1]
    · right; linarith [h.2]
    · linarith [h.1]
  · obtain ⟨t, ht, h⟩ := mix
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · left; simpa using h
    · right; simpa using h

include hn

/-- **Theorem 18 of the paper** -/
theorem Theorem18 : (net18 n hn).Exact (W18 (n 0) (n 1)) := by
  have N0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have N1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have hC : 0 < (2 * (n 0 : ℝ) - 1) * (n 1 + 1) := mul_pos (by linarith) (by linarith)
  have pW : 0 < W18 (n 0) (n 1) := lt_max_of_lt_left (by nlinarith)
  refine exact_of _ pW (path_safe _ pW (fun v lo hi a hd hc => ?_)) (fun W hW hlt => ?_)
  · have hA : (n 1 : ℝ) * (n 0 + 2) ≤ W18 (n 0) (n 1) + 1 := by have := le_max_left ((n 1 : ℝ) * (n 0 + 2) - 1) (root ((n 0 - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1))); unfold W18; linarith
    have hQ := root_ge _ _ _ hC.le (le_max_right ((n 1 : ℝ) * (n 0 + 2) - 1) (root ((n 0 - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1))))
    change 0 ≤ (W18 (n 0) (n 1)) ^ 2 - _ * (W18 (n 0) (n 1)) - _ at hQ
    generalize W18 (n 0) (n 1) = W at *
    have H : PTest 2 n ext18 W v lo hi a := ⟨hd, hc⟩
    have v0 : v 0 = 0 := by
      refine normalize n W (fun _ => True) 0 (fun v lo hi a H hv _ => ?_) (fun _ _ _ h => h) v lo hi a H trivial
      obtain ⟨w0, w1, c0, c1, s, he⟩ := facts18 n W v lo hi a H
      have m1 := H.1.mem 1 (by norm_num)
      rw [hv] at w0 w1
      refine core18 (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) (v 1) N0 N1 hA (by nlinarith) w0 he w1
        (Norm_of _ _ _ _ _ _ (v 0) _ hv (H.1.mem 0 (by norm_num)) (m1.1.trans m1.2) (by tauto) (by tauto) s ?_)
      obtain ⟨t, ht, h⟩ := H.mixed (by norm_num)
      refine ⟨t, ht, ?_⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simpa using h
    obtain ⟨w0, w1, c0, c1, s, he⟩ := facts18 n W v lo hi a H
    have m1 := H.1.mem 1 (by norm_num)
    have nE : ∀ l h, ¬ Er l h (v 0) := fun l h h' => by rw [v0] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
    rw [v0] at w0 w1
    obtain ⟨⟨r1, -⟩, ⟨r2, r3⟩, r4, r5⟩ := zero_two (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) (v 1) 0 N0 N1 (by nlinarith) (by nlinarith) (H.1.mem 0 (by norm_num)) (m1.1.trans m1.2)
      w0 (fun u w huw x y _ => w1 u w huw x y) (by have := nE (lo 0) (hi 0); tauto) (by have := nE (lo 1) (hi 1); rcases c1 with h | h | h | h <;> tauto) he
      (by unfold Sr; rcases le_total 0 (hi 1) with h | h; exacts [Or.inr ⟨le_rfl, by linarith⟩, Or.inl ⟨le_rfl, by linarith [m1.1, m1.2]⟩])
    refine ⟨fun e => by fin_cases e <;> assumption, fun t ht => ?_⟩
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    exacts [⟨r2, r3⟩, ⟨r4, r5⟩]
  · refine unsafe_two n hn ext18 _ _ 0 1 (by decide) (by simp [ext18]) (fun e he => by simpa [ext18] using he) (by simp [ext18]) W hW 1 ?_
    by_cases h : W + 1 < n 1 * (n 0 + 2)
    · exact Or.inl h
    · right; push Not at h
      have h1 : W < root ((n 0 - 1) * (n 1 + 2)) ((2 * n 0 - 1) * (n 1 + 1)) := by
        rcases lt_max_iff.1 hlt with h' | h'; exacts [by linarith, h']
      have h2 := root_lt _ _ _ hC hW h1
      have hd : 0 < W + 1 - n 0 := by nlinarith
      have h3 : (W + 1 + n 1) / ((n 1 + 1) * n 0) - 1 < n 0 / (W + 1 - n 0) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity), div_add_one hd.ne', div_mul_eq_mul_div, lt_div_iff₀ hd]; nlinarith
      have h4 : 0 < (n 0 : ℝ) / (W + 1 - n 0) := div_pos (by linarith) hd
      obtain ⟨s, s1, s2⟩ := exists_between (max_lt h3 h4)
      have s3 := (le_max_left _ _).trans_lt s1
      have s4 := (le_max_right _ _).trans_lt s1
      rw [lt_div_iff₀ hd] at s2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at s3
      exact ⟨s, s4, by linarith, by nlinarith, by nlinarith, Or.inl rfl⟩

/-- **Theorem 21 of the paper** -/
theorem Theorem21 : (net21 n hn).Exact (W21 (n 0) (n 1)) := by
  have N0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have N1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have pW : 0 < W21 (n 0) (n 1) := lt_max_of_lt_left (by nlinarith)
  refine exact_of _ pW (path_safe _ pW (fun v lo hi a hd hc => ?_)) (fun W hW hlt => ?_)
  · have hA : (n 1 : ℝ) * (n 0 + 2) ≤ W21 (n 0) (n 1) + 1 := by have := le_max_left ((n 1 : ℝ) * (n 0 + 2) - 1) (n 0 * (n 1 + 2) - 1); unfold W21; linarith
    have hQ : (n 0 : ℝ) * (n 1 + 2) ≤ W21 (n 0) (n 1) + 1 := by have := le_max_right ((n 1 : ℝ) * (n 0 + 2) - 1) (n 0 * (n 1 + 2) - 1); unfold W21; linarith
    generalize W21 (n 0) (n 1) = W at *
    have H : PTest 2 n ext21 W v lo hi a := ⟨hd, hc⟩
    have v0 : v 0 = 0 := by
      refine normalize n W (fun _ => True) 0 (fun v lo hi a H hv _ => ?_) (fun _ _ _ h => h) v lo hi a H trivial
      obtain ⟨w0, w1, c0, c1, s, he, hq⟩ := facts21 n W v lo hi a H
      have m1 := H.1.mem 1 (by norm_num)
      rw [hv] at w0 w1
      refine core21 (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) (v 1) (v 2) N0 N1 hA hQ w0 he w1 hq
        (Norm_of _ _ _ _ _ _ (v 0) _ hv (H.1.mem 0 (by norm_num)) (m1.1.trans m1.2) (by tauto) (by tauto) s ?_)
      obtain ⟨t, ht, h⟩ := H.mixed (by norm_num)
      refine ⟨t, ht, ?_⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simpa using h
    obtain ⟨w0, w1, c0, c1, s, he, hq⟩ := facts21 n W v lo hi a H
    have m1 := H.1.mem 1 (by norm_num)
    have nE : ∀ l h, ¬ Er l h (v 0) := fun l h h' => by rw [v0] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
    rw [v0] at w0 w1
    obtain ⟨⟨r1, r6⟩, ⟨r2, r3⟩, r4, r5⟩ := zero_two (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) (v 1) (v 2) N0 N1 (by nlinarith) (by nlinarith) (H.1.mem 0 (by norm_num)) (m1.1.trans m1.2)
      w0 w1 (by have := nE (lo 0) (hi 0); tauto) (by have := nE (lo 1) (hi 1); rcases c1 with h | h | h | h <;> tauto) he hq
    refine ⟨fun e => by fin_cases e <;> assumption, fun t ht => ?_⟩
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    exacts [⟨r2, r3⟩, ⟨r4, r5⟩]
  · refine unsafe_two n hn ext21 _ _ 0 1 (by decide) (by simp [ext21]) (fun e he => by simpa [ext21] using he) (by simp [ext21]) W hW 0 ?_
    by_cases h : W + 1 < n 1 * (n 0 + 2)
    · exact Or.inl h
    · right; push Not at h
      have h1 : W + 1 < n 0 * (n 1 + 2) := by
        rcases lt_max_iff.1 hlt with h' | h' <;> linarith
      have hd : 0 < W + 1 - n 0 := by nlinarith
      have h3 : (W + 1) / ((n 1 + 1) * n 0) - 1 < n 0 / (W + 1 - n 0) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity), div_add_one hd.ne', div_mul_eq_mul_div, lt_div_iff₀ hd]
        have := mul_lt_mul_of_pos_left h1 (by linarith : 0 < W + 1)
        nlinarith
      have h4 : 0 < (n 0 : ℝ) / (W + 1 - n 0) := div_pos (by linarith) hd
      obtain ⟨s, s1, s2⟩ := exists_between (max_lt h3 h4)
      have s3 := (le_max_left _ _).trans_lt s1
      have s4 := (le_max_right _ _).trans_lt s1
      rw [lt_div_iff₀ hd] at s2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at s3
      exact ⟨s, s4, by linarith, by nlinarith, by nlinarith, Or.inr (Or.inl ⟨rfl, 2, by simp [ext21], by decide, by decide⟩)⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem 24 of the paper** -/
theorem Theorem24 : (net24 n hn).Exact (W24 (n 0) (n 1)) := by
  have N0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have N1 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  have hC : 0 < 2 * (n 0 : ℝ) * (n 1 + 1) - 1 := by nlinarith
  have pW : 0 < W24 (n 0) (n 1) := lt_max_of_lt_left (by nlinarith)
  refine exact_of _ pW (path_safe _ pW (fun v lo hi a hd hc => ?_)) (fun W hW hlt => ?_)
  · have hA : (n 1 : ℝ) * (n 0 + 2) ≤ W24 (n 0) (n 1) + 1 := by have := le_max_left ((n 1 : ℝ) * (n 0 + 2) - 1) (root (n 0 * (n 1 + 2) - 2) (2 * n 0 * (n 1 + 1) - 1)); unfold W24; linarith
    have hQ := root_ge _ _ _ hC.le (le_max_right ((n 1 : ℝ) * (n 0 + 2) - 1) (root (n 0 * (n 1 + 2) - 2) (2 * n 0 * (n 1 + 1) - 1)))
    change 0 ≤ (W24 (n 0) (n 1)) ^ 2 - _ * (W24 (n 0) (n 1)) - _ at hQ
    generalize W24 (n 0) (n 1) = W at *
    have H : PTest 2 n ext24 W v lo hi a := ⟨hd, hc⟩
    -- the enzyme with the larger value is taken as 1
    have key : ∀ i j : Fin 2, i ≠ j → |v j| ≤ |v i| → v i = 0 := fun i j hij hv => by
      refine normalize n W (fun v => |v j| ≤ |v i|) i (fun v lo hi a H hv1 h1 => ?_) (fun v c _ h => by simp only [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)) v lo hi a H hv
      obtain ⟨w0, w1, c0, c1, s⟩ := facts24 n W v lo hi a H
      have m1 := H.1.mem 1 (by norm_num)
      have hy : -1 ≤ v j ∧ v j ≤ 1 := by rw [hv1, abs_one] at h1; exact abs_le.1 h1
      have mx : ∃ t < 2, (if t = 0 then lo 0 else lo 1) ≤ 0 ∧ 0 ≤ (if t = 0 then hi 0 else hi 1) := by
        obtain ⟨t, ht, h⟩ := H.mixed (by norm_num)
        refine ⟨t, ht, ?_⟩
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simpa using h
      have q0 : ∀ l h, Er l h (v j) → (h < 0 ∧ -h ≤ 1) ∨ (0 < l ∧ l ≤ -(v j)) := fun l h h' => by
        rcases h' with h' | h'; exacts [Or.inl ⟨h'.1, by linarith [h'.2.2, hy.2]⟩, Or.inr ⟨h'.1, h'.2.2⟩]
      have q1 : ∀ l h, Er l h (v j) → (h < 0 ∧ -h ≤ 1) ∨ (0 < l ∧ l ≤ 1) := fun l h h' => by
        rcases q0 l h h' with h' | h'; exacts [Or.inl h', Or.inr ⟨h'.1, by linarith [h'.2, hy.1]⟩]
      have ij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      refine core24 (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) (v j) N0 N1 hA (by nlinarith) hy
        (fun u w huw x y => ?_) (fun u w huw x y z => ?_) (s j)
        (Norm_of _ _ _ _ _ _ (v i) _ hv1 (H.1.mem 0 (by norm_num)) (m1.1.trans m1.2) ?_ ?_ (s i) mx)
      · rcases ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact w0 u w huw (by rw [hv1]; exact x) y
        · exact w0 u w huw y (by rw [hv1]; exact x)
      · rcases ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact w1 u w huw (by rw [hv1]; exact x) y z
        · exact w1 u w huw z y (by rw [hv1]; exact x)
      · have c0' : (lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ (Er (lo 0) (hi 0) (v i) ∨ Er (lo 0) (hi 0) (v j)) ∨ Sr (W + 1) (lo 1) (hi 1) (a 0) := by
          rcases ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [c0, by rwa [or_comm (a := Er (lo 0) (hi 0) (v 1))]]
        rcases c0' with h | (h | h) | h
        exacts [Or.inl h, Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr (q0 _ _ h))), Or.inr (Or.inr h)]
      · have c1' : (lo 1 ≤ 0 ∧ 0 ≤ hi 1) ∨ (Er (lo 1) (hi 1) (v i) ∨ Er (lo 1) (hi 1) (v j)) ∨ Er (lo 1) (hi 1) (a 0) := by
          rcases ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [c1, by rwa [or_comm (a := Er (lo 1) (hi 1) (v 1))]]
        rcases c1' with h | (h | h) | h
        exacts [Or.inl h, Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr (q1 _ _ h))), Or.inr (Or.inr h)]
    obtain ⟨v0, v1⟩ : v 0 = 0 ∧ v 1 = 0 := by
      rcases le_total |v 1| |v 0| with h | h
      · have h0 := key 0 1 (by decide) h; rw [h0, abs_zero] at h; exact ⟨h0, abs_nonpos_iff.1 h⟩
      · have h0 := key 1 0 (by decide) h; rw [h0, abs_zero] at h; exact ⟨abs_nonpos_iff.1 h, h0⟩
    obtain ⟨w0, w1, c0, c1, s⟩ := facts24 n W v lo hi a H
    have m0 := H.1.mem 0 (by norm_num)
    have m1 := H.1.mem 1 (by norm_num)
    have nE : ∀ l h, ¬ Er l h (0 : ℝ) := fun l h h' => by rcases h' with h' | h' <;> linarith [h'.2.1]
    have sr : ∀ l h : ℝ, l ≤ h → Sr (W + 1) l h 0 := fun l h hl => by
      unfold Sr; rcases le_total 0 h with h' | h'; exacts [Or.inr ⟨le_rfl, by linarith⟩, Or.inl ⟨le_rfl, by linarith⟩]
    rw [v0, v1] at w0 w1 c0 c1
    obtain ⟨-, ⟨r2, r3⟩, r4, r5⟩ := zero_two (n 0) (n 1) (W + 1) (lo 0) (hi 0) (a 0) (lo 1) (hi 1) 0 0 N0 N1 (by nlinarith) (by nlinarith) m0 (m1.1.trans m1.2)
      w0 w1 (by have := nE (lo 0) (hi 0); tauto) (by have := nE (lo 1) (hi 1); rcases c1 with h | h | h | h <;> tauto) (sr _ _ (m0.1.trans m0.2)) (sr _ _ (m1.1.trans m1.2))
    refine ⟨fun e => by fin_cases e <;> assumption, fun t ht => ?_⟩
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    exacts [⟨r2, r3⟩, ⟨r4, r5⟩]
  · by_cases h : W + 1 < n 1 * (n 0 + 2)
    · exact unsafe_two n hn ext24 _ _ 0 1 (by decide) (by simp [ext24]) (fun e he => by simpa [ext24] using he) (by simp [ext24]) W hW 1 (Or.inl h)
    · push Not at h
      have h1 : W < root (n 0 * (n 1 + 2) - 2) (2 * n 0 * (n 1 + 1) - 1) := by
        rcases lt_max_iff.1 hlt with h' | h'; exacts [by linarith, h']
      have h2 := root_lt _ _ _ hC hW h1
      have hd : 0 < W + 1 - n 0 := by nlinarith
      have hB : 0 < ((n 1 : ℝ) + 1) * n 0 + n 1 := by positivity
      have h3 : (W + 1 - (n 1 + 1) * n 0) / ((n 1 + 1) * n 0 + n 1) < n 0 / (W + 1 - n 0) := by
        rw [div_lt_div_iff₀ hB hd]; nlinarith
      have h4 : 0 < (n 0 : ℝ) / (W + 1 - n 0) := div_pos (by linarith) hd
      obtain ⟨s, s1, s2⟩ := exists_between (max_lt h3 h4)
      have s3 := (le_max_left _ _).trans_lt s1
      have s4 := (le_max_right _ _).trans_lt s1
      rw [lt_div_iff₀ hd] at s2
      rw [div_lt_iff₀ hB] at s3
      exact unsafe_two n hn ext24 _ _ 0 1 (by decide) (by simp [ext24]) (fun e he => by simpa [ext24] using he) (by simp [ext24]) W hW (-s)
        (Or.inr ⟨s, s4, by linarith, by nlinarith, by nlinarith, Or.inr (Or.inr ⟨rfl, by simp [ext24]⟩)⟩)
end
end EL.Gen
