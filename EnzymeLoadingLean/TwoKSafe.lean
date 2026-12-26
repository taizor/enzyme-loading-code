/-
  **Theorem 22, safe side: a kinase K on two tiers of a path.**

  1. *Tiers outside the span of K can be removed one by one* (`NT.drop_last`, `NT.drop_first`): a last tier leaves the test as it is, a first
     tier leaves its top form behind as the kinase of the next one.  Both need n ≤ ω = W + 1 only.
  2. *On the span* 0 .. L, with K = 1 on the tiers 0 and L: write |a_t| Q_t for the size of the top form, Q_t = ∏ (n_j + 1), j > t.  A step to the
     next tier changes the sign and keeps this number; a tier with both signs multiplies it by n/(n + 1) if the sign changes and by
     θ = ω n / ((ω - n)(n + 1)) if it does not.  All that is needed is that two such tiers never help: θ_i θ_j R ≤ ω for i ≠ j (`Dat`).
-/
import EnzymeLoadingLean.AllKSafe

set_option Elab.async false

namespace EL.Gen.TwoK
open Finset

/-! ### the test, with the enzymes of one tier removed -/

/-- the closed sets of laws; the shared kinase K acts on the tiers in S; Kz: K may be taken for granted -/
structure NC (T : ℕ) (ω : ℝ) (S : ℕ → Prop) (Kz : Prop) (k : ℝ) (lo hi a : ℕ → ℝ) (cK : Prop) (cT : ℕ → Prop) : Prop where
  kz : Kz → cK
  m : ∀ t < T, lo t ≤ 0 → 0 ≤ hi t → cT t
  eK : ∀ t < T, S t → cK → Er (lo t) (hi t) k → cT t
  sK : ∀ t < T, S t → cT t → Sr ω (lo t) (hi t) k → cK
  eU : ∀ t, t + 1 < T → cT t → Er (lo (t + 1)) (hi (t + 1)) (a t) → cT (t + 1)
  sU : ∀ t, t + 1 < T → cT (t + 1) → Sr ω (lo (t + 1)) (hi (t + 1)) (a t) → cT t

/-- the numbers of the test: k is the value of K, y the one of the other kinase of tier 0, e t the one of the phosphatase of tier t -/
structure NT (T : ℕ) (n : ℕ → ℝ) (ω : ℝ) (S : ℕ → Prop) (Kz : Prop) (k y : ℝ) (e lo hi a : ℕ → ℝ) : Prop where
  mem : ∀ t < T, lo t ≤ a t ∧ a t ≤ hi t
  w0 : ∀ u w : ℝ, u < w → (u ≤ y ∧ y ≤ w) → (u ≤ e 0 ∧ e 0 ≤ w) → (S 0 → u ≤ k ∧ k ≤ w) → hi 0 - lo 0 < n 0 * (w - u)
  w : ∀ t, t + 1 < T → ∀ u w : ℝ, u < w → (u ≤ a t ∧ a t ≤ w) → (u ≤ e (t + 1) ∧ e (t + 1) ≤ w) → (S (t + 1) → u ≤ k ∧ k ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)
  he : ∀ t < T, Sr ω (lo t) (hi t) (e t)
  hy : Sr ω (lo 0) (hi 0) y
  cl : ∀ cK cT, NC T ω S Kz k lo hi a cK cT → cK ∧ ∀ t < T, cT t

/-- a tier with both signs that explains all its enzymes is 0 -/
theorem own_zero (N ω l h y e : ℝ) (hN : 1 ≤ N) (hω : N ≤ ω) (hl : l ≤ 0) (hh : 0 ≤ h) (hy : Sr ω l h y) (he : Sr ω l h e)
    (w : ∀ u w : ℝ, u < w → (u ≤ y ∧ y ≤ w) → (u ≤ e ∧ e ≤ w) → (u ≤ 0 ∧ 0 ≤ w) → h - l < N * (w - u)) : l = 0 ∧ h = 0 ∧ y = 0 ∧ e = 0 := by
  have ω0 : 0 < ω := by linarith
  have mem : ∀ x, Sr ω l h x → -h / ω ≤ x ∧ x ≤ -l / ω := fun x hx => by
    rw [div_le_iff₀ ω0, le_div_iff₀ ω0]
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · have := mul_nonneg ω0.le a; constructor <;> linarith
    · have := mul_nonneg ω0.le (neg_nonneg.2 a); constructor <;> linarith
  have hd : h - l ≤ 0 := by
    by_contra hc; push Not at hc
    have h1 := w (-h / ω) (-l / ω) (by rw [div_lt_div_iff_of_pos_right ω0]; linarith) (mem y hy) (mem e he)
      ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) ω0.le, div_nonneg (by linarith) ω0.le⟩
    have h2 : N * (-l / ω - -h / ω) ≤ ω * (-l / ω - -h / ω) := mul_le_mul_of_nonneg_right hω (by rw [← sub_div]; exact div_nonneg (by linarith) ω0.le)
    rw [← sub_div, mul_div_cancel₀ _ ω0.ne'] at h2; rw [← sub_div] at h1; linarith
  obtain rfl : l = 0 := by linarith
  obtain rfl : h = 0 := by linarith
  have z : ∀ x, Sr ω 0 0 x → x = 0 := fun x hx => by have := mem x hx; simp at this; linarith
  exact ⟨rfl, rfl, z y hy, z e he⟩

theorem Sr_zero {ω l h : ℝ} (hlh : l ≤ h) : Sr ω l h 0 := by
  rcases le_total l 0 with hl | hl
  · exact Or.inl ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨le_rfl, by linarith⟩
theorem not_Er_zero {l h : ℝ} : ¬ Er l h 0 := by rintro (h | h) <;> linarith [h.2.1]

section
variable {T : ℕ} {n : ℕ → ℝ} {ω : ℝ} {S : ℕ → Prop} {Kz : Prop} {k y : ℝ} {e lo hi a : ℕ → ℝ}

/-- **the last tier can be removed** (if K does not act on it or is 0) -/
theorem NT.drop_last (H : NT (T + 2) n ω S Kz k y e lo hi a) (hN : 1 ≤ n (T + 1)) (hω : n (T + 1) ≤ ω) (hS : S (T + 1) → Kz ∧ k = 0) : NT (T + 1) n ω S Kz k y e lo hi a := by
  refine ⟨fun t ht => H.mem t (by omega), H.w0, fun t ht => H.w t (by omega), fun t ht => H.he t (by omega), H.hy, fun cK cT C => ?_⟩
  have key : lo (T + 1) ≤ 0 → 0 ≤ hi (T + 1) → Sr ω (lo (T + 1)) (hi (T + 1)) (a T) → a T = 0 := fun h1 h2 h3 =>
    (own_zero _ ω _ _ _ _ hN hω h1 h2 h3 (H.he (T + 1) (by omega)) (fun u w huw a1 a2 a3 => H.w T (by omega) u w huw a1 a2 (fun hs => by rw [(hS hs).2]; exact a3))).2.2.1
  have r := H.cl cK (fun t => (t ≤ T ∧ cT t) ∨ (t = T + 1 ∧ (cT T ∨ (lo t ≤ 0 ∧ 0 ≤ hi t)))) ⟨C.kz, fun t ht h1 h2 => ?_, fun t ht hs hK h => ?_, fun t ht hs hT h => ?_, fun t ht hT h => ?_, fun t ht hT h => ?_⟩
  · refine ⟨r.1, fun t ht => ?_⟩
    rcases r.2 t (by omega) with h | h
    · exact h.2
    · omega
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact Or.inl ⟨by omega, C.m t (by omega) h1 h2⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨h1, h2⟩⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact Or.inl ⟨by omega, C.eK t (by omega) hs hK h⟩
    · rw [(hS hs).2] at h; exact absurd h not_Er_zero
  · rcases hT with ⟨h', hT⟩ | ⟨rfl, _⟩
    · exact C.sK t (by omega) hs hT h
    · exact C.kz (hS hs).1
  · rcases hT with ⟨h', hT⟩ | ⟨rfl, _⟩
    · rcases Nat.lt_or_eq_of_le h' with h'' | rfl
      · exact Or.inl ⟨by omega, C.eU t (by omega) hT h⟩
      · exact Or.inr ⟨rfl, Or.inl hT⟩
    · omega
  · rcases hT with ⟨h', hT⟩ | ⟨h', hT⟩
    · exact Or.inl ⟨by omega, C.sU t (by omega) hT h⟩
    · obtain rfl : t = T := by omega
      rcases hT with hT | ⟨h1, h2⟩
      · exact Or.inl ⟨le_rfl, hT⟩
      · have m := H.mem t (by omega); rw [key h1 h2 h] at m
        exact Or.inl ⟨le_rfl, C.m t (by omega) m.1 m.2⟩

/-- **the first tier can be removed** (if K does not act on it); its top form becomes the kinase of the next tier -/
theorem NT.drop_first (H : NT (T + 2) n ω S Kz k y e lo hi a) (hN : 1 ≤ n 0) (hω : n 0 ≤ ω) (hS : ¬ S 0) :
    NT (T + 1) (fun t => n (t + 1)) ω (fun t => S (t + 1)) Kz k (a 0) (fun t => e (t + 1)) (fun t => lo (t + 1)) (fun t => hi (t + 1)) (fun t => a (t + 1)) := by
  have key : lo 0 ≤ 0 → 0 ≤ hi 0 → a 0 = 0 := fun h1 h2 => by
    have h := own_zero _ ω _ _ _ _ hN hω h1 h2 H.hy (H.he 0 (by omega)) (fun u w huw a1 a2 _ => H.w0 u w huw a1 a2 (fun hs => absurd hs hS))
    have m := H.mem 0 (by omega); rw [h.1, h.2.1] at m; exact le_antisymm m.2 m.1
  have s1 : Sr ω (lo 1) (hi 1) 0 := Sr_zero (by have := H.mem 1 (by omega); linarith)
  refine ⟨fun t ht => H.mem (t + 1) (by omega), H.w 0 (by omega), fun t ht => H.w (t + 1) (by omega), fun t ht => H.he (t + 1) (by omega), ?_, fun cK cT C => ?_⟩
  · refine (H.cl True (fun t => t = 0 → Sr ω (lo 1) (hi 1) (a 0)) ⟨fun _ => trivial, fun t ht h1 h2 h => ?_, fun t ht hs _ _ h => ?_, fun _ _ _ _ _ => trivial, fun t ht _ _ h => by omega, fun t ht _ h h' => ?_⟩).2 0 (by omega) rfl
    · subst h; rw [key h1 h2]; exact s1
    · subst h; exact absurd hs hS
    · subst h'; exact h
  · have r := H.cl cK (fun t => (t = 0 ∧ ((lo 0 ≤ 0 ∧ 0 ≤ hi 0) ∨ cT 0)) ∨ (∃ s, t = s + 1 ∧ cT s)) ⟨C.kz, fun t ht h1 h2 => ?_, fun t ht hs hK h => ?_, fun t ht hs hT h => ?_, fun t ht hT h => ?_, fun t ht hT h => ?_⟩
    · refine ⟨r.1, fun t ht => ?_⟩
      rcases r.2 (t + 1) (by omega) with h | ⟨s, h, h'⟩
      · omega
      · obtain rfl : t = s := by omega
        exact h'
    · rcases t with _ | s
      · exact Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨s, rfl, C.m s (by omega) h1 h2⟩
    · rcases t with _ | s
      · exact absurd hs hS
      · exact Or.inr ⟨s, rfl, C.eK s (by omega) hs hK h⟩
    · rcases hT with ⟨rfl, _⟩ | ⟨s, rfl, hT⟩
      · exact absurd hs hS
      · exact C.sK s (by omega) hs hT h
    · rcases hT with ⟨rfl, hT | hT⟩ | ⟨s, rfl, hT⟩
      · rw [key hT.1 hT.2] at h; exact absurd h not_Er_zero
      · exact Or.inr ⟨0, rfl, hT⟩
      · exact Or.inr ⟨s + 1, rfl, C.eU s (by omega) hT h⟩
    · rcases hT with ⟨h', _⟩ | ⟨s, h', hT⟩
      · omega
      · obtain rfl : t = s := by omega
        rcases t with _ | s
        · exact Or.inl ⟨rfl, Or.inr hT⟩
        · exact Or.inr ⟨s, rfl, C.sU s (by omega) hT h⟩

/-- **K = 0: everything is 0**, by removing the tiers -/
theorem NT.zero (hn : ∀ t, 1 ≤ n t) (T : ℕ) (hω : ∀ t < T + 1, n t ≤ ω) (hK : Kz) (hk : k = 0) (H : NT (T + 1) n ω S Kz k y e lo hi a) :
    y = 0 ∧ ∀ t < T + 1, lo t = 0 ∧ hi t = 0 ∧ e t = 0 := by
  subst hk
  induction T with
  | zero =>
    have c := (H.cl True (fun t => lo t ≤ 0 ∧ 0 ≤ hi t) ⟨fun _ => trivial, fun t _ h1 h2 => ⟨h1, h2⟩, fun t _ _ _ h => absurd h not_Er_zero, fun _ _ _ _ _ => trivial, fun t ht => by omega, fun t ht => by omega⟩).2 0 one_pos
    have h := own_zero _ ω _ _ _ _ (hn 0) (hω 0 one_pos) c.1 c.2 H.hy (H.he 0 one_pos) (fun u w huw a1 a2 a3 => H.w0 u w huw a1 a2 (fun _ => a3))
    refine ⟨h.2.2.1, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | succ T ih =>
    obtain ⟨h1, h2⟩ := ih (fun t ht => hω t (by omega)) (H.drop_last (hn _) (hω _ (by omega)) (fun _ => ⟨hK, rfl⟩))
    have aT : a T = 0 := by have m := H.mem T (by omega); obtain ⟨p, q, _⟩ := h2 T (by omega); rw [p, q] at m; exact le_antisymm m.2 m.1
    have c := (H.cl True (fun t => t = T + 1 → lo t ≤ 0 ∧ 0 ≤ hi t) ⟨fun _ => trivial, fun t _ h1 h2 _ => ⟨h1, h2⟩, fun t _ _ _ h => absurd h not_Er_zero, fun _ _ _ _ _ => trivial, fun t ht _ h h' => by
      obtain rfl : t = T := by omega
      rw [aT] at h; exact absurd h not_Er_zero, fun t ht _ _ h => by omega⟩).2 (T + 1) (by omega) rfl
    have h := own_zero _ ω _ _ _ _ (hn _) (hω _ (by omega)) c.1 c.2 (Sr_zero (by linarith [c.1, c.2])) (H.he _ (by omega)) (fun u w huw a1 a2 a3 => H.w T (by omega) u w huw (by rw [aT]; exact a1) a2 (fun _ => a3))
    refine ⟨h1, fun t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h' | rfl
    · exact h2 t h'
    · exact ⟨h.1, h.2.1, h.2.2.2⟩
end

/-! ### the span -/

/-- a tier t < L without K, after a form a < X -/
theorem mid (N ω a l h e X : ℝ) (hN : 1 ≤ N) (hω : N + 1 ≤ ω) (h0 : 0 ≤ a) (hX : a < X) (he : Sr ω l h e)
    (w : ∀ u w : ℝ, u < w → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) :
    (l ≤ 0 → 0 ≤ h → -l < N * X ∧ (ω - N) * h < ω * (N * X)) ∧ (Er l h a → -l < (N + 1) * X) := by
  have X0 : 0 < X := by linarith
  have hNa : N * a < N * X := mul_lt_mul_of_pos_left hX (by linarith)
  have above : X < e → -h ≤ a → False := fun g g' => by
    have b1 : l ≤ -(ω * e) := by rcases he with h' | h'; exacts [h'.2, by linarith [h'.1]]
    have := w 0 e (by linarith) ⟨h0, by linarith⟩ ⟨by linarith, le_rfl⟩
    have : (N + 1) * e ≤ ω * e := mul_le_mul_of_nonneg_right hω (by linarith)
    linarith
  constructor
  · intro hl hh
    rcases lt_or_ge X e with g | g
    · exact (above g (by linarith)).elim
    · rcases le_or_gt 0 e with g' | g'
      · have := w 0 X X0 ⟨h0, hX.le⟩ ⟨g', g⟩
        refine ⟨by linarith, ?_⟩
        have h4 : (ω - N) * h ≤ ω * h := mul_le_mul_of_nonneg_right (by linarith) hh
        have h5 : ω * h < ω * (N * X) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        linarith
      · have b1 : -(ω * e) ≤ h := by rcases he with h' | h'; exacts [by linarith [h'.1], h'.2]
        have b2 := w e X (by linarith) ⟨by linarith, hX.le⟩ ⟨le_rfl, g⟩
        have b3 : N * -e ≤ ω * -e := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        refine ⟨by linarith, ?_⟩
        have h4 : ω * h < ω * (N * (X - e)) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have h5 : N * -(ω * e) ≤ N * h := mul_le_mul_of_nonneg_left b1 (by linarith)
        linarith
  · rintro (⟨h1, _, h3⟩ | h1)
    · rcases lt_or_ge X e with g | g
      · exact (above g h3).elim
      · have e0 : 0 ≤ e := by
          rcases he with h' | h'; exacts [h'.1, by
            have := mul_nonneg (by linarith : 0 ≤ ω) (neg_nonneg.2 h'.1); linarith [h'.2]]
        have := w 0 X X0 ⟨h0, hX.le⟩ ⟨e0, g⟩; linarith
    · linarith [h1.2.1]

/-- the sign that ends, by alternation, at the negative sign on tier L -/
def sg (L t : ℕ) : ℝ := if (L - t) % 2 = 1 then 1 else -1

/-- the same for both signs: s a < X on one side, -s a < Y on the other -/
theorem mid' (N ω a l h a' e X Y s : ℝ) (hs : s = 1 ∨ s = -1) (hN : 1 ≤ N) (hω : N + 1 ≤ ω) (m : l ≤ a' ∧ a' ≤ h) (hX : s * a < X) (hY : -s * a < Y) (X0 : 0 < X) (Y0 : 0 < Y) (he : Sr ω l h e)
    (w : ∀ u w : ℝ, u < w → (u ≤ a ∧ a ≤ w) → (u ≤ e ∧ e ≤ w) → h - l < N * (w - u)) :
    (l ≤ 0 → 0 ≤ h → (-s * a' < N * X ∨ (ω - N) * (-s * a') < ω * (N * Y)) ∧ (s * a' < N * Y ∨ (ω - N) * (s * a') < ω * (N * X))) ∧
    (Er l h a → -s * a' < (N + 1) * X ∧ s * a' < (N + 1) * Y) := by
  have hd : 0 ≤ ω - N := by linarith
  -- the statement for both signs of a
  have P : ∀ Z, 0 ≤ a → a < Z → (l ≤ 0 → 0 ≤ h → -a' < N * Z ∧ (ω - N) * a' < ω * (N * Z)) ∧ (Er l h a → -a' < (N + 1) * Z ∧ a' < 0) := fun Z h0 hZ => by
    have r := mid N ω a l h e Z hN hω h0 hZ he w
    exact ⟨fun h1 h2 => ⟨by linarith [(r.1 h1 h2).1], (mul_le_mul_of_nonneg_left m.2 hd).trans_lt (r.1 h1 h2).2⟩, fun h => ⟨by linarith [r.2 h], by rcases h with h | h <;> linarith [h.1, h.2.1]⟩⟩
  have M : ∀ Z, a ≤ 0 → -a < Z → (l ≤ 0 → 0 ≤ h → a' < N * Z ∧ (ω - N) * -a' < ω * (N * Z)) ∧ (Er l h a → a' < (N + 1) * Z ∧ 0 < a') := fun Z h0 hZ => by
    have r := mid N ω (-a) (-h) (-l) (-e) Z hN hω (by linarith) hZ (Sr_neg he) (fun u w' huw h1 h2 => by
      have := w (-w') (-u) (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩; linarith)
    refine ⟨fun h1 h2 => ⟨by linarith [(r.1 (by linarith) (by linarith)).1], (mul_le_mul_of_nonneg_left (by linarith [m.1] : -a' ≤ -l) hd).trans_lt (r.1 (by linarith) (by linarith)).2⟩, fun h => ?_⟩
    rcases h with h | h
    · linarith [h.2.1]
    · exact ⟨by linarith [r.2 (Or.inl ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩)], by linarith [h.1]⟩
  have pX : 0 < (N + 1) * X := by positivity
  have pY : 0 < (N + 1) * Y := by positivity
  rcases hs with rfl | rfl <;> rcases le_total 0 a with h0 | h0
  · have r := P X h0 (by linarith)
    exact ⟨fun h1 h2 => ⟨Or.inl (by linarith [(r.1 h1 h2).1]), Or.inr (by linarith [(r.1 h1 h2).2])⟩, fun h => ⟨by linarith [(r.2 h).1], by linarith [(r.2 h).2]⟩⟩
  · have r := M Y h0 (by linarith)
    exact ⟨fun h1 h2 => ⟨Or.inr (by linarith [(r.1 h1 h2).2]), Or.inl (by linarith [(r.1 h1 h2).1])⟩, fun h => ⟨by linarith [(r.2 h).2], by linarith [(r.2 h).1]⟩⟩
  · have r := P Y h0 (by linarith)
    exact ⟨fun h1 h2 => ⟨Or.inr (by linarith [(r.1 h1 h2).2]), Or.inl (by linarith [(r.1 h1 h2).1])⟩, fun h => ⟨by linarith [(r.2 h).2], by linarith [(r.2 h).1]⟩⟩
  · have r := M X h0 (by linarith)
    exact ⟨fun h1 h2 => ⟨Or.inl (by linarith [(r.1 h1 h2).1]), Or.inr (by linarith [(r.1 h1 h2).2])⟩, fun h => ⟨by linarith [(r.2 h).1], by linarith [(r.2 h).2]⟩⟩

/-- explained from a tier with both signs by the rule (E) along the path only -/
def Fwd (lo hi a : ℕ → ℝ) : ℕ → Prop
  | 0 => lo 0 ≤ 0 ∧ 0 ≤ hi 0
  | t + 1 => (lo (t + 1) ≤ 0 ∧ 0 ≤ hi (t + 1)) ∨ (Er (lo (t + 1)) (hi (t + 1)) (a t) ∧ Fwd lo hi a t)

/-- the numbers of the span: R bounds the right sign, G the wrong one before a tier with both signs (G counts if g holds) -/
structure Dat (n : ℕ → ℝ) (L : ℕ) (ω : ℝ) (Q θ : ℕ → ℝ) (R G : ℝ) (g : Prop) : Prop where
  QL : Q L = 1
  Qs : ∀ t < L, Q t = (n (t + 1) + 1) * Q (t + 1)
  th : ∀ i ≤ L, (ω - n i) * (θ i * (n i + 1)) = ω * n i
  hω : ∀ i ≤ L, 2 * n i + 1 ≤ ω
  Rω : ω ≤ R
  G0 : g → 0 < G
  R1 : ∀ i ≤ L, n i * R ≤ ω * (n i + 1)
  t2 : ∀ i j, i < j → j ≤ L → θ j * (θ i * R) ≤ ω
  tG : g → ∀ j ≤ L, θ j * G ≤ ω
  Q1 : ∀ t < L, Q t ≤ ω ∧ ((g ∧ Q t < G) ∨ Q t < θ t * R)
  -- tier 0
  odd : L % 2 = 1 → g ∧ (n 0 + 1) * Q 0 ≤ G
  even : L % 2 = 0 → (n 0 + 1) * Q 0 ≤ R ∧ n 0 * Q 0 ≤ ω

section
variable {n : ℕ → ℝ} {L : ℕ} {ω : ℝ} {S : ℕ → Prop} {y : ℝ} {e lo hi a : ℕ → ℝ}

theorem NT.small (H : NT (L + 1) n ω S False 1 y e lo hi a) (hS : ∀ t, S t ↔ t = 0 ∨ t = L) (hL : 1 ≤ L) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t ≤ L, 2 * n t + 1 ≤ ω)
    (cl : ∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (S t ∧ hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t))) (k : ℕ) :
    ∀ t, t + k + 1 = L → Sr ω (lo (t + 1)) (hi (t + 1)) (a t) → -1 < a t ∧ a t < 1 := by
  induction k with
  | zero =>
    intro t ht h
    refine AllK.small_e (n (t + 1)) ω (a t) _ _ _ _ (hn _) (hω _ (by omega)) (H.mem (t + 1) (by omega)) h (H.he _ (by omega)) ?_ (fun u w huw h1 h2 h3 => H.w t (by omega) u w huw h2 h3 (fun _ => h1))
    rcases cl (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h.2)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · omega
  | succ k ih =>
    intro t ht h
    have m := H.mem (t + 1) (by omega)
    refine AllK.small_e (n (t + 1)) ω (a t) _ _ _ _ (hn _) (hω _ (by omega)) m h (H.he _ (by omega)) ?_ (fun u w huw h1 h2 h3 => H.w t (by omega) u w huw h2 h3 (fun _ => h1))
    rcases cl (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h.2)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · have h' := ih (t + 1) (by omega) h
      rcases lt_or_ge (hi (t + 1)) 0 with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
      · rcases le_or_gt (lo (t + 1)) 0 with h2 | h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h'.2⟩))

theorem sg_cases (L t : ℕ) : sg L t = 1 ∨ sg L t = -1 := by unfold sg; split_ifs <;> simp
theorem sg_succ (t : ℕ) (ht : t < L) : sg L (t + 1) = -sg L t := by
  unfold sg; rcases Nat.mod_two_eq_zero_or_one (L - t) with h | h
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

set_option maxHeartbeats 1000000 in
/-- **the safe side of Theorem 22 on the span** -/
theorem core (H : NT (L + 1) n ω S False 1 y e lo hi a) (hS : ∀ t, S t ↔ t = 0 ∨ t = L) (hL : 1 ≤ L) (hn : ∀ u, 1 ≤ n u) {Q θ : ℕ → ℝ} {R G : ℝ} {g : Prop} (D : Dat n L ω Q θ R G g) : False := by
  have hω := D.hω
  have ω0 : 0 < ω := by linarith [hω 0 (Nat.zero_le _), hn 0]
  have R0 : 0 < R := by linarith [D.Rω]
  -- the classes of the tiers
  have cl := (H.cl True (fun t => (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (S t ∧ hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t)))
    ⟨fun _ => trivial, fun t _ h1 h2 => Or.inl ⟨h1, h2⟩, fun t _ hs _ h => Or.inr (Or.inl ⟨hs, by rcases h with h | h; exacts [⟨h.1, h.2.2⟩, by linarith [h.2.1]]⟩), fun _ _ _ _ _ => trivial,
     fun t _ _ h => Or.inr (Or.inr (Or.inl ⟨t, rfl, h⟩)), fun t ht _ h => Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))⟩).2
  replace cl : ∀ t ≤ L, _ := fun t ht => cl t (Nat.lt_succ_of_le ht)
  have sm := H.small hS hL hn hω cl
  -- how K is explained
  have hK : lo 0 ≤ -ω ∨ (lo L ≤ -ω ∧ Fwd lo hi a L) := by
    have s1 : ∀ t, Sr ω (lo t) (hi t) 1 → lo t ≤ -ω := fun t h => by rcases h with h | h; exacts [by linarith [h.2], by linarith [h.1]]
    refine (H.cl _ (fun t => (lo 0 ≤ -ω ∨ (lo L ≤ -ω ∧ Fwd lo hi a L)) ∨ ∃ j, t ≤ j ∧ j ≤ L ∧ Fwd lo hi a j) ⟨False.elim, fun t ht h1 h2 => Or.inr ⟨t, le_rfl, by omega, ?_⟩, fun t _ _ h _ => Or.inl h, fun t ht hs hT h => ?_, fun t ht hT h => ?_, fun t ht hT h => ?_⟩).1
    · cases t with
      | zero => exact ⟨h1, h2⟩
      | succ t => exact Or.inl ⟨h1, h2⟩
    · rcases hT with hT | ⟨j, h1, h2, h3⟩
      · exact hT
      · rcases (hS t).1 hs with rfl | rfl
        · exact Or.inl (s1 _ h)
        · obtain rfl : t = j := by omega
          exact Or.inr ⟨s1 _ h, h3⟩
    · rcases hT with hT | ⟨j, h1, h2, h3⟩
      · exact Or.inl hT
      · rcases Nat.lt_or_eq_of_le h1 with h' | rfl
        · exact Or.inr ⟨j, h', h2, h3⟩
        · exact Or.inr ⟨t + 1, le_rfl, by omega, Or.inr ⟨h, h3⟩⟩
    · rcases hT with hT | ⟨j, h1, h2, h3⟩
      exacts [Or.inl hT, Or.inr ⟨j, by omega, h2, h3⟩]
  -- tier 0
  have hω0 := hω 0 (Nat.zero_le _)
  have m0 := H.mem 0 (by omega)
  have S0 : S 0 := (hS 0).2 (Or.inl rfl)
  have t0 : (lo 0 ≤ 0 → 0 ≤ hi 0 → -lo 0 < n 0 ∧ (ω - n 0) * hi 0 < ω * n 0) ∧ (hi 0 < 0 → -hi 0 ≤ 1 → -lo 0 < 1 + n 0) := by
    have own : ∀ x, Sr ω (lo 0) (hi 0) x → -hi 0 ≤ ω * x ∧ ω * x ≤ -lo 0 ∨ (hi 0 < 0 ∧ 0 ≤ x ∧ ω * x ≤ -lo 0) ∨ 0 < lo 0 := fun x hx => by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_or_ge (hi 0) 0 with h | h
        · exact Or.inr (Or.inl ⟨h, h1, by linarith⟩)
        · exact Or.inl ⟨by have := mul_nonneg ω0.le h1; linarith, by linarith⟩
      · rcases lt_or_ge 0 (lo 0) with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨by linarith, by have := mul_nonneg ω0.le (neg_nonneg.2 h1); linarith⟩
    constructor
    · intro h1 h2
      have hu : ∀ x, Sr ω (lo 0) (hi 0) x → -hi 0 / ω ≤ x ∧ x ≤ -lo 0 / ω := fun x hx => by
        rw [div_le_iff₀ ω0, le_div_iff₀ ω0]
        rcases own x hx with h | h | h
        exacts [⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1], by linarith]
      have u0 : -hi 0 / ω ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ω0.le
      have e1 : ω * (-hi 0 / ω) = -hi 0 := mul_div_cancel₀ _ ω0.ne'
      have e2 : ω * (-lo 0 / ω) = -lo 0 := mul_div_cancel₀ _ ω0.ne'
      rcases le_total (-lo 0 / ω) 1 with h | h
      · have := H.w0 (-hi 0 / ω) 1 (by linarith) ⟨(hu y H.hy).1, (hu y H.hy).2.trans h⟩ ⟨(hu _ (H.he 0 (by omega))).1, (hu _ (H.he 0 (by omega))).2.trans h⟩ (fun _ => ⟨by linarith, le_rfl⟩)
        generalize -hi 0 / ω = u at *
        have k := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ω - n 0) u0
        have k2 : ω * (hi 0 - lo 0) < ω * (n 0 * (1 - u)) := mul_lt_mul_of_pos_left this ω0
        have k3 : 0 ≤ ω * -lo 0 := mul_nonneg ω0.le (by linarith)
        have k4 : ω * (n 0 * (1 - u)) = ω * n 0 + n 0 * hi 0 := by linear_combination (-n 0) * e1
        exact ⟨by linarith, by linarith⟩
      · exfalso
        have := H.w0 (-hi 0 / ω) (-lo 0 / ω) (by linarith) (hu y H.hy) (hu _ (H.he 0 (by omega))) (fun _ => ⟨by linarith, h⟩)
        have k := mul_le_mul_of_nonneg_right (by linarith : n 0 ≤ ω) (by linarith : 0 ≤ -lo 0 / ω - -hi 0 / ω)
        linarith
    · intro h1 h2
      have hu : ∀ x, Sr ω (lo 0) (hi 0) x → 0 ≤ x ∧ x ≤ -lo 0 / ω := fun x hx => by
        rw [le_div_iff₀ ω0]
        rcases own x hx with h | h | h
        exacts [⟨by by_contra hc; push Not at hc; have := mul_neg_of_pos_of_neg ω0 hc; linarith [h.1], by linarith [h.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩, by linarith [m0.1, m0.2]]
      have e2 : ω * (-lo 0 / ω) = -lo 0 := mul_div_cancel₀ _ ω0.ne'
      rcases le_total (-lo 0 / ω) 1 with h | h
      · have := H.w0 0 1 one_pos ⟨(hu y H.hy).1, (hu y H.hy).2.trans h⟩ ⟨(hu _ (H.he 0 (by omega))).1, (hu _ (H.he 0 (by omega))).2.trans h⟩ (fun _ => ⟨zero_le_one, le_rfl⟩)
        linarith
      · exfalso
        have := H.w0 0 (-lo 0 / ω) (by linarith) (hu y H.hy) (hu _ (H.he 0 (by omega))) (fun _ => ⟨zero_le_one, h⟩)
        generalize -lo 0 / ω = u at *
        have k := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ω - n 0)
        linarith [hn 0]
  have Qp : ∀ k t, t + k = L → 1 ≤ Q t := by
    intro k
    induction k with
    | zero => intro t h; obtain rfl : t = L := by omega
              rw [D.QL]
    | succ k ih => intro t h; rw [D.Qs t (by omega)]; have := ih (t + 1) (by omega); nlinarith [hn (t + 1)]
  have Q1 : ∀ t ≤ L, 1 ≤ Q t := fun t ht => Qp (L - t) t (by omega)
  have θ0 : ∀ i ≤ L, 0 < θ i := fun i hi => by
    have h1 := D.th i hi; have h2 := hω i hi; have h3 := hn i
    by_contra hc; push Not at hc
    have : (ω - n i) * (θ i * (n i + 1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonpos_of_nonneg hc (by linarith))
    have : 0 < ω * n i := by positivity
    linarith
  -- a bound with the factor ω/(ω - n), in terms of θ
  have hκ : ∀ i ≤ L, ∀ x Z : ℝ, (ω - n i) * x < ω * (n i * Z) → x < θ i * ((n i + 1) * Z) := fun i hi x Z h => by
    have h2 := hω i hi; have h3 := hn i
    refine lt_of_mul_lt_mul_left (?_ : (ω - n i) * x < (ω - n i) * (θ i * ((n i + 1) * Z))) (by linarith)
    calc _ < _ := h
      _ = _ := by linear_combination (-Z) * D.th i hi
  -- the invariant
  let Wr : ℕ → ℝ → Prop := fun t W => (g ∧ W = G) ∨ ∃ i ≤ t, W = θ i * R
  have Wp : ∀ t ≤ L, ∀ W, Wr t W → 0 < W := fun t ht W h => by
    rcases h with ⟨h, rfl⟩ | ⟨i, hi, rfl⟩; exacts [D.G0 h, mul_pos (θ0 i (by omega)) R0]
  have Wθ : ∀ t j, t < j → j ≤ L → ∀ W, Wr t W → θ j * W ≤ ω := fun t j h1 h2 W h => by
    rcases h with ⟨h, rfl⟩ | ⟨i, hi, rfl⟩; exacts [D.tG h j h2, D.t2 i j (by omega) h2]
  have inv : ∀ t < L, sg L t * a t * Q t < R ∧ (∃ W, Wr t W ∧ -sg L t * a t * Q t < W) ∧ (Fwd lo hi a t → sg L t * a t * Q t < ω) := by
    intro t
    induction t with
    | zero =>
      intro _
      have q1 := Q1 0 (Nat.zero_le _); have n0 := hn 0
      obtain ⟨q2, q3⟩ := D.Q1 0 hL
      have mul : ∀ x z, x < z → x * Q 0 < z * Q 0 := fun x z h => mul_lt_mul_of_pos_right h (by linarith)
      -- the possible cases
      have cs : (lo 0 ≤ 0 ∧ 0 ≤ hi 0 ∧ -a 0 < n 0 ∧ a 0 < θ 0 * (n 0 + 1)) ∨ (¬ Fwd lo hi a 0 ∧ -a 0 < 1 + n 0 ∧ a 0 < 1) := by
        by_cases hm : lo 0 ≤ 0 ∧ 0 ≤ hi 0
        · obtain ⟨r1, r2⟩ := t0.1 hm.1 hm.2
          have := hκ 0 (Nat.zero_le _) (hi 0) 1 (by linarith)
          exact Or.inl ⟨hm.1, hm.2, by linarith, by linarith⟩
        · refine Or.inr ⟨hm, ?_⟩
          rcases cl 0 (Nat.zero_le _) with h | h | ⟨u, hu, _⟩ | ⟨_, h⟩
          · exact absurd h hm
          · exact ⟨by linarith [t0.2 h.2.1 h.2.2], by linarith [h.2.1]⟩
          · omega
          · have := sm (L - 1) 0 (by omega) h; exact ⟨by linarith [this.1], this.2⟩
      have θq : θ 0 * (n 0 + 1) * Q 0 = θ 0 * ((n 0 + 1) * Q 0) := by ring
      rcases Nat.mod_two_eq_zero_or_one L with p | p
      · obtain ⟨d1, d2⟩ := D.even p
        have e : sg L 0 = -1 := by unfold sg; rw [ite_eq_right (by omega)]
        rw [e]
        have d3 : θ 0 * ((n 0 + 1) * Q 0) ≤ θ 0 * R := mul_le_mul_of_nonneg_left d1 (θ0 0 (Nat.zero_le _)).le
        rcases cs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ <;> have h3 := mul _ _ h3 <;> have h4 := mul _ _ h4
        · exact ⟨by linarith, ⟨_, Or.inr ⟨0, le_rfl, rfl⟩, by linarith⟩, fun _ => by linarith⟩
        · refine ⟨by linarith, ?_, fun h => absurd h h1⟩
          rcases q3 with ⟨d0, q3⟩ | q3
          · exact ⟨_, Or.inl ⟨d0, rfl⟩, by linarith⟩
          · exact ⟨_, Or.inr ⟨0, le_rfl, rfl⟩, by linarith⟩
      · obtain ⟨d0, d1⟩ := D.odd p
        have e : sg L 0 = 1 := by unfold sg; rw [ite_eq_left (by omega)]
        rw [e]
        have d3 : θ 0 * ((n 0 + 1) * Q 0) ≤ θ 0 * G := mul_le_mul_of_nonneg_left d1 (θ0 0 (Nat.zero_le _)).le
        have d4 := D.tG d0 0 (Nat.zero_le _); have d5 := D.Rω
        rcases cs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ <;> have h3 := mul _ _ h3 <;> have h4 := mul _ _ h4
        · exact ⟨by linarith, ⟨_, Or.inl ⟨d0, rfl⟩, by linarith⟩, fun _ => by linarith⟩
        · exact ⟨by linarith, ⟨_, Or.inl ⟨d0, rfl⟩, by linarith⟩, fun h => absurd h h1⟩
    | succ t ih =>
      intro ht
      obtain ⟨i1, ⟨W, i2, i2'⟩, i3⟩ := ih (by omega)
      have W0 := Wp t (by omega) W i2
      have hθ := Wθ t (t + 1) (Nat.lt_succ_self t) ht.le W i2
      have q0 := Q1 t (by omega); have q1 := Q1 (t + 1) (by omega); have qs := D.Qs t (by omega)
      obtain ⟨q2, q3⟩ := D.Q1 (t + 1) ht
      have hN := hn (t + 1); have hω1 := hω (t + 1) (by omega); have R1 := D.R1 (t + 1) (by omega); have Rω := D.Rω
      have hκ := hκ (t + 1) (by omega)
      have m := H.mem (t + 1) (by omega)
      have he := H.he (t + 1) (by omega)
      have ss := sg_succ t (by omega : t < L)
      have hw : ∀ u w : ℝ, u < w → (u ≤ a t ∧ a t ≤ w) → (u ≤ e (t + 1) ∧ e (t + 1) ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u) := fun u w huw h1 h2 =>
        H.w t (by omega) u w huw h1 h2 (fun hs => by rcases (hS _).1 hs with h | h <;> omega)
      have st := fun X Y h1 h2 h3 h4 => mid' (n (t + 1)) ω (a t) _ _ (a (t + 1)) _ X Y (sg L t) (sg_cases L t) hN (by linarith) m h1 h2 h3 h4 he hw
      have x1 : ∀ Z, (n (t + 1) + 1) * (Z / Q t) * Q (t + 1) = Z := fun Z => by rw [qs]; field_simp
      have x2 : ∀ Z, n (t + 1) * (Z / Q t) * Q (t + 1) * (n (t + 1) + 1) = n (t + 1) * Z := fun Z => by rw [qs]; field_simp
      have mul : ∀ x z, x < z → x * Q (t + 1) < z * Q (t + 1) := fun x z h => mul_lt_mul_of_pos_right h (by linarith)
      have dv : ∀ x Z, x * Q t < Z → x < Z / Q t := fun x Z h => (lt_div_iff₀ (by linarith)).2 h
      have st1 := st (R / Q t) (W / Q t) (dv _ _ i1) (dv _ _ i2') (by positivity) (by positivity)
      rw [ss, neg_neg]
      -- a tier with both signs
      have both : lo (t + 1) ≤ 0 → 0 ≤ hi (t + 1) → -sg L t * a (t + 1) * Q (t + 1) < ω ∧ ∃ W, Wr (t + 1) W ∧ sg L t * a (t + 1) * Q (t + 1) < W := fun h1 h2 => by
        obtain ⟨r1, r2⟩ := st1.1 h1 h2
        constructor
        · rcases r1 with r | r
          · have r := mul _ _ r
            have k : n (t + 1) * (R / Q t) * Q (t + 1) ≤ ω := le_of_mul_le_mul_right (by rw [x2]; exact R1) (by linarith : 0 < n (t + 1) + 1)
            linarith
          · have r := mul _ _ (hκ _ _ r)
            have k : θ (t + 1) * ((n (t + 1) + 1) * (W / Q t)) * Q (t + 1) = θ (t + 1) * W := by rw [mul_assoc, x1]
            linarith
        · rcases r2 with r | r
          · refine ⟨W, i2.imp id (fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩), ?_⟩
            have r := mul _ _ r
            have k : n (t + 1) * (W / Q t) * Q (t + 1) ≤ W := le_of_mul_le_mul_right (by rw [x2]; linarith) (by linarith : 0 < n (t + 1) + 1)
            linarith
          · refine ⟨_, Or.inr ⟨t + 1, le_rfl, rfl⟩, ?_⟩
            have r := mul _ _ (hκ _ _ r)
            have k : θ (t + 1) * ((n (t + 1) + 1) * (R / Q t)) * Q (t + 1) = θ (t + 1) * R := by rw [mul_assoc, x1]
            linarith
      have gen : -sg L t * a (t + 1) * Q (t + 1) < R ∧ ∃ W, Wr (t + 1) W ∧ sg L t * a (t + 1) * Q (t + 1) < W := by
        have E : Er (lo (t + 1)) (hi (t + 1)) (a t) → -sg L t * a (t + 1) * Q (t + 1) < R ∧ ∃ W, Wr (t + 1) W ∧ sg L t * a (t + 1) * Q (t + 1) < W := fun h => by
          obtain ⟨r1, r2⟩ := st1.2 h
          have r1 := mul _ _ r1; have r2 := mul _ _ r2; rw [x1] at r1 r2
          exact ⟨r1, W, i2.imp id (fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩), r2⟩
        rcases cl (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
        · obtain ⟨r1, r2⟩ := both h.1 h.2; exact ⟨by linarith, r2⟩
        · rcases (hS _).1 h.1 with h | h <;> omega
        · obtain rfl : t = u := by omega
          exact E h
        · obtain ⟨r1, r2⟩ := sm (L - (t + 1) - 1) (t + 1) (by omega) h
          have k : -sg L t * a (t + 1) < 1 ∧ sg L t * a (t + 1) < 1 := by rcases sg_cases L t with h | h <;> rw [h] <;> constructor <;> linarith
          have k1 := mul _ _ k.1; have k2 := mul _ _ k.2
          refine ⟨by linarith, ?_⟩
          rcases q3 with ⟨d0, q3⟩ | q3
          · exact ⟨_, Or.inl ⟨d0, rfl⟩, by linarith⟩
          · exact ⟨_, Or.inr ⟨t + 1, le_rfl, rfl⟩, by linarith⟩
      refine ⟨gen.1, gen.2, fun hF => ?_⟩
      rcases hF with h | ⟨h, hF⟩
      · exact (both h.1 h.2).1
      · have r := ((st (ω / Q t) (W / Q t) (dv _ _ (i3 hF)) (dv _ _ i2') (by positivity) (by positivity)).2 h).1
        have r := mul _ _ r; rwa [x1] at r
  -- the last tier
  rcases hK with hK | ⟨hK, hF⟩
  · rcases le_or_gt 0 (hi 0) with h | h
    · linarith [(t0.1 (by linarith) h).1]
    · have hh : -hi 0 ≤ 1 := by
        rcases cl 0 (Nat.zero_le _) with h' | h' | ⟨u, hu, _⟩ | ⟨_, h'⟩
        · linarith [h'.2]
        · exact h'.2.2
        · omega
        · have := (sm (L - 1) 0 (by omega) h').1; linarith
      linarith [t0.2 h hh, hn 0]
  · obtain ⟨t, rfl⟩ : ∃ t, L = t + 1 := ⟨L - 1, by omega⟩
    obtain ⟨i1, ⟨W, i2, i2'⟩, i3⟩ := inv t (Nat.lt_succ_self t)
    have e : sg (t + 1) t = 1 := by unfold sg; rw [ite_eq_left (by omega)]
    have W0 := Wp t (by omega) W i2
    have hθ := Wθ t (t + 1) (Nat.lt_succ_self t) le_rfl W i2
    have qs := D.Qs t (Nat.lt_succ_self t); rw [D.QL, mul_one] at qs
    have hN := hn (t + 1); have hω1 := hω (t + 1) le_rfl; have R1 := D.R1 (t + 1) le_rfl
    rw [e, qs] at i1 i2' i3
    have m := H.mem (t + 1) (Nat.lt_succ_self _)
    have he := H.he (t + 1) (Nat.lt_succ_self _)
    have st := fun x y h1 h2 h3 h4 c => AllK.step (n (t + 1)) ω (a t) _ _ (a (t + 1)) _ x y hN h1 h2 h3 m h4 hω1 (fun u w huw h1 h2 h3 => H.w t (Nat.lt_succ_self _) u w huw h2 h3 (fun _ => h1)) he c
    rcases hF with h | ⟨h, hF⟩
    · -- both signs
      have hx : n (t + 1) * (max 1 (W / (n (t + 1) + 1)) + 1) ≤ ω := by
        rcases max_cases 1 (W / (n (t + 1) + 1)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
        · linarith
        · have k1 := D.th (t + 1) le_rfl
          have k2 : (ω - n (t + 1)) * (n (t + 1) + 1) * (θ (t + 1) * W) ≤ (ω - n (t + 1)) * (n (t + 1) + 1) * ω := mul_le_mul_of_nonneg_left hθ (mul_nonneg (by linarith) (by linarith))
          have k3 : ω * (n (t + 1) * W) ≤ ω * ((ω - n (t + 1)) * (n (t + 1) + 1)) := by
            calc _ = _ := by linear_combination (-W) * k1
              _ ≤ _ := k2
              _ = _ := by ring
          have k4 := le_of_mul_le_mul_left k3 ω0
          rw [mul_add, mul_one, mul_div_assoc', ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; exact k4
      have hy : n (t + 1) * (R / (n (t + 1) + 1)) ≤ ω := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; exact R1
      rcases st _ (R / (n (t + 1) + 1)) (le_max_left _ _) (lt_max_of_lt_right ((lt_div_iff₀ (by linarith)).2 (by linarith))) (Or.inr ((lt_div_iff₀ (by linarith)).2 (by linarith))) hx (Or.inl h) with ⟨_, r | r⟩ | ⟨r, _⟩
      · linarith [r.1]
      · linarith [r.1]
      · exact r h
    · rcases h with h | h
      · have i3 := i3 hF
        rcases st 1 (ω / (n (t + 1) + 1)) le_rfl (by linarith [h.2.1]) (Or.inr ((lt_div_iff₀ (by linarith)).2 (by linarith))) (by linarith) (Or.inr (Or.inr (Or.inl (Or.inl h)))) with ⟨r, _⟩ | ⟨_, r | r, _⟩
        · linarith [r.2, h.1]
        · linarith [r (by linarith)]
        · rw [mul_div_cancel₀ _ (by linarith)] at r; linarith
      · linarith [h.1]
end
end EL.Gen.TwoK
