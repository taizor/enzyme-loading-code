/-
  **Theorem 20, safe side: one phosphatase P on every tier of a path** (tiers 0 .. L; the kinase E1 acts on tier 0 only).

  z_P = 1.  Write the top form of a tier as -(1 + s) (negative) or 1 + u (positive).  From a tier to the next one (N sites) the numbers
  s, u grow at most as
      negative → negative:  N (s + 2),      negative → positive:  (N + 1) s + 2 N,      positive → negative:  (N + 1) u.
  A tier with both signs gives at most N (s + 2) - 1 or N u - 1 for either sign; one such tier must exist.

  Call a sign at tier t *right* if alternating signs from t on give a negative value at the last tier.  R t is the largest value
  of the right sign from which alternation does not exceed W at the last tier.  Then after the first tier with both signs
      right sign: ≤ R t,       wrong sign: ≤ R t (positive), ≤ R t - 2 (negative), or below the bound without a tier of both signs,
  and this is preserved by every step (`invariant`).  No comparison of the paths is needed.
-/
import EnzymeLoadingLean.TwoThresholds

set_option Elab.async false

namespace EL.Gen
open Finset

/-- the numbers of the test with z_P = 1 -/
structure Num20 (n : ℕ → ℝ) (L : ℕ) (ω : ℝ) (lo hi a : ℕ → ℝ) (e : ℝ) : Prop where
  mem : ∀ t ≤ L, lo t ≤ a t ∧ a t ≤ hi t
  w0 : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ e ∧ e ≤ w) → hi 0 - lo 0 < n 0 * (w - u)
  w : ∀ t < L, ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a t ∧ a t ≤ w) → hi (t + 1) - lo (t + 1) < n (t + 1) * (w - u)
  c : ∀ t ≤ L, (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ (hi t < 0 ∧ -hi t ≤ 1) ∨ (∃ u, t = u + 1 ∧ Er (lo t) (hi t) (a u)) ∨ (t < L ∧ Sr ω (lo (t + 1)) (hi (t + 1)) (a t))
  s : ∃ t ≤ L, lo t ≤ -ω
  he : Sr ω (lo 0) (hi 0) e
  mix : ∃ t ≤ L, lo t ≤ 0 ∧ 0 ≤ hi t

section
variable {n : ℕ → ℝ} {L : ℕ} {ω : ℝ} {lo hi a : ℕ → ℝ} {e : ℝ}

/-- a top form that is explained by the next tier lies in (-1, 1) -/
theorem Num20.small (H : Num20 n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t < L, 2 * n (t + 1) + 1 ≤ ω) (k : ℕ) :
    ∀ t, t + k + 1 = L → Sr ω (lo (t + 1)) (hi (t + 1)) (a t) → -1 < a t ∧ a t < 1 := by
  induction k with
  | zero =>
    intro t ht h
    have m := H.mem (t + 1) (by omega)
    refine small_a (n (t + 1)) ω (a t) _ _ 1 (hn _) (hω t (by omega)) zero_le_one le_rfl (m.1.trans m.2) h (fun x hx hax => ?_) ?_
    · have := abs_le.1 hax
      right; have := H.w t (by omega) (-x) x (by linarith) ⟨by linarith, hx⟩ this; linarith
    · rcases H.c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain rfl : t = u := by omega
        rcases h with h | h; exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr ⟨h.1, Or.inr h.2⟩))]
      · omega
  | succ k ih =>
    intro t ht h
    have m := H.mem (t + 1) (by omega)
    refine small_a (n (t + 1)) ω (a t) _ _ 1 (hn _) (hω t (by omega)) zero_le_one le_rfl (m.1.trans m.2) h (fun x hx hax => ?_) ?_
    · have := abs_le.1 hax
      right; have := H.w t (by omega) (-x) x (by linarith) ⟨by linarith, hx⟩ this; linarith
    · rcases H.c (t + 1) (by omega) with h | h | ⟨u, hu, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain rfl : t = u := by omega
        rcases h with h | h; exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr ⟨h.1, Or.inr h.2⟩))]
      · have h' := ih (t + 1) (by omega) h
        rcases lt_or_ge (hi (t + 1)) 0 with h1 | h1
        · exact Or.inr (Or.inl ⟨h1, by linarith⟩)
        · rcases le_or_gt (lo (t + 1)) 0 with h2 | h2
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr (Or.inr (Or.inr ⟨h2, Or.inl (by linarith)⟩))

/-- the classes without the rule (S) -/
theorem Num20.cls (H : Num20 n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t < L, 2 * n (t + 1) + 1 ≤ ω) (t : ℕ) (ht : t ≤ L) :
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

/-- **one step**: X bounds the negative side of tier t, Y the positive one -/
theorem step20 (N a l' h' a' X Y : ℝ) (hN : 1 ≤ N) (hX : 0 ≤ X) (h1 : -a < 1 + X) (h2 : a ≤ 1 ∨ a < 1 + Y) (m : l' ≤ a' ∧ a' ≤ h')
    (w : ∀ u w : ℝ, u < w → (u ≤ 1 ∧ 1 ≤ w) → (u ≤ a ∧ a ≤ w) → h' - l' < N * (w - u))
    (c : (l' ≤ 0 ∧ 0 ≤ h') ∨ (h' < 0 ∧ -h' ≤ 1) ∨ Er l' h' a ∨ (0 < l' ∧ a' < 1)) :
    ((l' ≤ 0 ∧ 0 ≤ h') ∧ ((-l' < N * (X + 2) ∧ a' < N * (X + 2)) ∨ (-l' < N * Y ∧ a' < N * Y))) ∨
    (¬ (l' ≤ 0 ∧ 0 ≤ h') ∧ (-l' < 1 + N * (X + 2) ∨ -l' < 1 + (N + 1) * Y) ∧ (a' ≤ 1 ∨ a' < 1 + ((N + 1) * X + 2 * N))) := by
  have hNX : 0 ≤ N * X := by positivity
  rcases le_or_gt a 1 with ha | ha
  · -- the enzymes lie in [-(1 + X), 1]
    have hw := w (min a 0) 1 (by linarith [min_le_right a 0]) ⟨by linarith [min_le_right a 0], le_rfl⟩ ⟨min_le_left _ _, ha⟩
    have hs : N * (1 - min a 0) ≤ N * (X + 2) := mul_le_mul_of_nonneg_left (by rcases min_cases a 0 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith) (by linarith)
    by_cases hm : l' ≤ 0 ∧ 0 ≤ h'
    · left; exact ⟨hm, Or.inl ⟨by linarith, by linarith⟩⟩
    · right; refine ⟨hm, ?_⟩
      rcases c with h | ⟨h, h3⟩ | (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) | ⟨h, h3⟩
      · exact absurd h hm
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · refine ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inl h3.le⟩
  · have hY : a < 1 + Y := by rcases h2 with h | h; exacts [by linarith, h]
    have hw := w 1 a ha ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩
    have hs : N * (a - 1) < N * Y := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    by_cases hm : l' ≤ 0 ∧ 0 ≤ h'
    · left; exact ⟨hm, Or.inr ⟨by linarith, by linarith⟩⟩
    · right; refine ⟨hm, ?_⟩
      have hY0 : 0 < N * Y := mul_pos (by linarith) (by linarith)
      rcases c with h | ⟨h, h3⟩ | (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) | ⟨h, h3⟩
      · exact absurd h hm
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · linarith
      · exact ⟨Or.inl (by linarith), Or.inl h3.le⟩

/-- the numbers of the invariant: q, pp bound s, u before a tier with both signs; R is the target of the right sign; P δ is the
excess of the positive value at tier 0 that comes from E1 -/
structure Tgt (n : ℕ → ℝ) (L : ℕ) (q pp R P : ℕ → ℝ) (δ : ℝ) : Prop where
  q0 : q 0 = n 0
  q1 : ∀ t, 1 ≤ q t ∧ 0 ≤ pp t
  qf : ∀ t, n (t + 1) * (q t + 2) ≤ q (t + 1)
  qm : ∀ t, (n (t + 1) + 1) * pp t ≤ q (t + 1)
  pg : ∀ t, pp (t + 1) = (n (t + 1) + 1) * q t + 2 * n (t + 1)
  R0 : n 0 - 1 ≤ R 0
  Rf : ∀ t < L, n (t + 1) * (q t + 2) - 1 ≤ R (t + 1)
  Rm : ∀ t < L, n (t + 1) * pp t - 1 ≤ R (t + 1)
  Re : ∀ t < L, (L - t) % 2 = 0 → R (t + 1) = (n (t + 1) + 1) * R t + 2 * n (t + 1)
  Ro : ∀ t < L, (L - t) % 2 = 1 → R (t + 1) = (n (t + 1) + 1) * R t
  d0 : 0 ≤ δ
  P0 : P 0 = 1
  Ps : ∀ t, P (t + 1) = (n (t + 1) + 1) * P t
  d1 : ∀ t < L, n (t + 1) * (P t * δ) ≤ R t + 1
  d2 : ∀ t < L, 1 ≤ t → n (t + 1) * (P t * δ) ≤ R t

/-- the invariant at tier t -/
def Inv (L : ℕ) (q pp R P : ℕ → ℝ) (δ : ℝ) (lo hi a : ℕ → ℝ) (t : ℕ) : Prop :=
  ((∀ u ≤ t, ¬ (lo u ≤ 0 ∧ 0 ≤ hi u)) ∧ -lo t < 1 + q t ∧ (a t ≤ 1 ∨ a t < 1 + pp t)) ∨
  ((L - t) % 2 = 0 ∧ -lo t < 1 + R t ∧ (2 ≤ R t ∨ -lo t < q t) ∧ (a t ≤ 1 ∨ a t < pp t ∨ a t < 1 + (R t + P t * δ))) ∨
  ((L - t) % 2 = 1 ∧ (a t ≤ 1 ∨ a t < 1 + R t) ∧ (-lo t < q t ∨ (1 ≤ t ∧ -lo t < 1 + (R t - 2 + P t * δ))))

set_option maxHeartbeats 1000000 in
/-- **the invariant is preserved** -/
theorem invariant (H : Num20 n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t < L, 2 * n (t + 1) + 1 ≤ ω) {q pp R P : ℕ → ℝ} {δ : ℝ} (G : Tgt n L q pp R P δ)
    (t : ℕ) (ht : t < L) (h : Inv L q pp R P δ lo hi a t) : Inv L q pp R P δ lo hi a (t + 1) := by
  have hN := hn (t + 1)
  set N := n (t + 1) with hNdef
  have m := H.mem t ht.le
  have m' := H.mem (t + 1) ht
  have hc : (lo (t + 1) ≤ 0 ∧ 0 ≤ hi (t + 1)) ∨ (hi (t + 1) < 0 ∧ -hi (t + 1) ≤ 1) ∨ Er (lo (t + 1)) (hi (t + 1)) (a t) ∨ (0 < lo (t + 1) ∧ a (t + 1) < 1) := by
    rcases H.cls hn hω (t + 1) ht with h | h | ⟨u, hu, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain rfl : t = u := by omega
      exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have step := fun X Y (hX : 0 ≤ X) (h1 : -lo t < 1 + X) (h2 : a t ≤ 1 ∨ a t < 1 + Y) =>
    step20 N (a t) (lo (t + 1)) (hi (t + 1)) (a (t + 1)) X Y hN hX (by linarith) h2 m' (H.w t ht) hc
  obtain ⟨q1, pp1⟩ := G.q1 t
  have qf := G.qf t; have qm := G.qm t; have pg := G.pg t
  have Rf := G.Rf t ht; have Rm := G.Rm t ht
  have d1 := G.d1 t ht
  rw [← hNdef] at qf qm pg Rf Rm d1
  have hNq : 0 ≤ N * q t := by positivity
  have hq1 := (G.q1 (t + 1)).1
  have hR2 : 2 ≤ R (t + 1) := by nlinarith
  rcases h with ⟨h0, h1, h2⟩ | ⟨par, h1, h2, h3⟩ | ⟨par, h1, h2⟩
  · -- no tier with both signs so far
    rcases step (q t) (pp t) (by linarith) h1 h2 with ⟨hm, hb⟩ | ⟨hm, hb, hc⟩
    · -- the first one
      right
      rcases Nat.mod_two_eq_zero_or_one (L - (t + 1)) with p | p
      · left
        refine ⟨p, ?_, Or.inl hR2, Or.inr (Or.inr ?_)⟩
        · rcases hb with hb | hb <;> linarith [hb.1]
        · have : 0 ≤ P (t + 1) * δ := by
            have : ∀ u, 0 < P u := fun u => by
              induction u with
              | zero => rw [G.P0]; norm_num
              | succ u ih => rw [G.Ps]; exact mul_pos (by linarith [hn (u + 1)]) ih
            exact mul_nonneg (this _).le G.d0
          rcases hb with hb | hb <;> linarith [hb.2]
      · right
        refine ⟨p, Or.inr ?_, Or.inl ?_⟩
        · rcases hb with hb | hb <;> linarith [hb.2]
        · rcases hb with hb | hb <;> linarith [hb.1]
    · left
      refine ⟨fun u hu => ?_, ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hu with h | rfl; exacts [h0 u (by omega), hm]
      · rcases hb with hb | hb <;> linarith
      · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
  · -- negative is the right sign at t, positive at t + 1
    have p' : (L - (t + 1)) % 2 = 1 := by omega
    have Re := G.Re t ht par
    rw [← hNdef] at Re
    have Ps := G.Ps t; rw [← hNdef] at Ps
    have hPd : (N + 1) * (P t * δ) = P (t + 1) * δ := by rw [Ps]; ring
    right; right; refine ⟨p', ?_⟩
    have hR0 : 0 ≤ R t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; linarith [G.R0, hn 0]
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have := G.Rf u (by omega); have := (G.q1 u).1; nlinarith [hn (u + 1)]
    have hP0 : 0 ≤ P t * δ := by
      have : ∀ u, 0 < P u := fun u => by
        induction u with
        | zero => rw [G.P0]; norm_num
        | succ u ih => rw [G.Ps]; exact mul_pos (by linarith [hn (u + 1)]) ih
      exact mul_nonneg (this _).le G.d0
    have hNP : 0 ≤ N * (P t * δ) := by positivity
    have hNR : 0 ≤ N * R t := by positivity
    -- the bound of the positive side
    have pos : ∀ X, 0 ≤ X → X ≤ R t → -lo t < 1 + X → (2 ≤ X ∨ X + 1 ≤ q t ∨ 2 ≤ R t) → _ := fun X hX hXR h _ => And.intro (step X (pp t - 1) hX h) (step X (R t + P t * δ) hX h)
    -- the negative side of tier t: at most R t, and small if R t < 2
    obtain ⟨X, hX0, hXR, hX1, hX2⟩ : ∃ X, 0 ≤ X ∧ X ≤ R t ∧ -lo t < 1 + X ∧ (2 ≤ R t ∨ X + 1 ≤ q t) := by
      rcases h2 with h2 | h2
      · exact ⟨R t, hR0, le_rfl, h1, Or.inl h2⟩
      · exact ⟨min (R t) (q t - 1), le_min hR0 (by linarith), min_le_left _ _, by rcases min_cases (R t) (q t - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith,
          Or.inr (by linarith [min_le_right (R t) (q t - 1)])⟩
    have hNX : N * X ≤ N * R t := mul_le_mul_of_nonneg_left hXR (by linarith)
    have hneg : 1 + N * (X + 2) ≤ q (t + 1) ∨ 1 + N * (X + 2) ≤ 1 + (R (t + 1) - 2 + P (t + 1) * δ) := by
      rcases hX2 with h | h
      · right; rw [← hPd]; linarith
      · left; have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ N); linarith
    have hneg' : ∀ x, x < 1 + N * (X + 2) → (x < q (t + 1) ∨ 1 ≤ t + 1 ∧ x < 1 + (R (t + 1) - 2 + P (t + 1) * δ)) := fun x hx => by
      rcases hneg with h | h; exacts [Or.inl (by linarith), Or.inr ⟨by omega, by linarith⟩]
    rcases (show a t ≤ 1 ∨ (1 < a t ∧ a t < pp t) ∨ (1 < a t ∧ a t < 1 + (R t + P t * δ)) by
        rcases le_or_gt (a t) 1 with h | h
        · exact Or.inl h
        · rcases h3 with h' | h' | h'; exacts [by linarith, Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr ⟨h, h'⟩)]) with h4 | ⟨h5, h4⟩ | ⟨_, h4⟩
    · rcases step X 0 hX0 hX1 (Or.inl h4) with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith [hb.2]), hneg' _ (by linarith [hb.1])⟩
      · exact ⟨Or.inl (by linarith [hb.2]), Or.inl (by linarith [hb.1])⟩
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ hb, hneg' _ (by linarith [mul_nonneg (by linarith : 0 ≤ N) hX0])]
    · have k : (N + 1) * (pp t - 1) = (N + 1) * pp t - N - 1 := by ring
      rcases step X (pp t - 1) hX0 hX1 (Or.inr (by linarith)) with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith [hb.2]), hneg' _ (by linarith [hb.1])⟩
      · exact ⟨Or.inr (by linarith [hb.2]), Or.inl (by linarith [hb.1])⟩
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ hb, Or.inl (by linarith)]
    · have k : (N + 1) * (R t + P t * δ) = (N + 1) * R t + P (t + 1) * δ := by rw [← hPd]; ring
      rcases step X (R t + P t * δ) hX0 hX1 (Or.inr h4) with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
      · exact ⟨Or.inr (by linarith [hb.2]), hneg' _ (by linarith [hb.1])⟩
      · exact ⟨Or.inr (by linarith [hb.2]), Or.inr ⟨by omega, by linarith [hb.1]⟩⟩
      · refine ⟨?_, ?_⟩
        · rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (by linarith)]
        · rcases hb with hb | hb; exacts [hneg' _ hb, Or.inr ⟨by omega, by linarith⟩]
  · -- positive is the right sign at t, negative at t + 1
    have p' : (L - (t + 1)) % 2 = 0 := by omega
    have Ro := G.Ro t ht par
    rw [← hNdef] at Ro
    have Ps := G.Ps t; rw [← hNdef] at Ps
    have hPd : (N + 1) * (P t * δ) = P (t + 1) * δ := by rw [Ps]; ring
    have hP0 : 0 ≤ P t * δ := by
      have : ∀ u, 0 < P u := fun u => by
        induction u with
        | zero => rw [G.P0]; norm_num
        | succ u ih => rw [G.Ps]; exact mul_pos (by linarith [hn (u + 1)]) ih
      exact mul_nonneg (this _).le G.d0
    have hR0 : 0 ≤ R t := by nlinarith
    have hNR : 0 ≤ N * R t := by positivity
    have hNP : 0 ≤ N * (P t * δ) := by positivity
    right; left
    -- the negative side of tier t
    rcases h2 with h2 | h2
    · have k : N * (q t - 1 + 2) = N * (q t + 2) - N := by ring
      have k' : (N + 1) * (q t - 1) + 2 * N = (N + 1) * q t + 2 * N - (N + 1) := by ring
      rcases step (q t - 1) (R t) (by linarith) (by linarith) h1 with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
      · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inl (by linarith [hb.2]))⟩
      · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inr (by linarith [hb.2]))⟩
      · refine ⟨p', by rcases hb with hb | hb <;> linarith, Or.inl hR2, ?_⟩
        rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (Or.inl (by linarith))]
    · obtain ⟨t0, h2⟩ := h2
      have d2 := G.d2 t ht t0
      rw [← hNdef] at d2
      have k1 : N * (R t - 2 + P t * δ + 2) = N * R t + N * (P t * δ) := by ring
      have k2 : (N + 1) * (R t - 2 + P t * δ) + 2 * N = (N + 1) * R t - 2 + P (t + 1) * δ := by rw [← hPd]; ring
      rcases le_or_gt 0 (R t - 2 + P t * δ) with hX | hX
      · rcases step _ (R t) hX h2 h1 with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
        · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inr (by linarith [hb.2]))⟩
        · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inr (by linarith [hb.2]))⟩
        · refine ⟨p', by rcases hb with hb | hb <;> linarith, Or.inl hR2, ?_⟩
          rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (Or.inr (by linarith))]
      · have hNq' : N ≤ N * q t := le_mul_of_one_le_right (by linarith) q1
        rcases step 0 (R t) le_rfl (by linarith) h1 with ⟨_, hb | hb⟩ | ⟨_, hb, hc⟩
        · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inl (by linarith [hb.2]))⟩
        · exact ⟨p', by linarith [hb.1], Or.inl hR2, Or.inr (Or.inr (by linarith [hb.2]))⟩
        · refine ⟨p', by rcases hb with hb | hb <;> linarith, Or.inl hR2, ?_⟩
          rcases hc with hc | hc; exacts [Or.inl hc, Or.inr (Or.inl (by linarith))]

theorem Tgt.Rpos {q pp R P : ℕ → ℝ} {δ : ℝ} (G : Tgt n L q pp R P δ) (hn : ∀ u, 1 ≤ n u) (t : ℕ) (ht : t < L) : 0 ≤ R t ∧ R t + R t ≤ R (t + 1) ∧ q t ≤ R (t + 1) := by
  have hN := hn (t + 1); have q1 := (G.q1 t).1
  have hf := G.Rf t ht
  have hq : n (t + 1) * q t ≥ q t := le_mul_of_one_le_left (by linarith) hN
  have h1 : q t ≤ R (t + 1) := by nlinarith
  rcases Nat.mod_two_eq_zero_or_one (L - t) with p | p
  · have := G.Re t ht p
    have hR0 : 0 ≤ R t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; linarith [G.R0, hn 0]
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have := G.Rf u (by omega); have := (G.q1 u).1; nlinarith [hn (u + 1)]
    exact ⟨hR0, by nlinarith, h1⟩
  · have := G.Ro t ht p
    have hR0 : 0 ≤ R t := by nlinarith
    exact ⟨hR0, by nlinarith, h1⟩

/-- **the safe side of Theorem 20, the numbers** (δ bounds the excess at tier 0 for even L, and the positive value itself for odd L) -/
theorem core20 (H : Num20 n L ω lo hi a e) (hn : ∀ u, 1 ≤ n u) (hω : ∀ t < L, 2 * n (t + 1) + 1 ≤ ω) (hω0 : n 0 + 2 ≤ ω) (hL : 1 ≤ L) {q pp R P : ℕ → ℝ} {δ : ℝ} (G : Tgt n L q pp R P δ)
    (hRL : R L + 1 ≤ ω) (h0 : ω * n 0 ≤ (ω - n 0) * (1 + (R 0 + δ))) (h0' : L % 2 = 1 → δ = 0) : False := by
  have m := H.mem 0 (Nat.zero_le _)
  obtain ⟨p1, p2⟩ := tier0 (n 0) ω (lo 0) (hi 0) e (hn 0) (by linarith) H.w0 H.he
  have hn0 := hn 0
  have hc := H.cls hn hω 0 (Nat.zero_le _)
  have base : Inv L q pp R P δ lo hi a 0 := by
    by_cases hm : lo 0 ≤ 0 ∧ 0 ≤ hi 0
    · obtain ⟨r1, r2⟩ := p1 hm.1 hm.2
      have r3 : hi 0 < 1 + (R 0 + δ) := by
        by_contra h; push Not at h
        have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ω - n 0); linarith
      right
      rcases Nat.mod_two_eq_zero_or_one L with p | p
      · left; exact ⟨by simpa using p, by linarith [G.R0], Or.inr (by rw [G.q0]; exact r1), Or.inr (Or.inr (by rw [G.P0]; linarith))⟩
      · right; rw [h0' p] at r3
        exact ⟨by simpa using p, Or.inr (by linarith), Or.inl (by rw [G.q0]; exact r1)⟩
    · left
      refine ⟨fun u hu => by obtain rfl : u = 0 := by omega
                             exact hm, ?_, ?_⟩
      · rw [G.q0]
        rcases hc with h | h | ⟨u, hu, _⟩ | h
        exacts [absurd h hm, p2 h.1 h.2, by omega, by linarith [h.1]]
      · rcases hc with h | h | ⟨u, hu, _⟩ | h
        exacts [absurd h hm, Or.inl (by linarith), by omega, Or.inl h.2.le]
  have inv : ∀ t ≤ L, Inv L q pp R P δ lo hi a t := by
    intro t
    induction t with
    | zero => intro _; exact base
    | succ t ih => intro ht; exact invariant H hn hω G t (by omega) (ih (by omega))
  have mono : ∀ k t, t + k = L → R t ≤ R L := by
    intro k
    induction k with
    | zero => intro t h; rw [← h]; exact le_rfl
    | succ k ih => intro t h; have := G.Rpos hn t (by omega); have := ih (t + 1) (by omega); linarith
  obtain ⟨t, ht, hs⟩ := H.s
  rcases Nat.lt_or_eq_of_le ht with ht' | rfl
  · obtain ⟨r1, r2, r3⟩ := G.Rpos hn t ht'
    have r4 := mono (L - (t + 1)) (t + 1) (by omega)
    rcases inv t ht with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h | ⟨h1, h⟩⟩
    · linarith
    · linarith
    · linarith
    · have d := G.d2 t ht' h1
      have hP : 0 ≤ P t * δ := by
        have : ∀ u, 0 < P u := fun u => by
          induction u with
          | zero => rw [G.P0]; norm_num
          | succ u ih => rw [G.Ps]; exact mul_pos (by linarith [hn (u + 1)]) ih
        exact mul_nonneg (this _).le G.d0
      have := le_mul_of_one_le_left hP (hn (t + 1))
      linarith
  · rcases inv t le_rfl with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · obtain ⟨u, hu, hm⟩ := H.mix
      exact h u hu hm
    · linarith
    · simp at h
end

/-! ### the threshold -/

/-- q t, pp t: the largest s (negative) and u (positive) before a tier with both signs -/
noncomputable def qp (n : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (n 0, 0)
  | t + 1 => (max (n (t + 1) * ((qp n t).1 + 2)) ((n (t + 1) + 1) * (qp n t).2), (n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))
/-- the value at the first tier with both signs, plus 1 -/
noncomputable def pv (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => n 0
  | t + 1 => max (n (t + 1) * ((qp n t).1 + 2)) (n (t + 1) * (qp n t).2)
/-- alternating signs through the last k tiers, from the value x of the right sign at tier t -/
noncomputable def alt (n : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => x
  | k + 1, t, x => alt n k (t + 1) ((n (t + 1) + 1) * x + if k % 2 = 1 then 2 * n (t + 1) else 0)
/-- ∏ (n_j + 1) over the k tiers after tier t -/
noncomputable def pr (n : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, t => (n (t + 1) + 1) * pr n k (t + 1)
/-- the largest root of (W - K)(W - e) = D -/
noncomputable def root2 (K e D : ℝ) : ℝ := (K + e + Real.sqrt ((K - e) ^ 2 + 4 * D)) / 2

/-- **W\* of Theorem 20** for the tiers 0 .. L: the maximum over the tier t of the first tier with both signs of the linear form
alt (L - t) t (pv t - 1); for odd L (an even number of tiers) also the root R_T of (W - K)(W - n₀ + 1) = n₀² ∏ (n_j + 1),
K = alt L 0 (n₀ - 1).  In the words of the paper: pv t is the value of the best word in (f | g m)*(f | g f₀), then d, then (m | ε)(g m)*. -/
noncomputable def W20 (n : ℕ → ℝ) (L : ℕ) : ℝ :=
  max ((range (L + 1)).sup' ⟨0, by simp⟩ (fun t => alt n (L - t) t (pv n t - 1))) (if L % 2 = 1 then root2 (alt n L 0 (n 0 - 1)) (n 0 - 1) (n 0 ^ 2 * pr n L 0) else 0)

theorem root2_ge (K e D W : ℝ) (hD : 0 ≤ D) (h : root2 K e D ≤ W) : K ≤ W ∧ e ≤ W ∧ D ≤ (W - K) * (W - e) := by
  have h0 : 0 ≤ (K - e) ^ 2 + 4 * D := by positivity
  have h1 := Real.sq_sqrt h0; have h2 := Real.sqrt_nonneg ((K - e) ^ 2 + 4 * D)
  have h3 : |K - e| ≤ Real.sqrt ((K - e) ^ 2 + 4 * D) := Real.abs_le_sqrt (by linarith)
  have h4 := abs_le.1 h3
  unfold root2 at h
  refine ⟨by linarith [h4.2], by linarith [h4.1], ?_⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * W - K - e - Real.sqrt ((K - e) ^ 2 + 4 * D)) (by linarith [h4.1] : 0 ≤ 2 * W - K - e + Real.sqrt ((K - e) ^ 2 + 4 * D))]
theorem root2_lt (K e D W : ℝ) (hD : 0 < D) (he : e < W) (h : W < root2 K e D) : (W - K) * (W - e) < D := by
  rcases le_or_gt W K with hK | hK
  · nlinarith
  · have h0 : 0 ≤ (K - e) ^ 2 + 4 * D := by positivity
    have h1 := Real.sq_sqrt h0; have h2 := Real.sqrt_nonneg ((K - e) ^ 2 + 4 * D)
    unfold root2 at h
    nlinarith [mul_pos (by linarith : 0 < K + e + Real.sqrt ((K - e) ^ 2 + 4 * D) - 2 * W) (by linarith : 0 < 2 * W - K - e + Real.sqrt ((K - e) ^ 2 + 4 * D))]

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)

include hn in
theorem pr_pos (k t : ℕ) : 0 < pr n k t := by
  induction k generalizing t with
  | zero => exact one_pos
  | succ k ih => exact mul_pos (by linarith [hn (t + 1)]) (ih _)

theorem alt_affine (k t : ℕ) (x y : ℝ) : alt n k t x = alt n k t y + pr n k t * (x - y) := by
  induction k generalizing t x y with
  | zero => simp [alt, pr]
  | succ k ih => unfold alt pr; rw [ih (t + 1) _ ((n (t + 1) + 1) * y + if k % 2 = 1 then 2 * n (t + 1) else 0)]; ring

/-- the target of the right sign, k tiers before the last one -/
noncomputable def tg (W : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => W
  | k + 1, t => (tg W k (t + 1) - if k % 2 = 1 then 2 * n (t + 1) else 0) / (n (t + 1) + 1)

include hn in
theorem alt_le_iff (W : ℝ) (k t : ℕ) (x : ℝ) : alt n k t x ≤ W ↔ x ≤ tg n W k t := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    have : 0 < n (t + 1) + 1 := by linarith [hn (t + 1)]
    unfold alt tg; rw [ih, le_div_iff₀ this, le_sub_iff_add_le, mul_comm x]

include hn in
theorem qp_ge (t : ℕ) : 1 ≤ (qp n t).1 ∧ 0 ≤ (qp n t).2 := by
  induction t with
  | zero => exact ⟨hn 0, le_rfl⟩
  | succ t ih =>
    have := hn (t + 1)
    unfold qp; constructor
    · exact le_max_of_le_left (by nlinarith [ih.1])
    · have := ih.1; positivity

set_option maxHeartbeats 1000000 in
include hn in
/-- the numbers of the invariant exist for W ≥ W* -/
theorem tgt_of_ge (L : ℕ) (hL : 1 ≤ L) (W : ℝ) (h : W20 n L ≤ W) : ∃ (q pp R P : ℕ → ℝ) (δ : ℝ), Tgt n L q pp R P δ ∧ R L = W ∧
    (W + 1) * n 0 ≤ (W + 1 - n 0) * (1 + (R 0 + δ)) ∧ (L % 2 = 1 → δ = 0) := by
  let R : ℕ → ℝ := fun t => tg n W (L - t) t
  have hF : ∀ t ≤ L, pv n t - 1 ≤ R t := fun t ht => (alt_le_iff n hn W _ _ _).1 (by
    refine le_trans ?_ ((le_max_left _ _).trans h)
    exact Finset.le_sup' (fun t => alt n (L - t) t (pv n t - 1)) (mem_range.2 (by omega)))
  have hRL : R L = W := by simp [R, tg]
  have hRs : ∀ t < L, R (t + 1) = (n (t + 1) + 1) * R t + if (L - t) % 2 = 0 then 2 * n (t + 1) else 0 := fun t ht => by
    have e : L - t = (L - (t + 1)) + 1 := by omega
    have : n (t + 1) + 1 ≠ 0 := by linarith [hn (t + 1)]
    have e2 : R t = (R (t + 1) - if (L - (t + 1)) % 2 = 1 then 2 * n (t + 1) else 0) / (n (t + 1) + 1) := by simp only [R]; rw [e]; rfl
    rw [e2, mul_div_cancel₀ _ this]
    rcases Nat.mod_two_eq_zero_or_one (L - t) with p | p
    · rw [ite_eq_left p, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  let P : ℕ → ℝ := fun t => pr n t 0
  have prs : ∀ k t, pr n (k + 1) t = (n (t + k + 1) + 1) * pr n k t := by
    intro k
    induction k with
    | zero => intro t; simp [pr]
    | succ k ih => intro t; rw [pr, ih (t + 1)]; conv_rhs => rw [pr]
                   rw [show t + 1 + k + 1 = t + (k + 1) + 1 by omega]; ring
  have hP : ∀ t, P (t + 1) = (n (t + 1) + 1) * P t := fun t => by simp only [P]; rw [prs, zero_add]
  have hP1 : ∀ t, 0 < P t := fun t => pr_pos n hn t 0
  have hP2 : ∀ t, 1 ≤ P t := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [hP]; nlinarith [hn (t + 1)]
  have hn0 := hn 0
  have hR0 : n 0 - 1 ≤ R 0 := hF 0 (Nat.zero_le _)
  have hf : ∀ t < L, n (t + 1) * ((qp n t).1 + 2) - 1 ≤ R (t + 1) := fun t ht => by
    have := hF (t + 1) ht; unfold pv at this; linarith [le_max_left (n (t + 1) * ((qp n t).1 + 2)) (n (t + 1) * (qp n t).2)]
  -- W is large
  have hbig : ∀ t, 1 ≤ t → t ≤ L → n 0 * P t ≤ R t ∨ L % 2 = 1 := by
    intro t h1
    by_cases hp : L % 2 = 1
    · exact fun _ => Or.inr hp
    · induction t, h1 using Nat.le_induction with
      | base =>
        intro _; left
        have := hRs 0 (by omega)
        rw [ite_eq_left (by omega : (L - 0) % 2 = 0)] at this
        have e : P 1 = n 1 + 1 := by simp [P, pr]
        rw [zero_add] at this; rw [e, this]; nlinarith [hn 1]
      | succ t ht ih =>
        intro ht'; left
        have h3 := (ih (by omega)).resolve_right hp
        rw [hRs t (by omega), hP]
        have h4 : 0 ≤ (if (L - t) % 2 = 0 then 2 * n (t + 1) else 0) := by split_ifs <;> linarith [hn (t + 1)]
        have := mul_le_mul_of_nonneg_left h3 (by linarith [hn (t + 1)] : 0 ≤ n (t + 1) + 1)
        linarith
  have mono : ∀ k t, t + k = L → R t ≤ W := by
    intro k
    induction k with
    | zero => intro t h; rw [← hRL, ← h]; exact le_rfl
    | succ k ih =>
      intro t h
      have h3 := hRs t (by omega); have h4 := ih (t + 1) (by omega)
      have h5 : 0 ≤ (if (L - t) % 2 = 0 then 2 * n (t + 1) else 0) := by split_ifs <;> linarith [hn (t + 1)]
      have h6 := hf t (by omega); have h7 := (qp_ge n hn t).1; have h8 := hn (t + 1)
      have h9 : 0 ≤ R (t + 1) := by nlinarith
      by_contra hc; push Not at hc
      nlinarith
  have hWe : n 0 - 1 < W := by
    have h1 := hf 0 hL; have h2 := mono (L - 1) 1 (by omega)
    simp only [qp, zero_add] at h1
    nlinarith [hn 1]
  have hd : 0 < W + 1 - n 0 := by linarith
  let δ : ℝ := if L % 2 = 1 then 0 else n 0 ^ 2 / (W + 1 - n 0)
  have hδ0 : 0 ≤ δ := by simp only [δ]; split_ifs; exacts [le_rfl, div_nonneg (sq_nonneg _) hd.le]
  have hd1 : ∀ t < L, n (t + 1) * (P t * δ) ≤ n 0 := fun t ht => by
    by_cases hp : L % 2 = 1
    · simp only [δ, hp, ite_true, mul_zero]; linarith
    · have h1 := (hbig (t + 1) (by omega) ht).resolve_right hp
      have h2 := mono (L - (t + 1)) (t + 1) (by omega)
      rw [hP] at h1
      simp only [δ, hp, ite_false]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
      have := hP2 t
      have : n 0 * (n 0 * ((n (t + 1) + 1) * P t)) ≤ n 0 * W := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : n 0 * n 0 ≤ n 0 * n 0 * P t := le_mul_of_one_le_right (by positivity) (hP2 t)
      nlinarith
  refine ⟨fun t => (qp n t).1, fun t => (qp n t).2, R, P, δ, ⟨rfl, qp_ge n hn, fun t => le_max_left _ _, fun t => le_max_right _ _, fun t => rfl, hR0, hf, fun t ht => ?_,
    fun t ht hp => by rw [hRs t ht, ite_eq_left hp], fun t ht hp => by rw [hRs t ht, ite_eq_right (by omega), add_zero], hδ0, rfl, hP, fun t ht => ?_, fun t ht h1 => ?_⟩, hRL, ?_, fun hp => by simp [δ, hp]⟩
  · have := hF (t + 1) ht; unfold pv at this; linarith [le_max_right (n (t + 1) * ((qp n t).1 + 2)) (n (t + 1) * (qp n t).2)]
  · have h1 := hd1 t ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at h1 ⊢; linarith
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      by_cases hp : L % 2 = 1
      · simp only [δ, hp, ite_true, mul_zero]
        have := hf u (by omega); have := (qp_ge n hn u).1; nlinarith [hn (u + 1)]
      · have := (hbig (u + 1) h0 (by omega)).resolve_right hp
        have := le_mul_of_one_le_right (by linarith : 0 ≤ n 0) (hP2 (u + 1)); linarith
  · by_cases hp : L % 2 = 1
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      simp only [δ, hp, ite_true, mul_zero]
      have := hf u (by omega); have := (qp_ge n hn u).1; nlinarith [hn (u + 1)]
    · have := (hbig t h1 (by omega)).resolve_right hp
      have := le_mul_of_one_le_right (by linarith : 0 ≤ n 0) (hP2 t); linarith [hd1 t ht]
  · by_cases hp : L % 2 = 1
    · simp only [δ, hp, ite_true, add_zero]
      have h1 := (le_max_right _ _).trans h
      rw [ite_eq_left hp] at h1
      have hD : 0 < n 0 ^ 2 * pr n L 0 := mul_pos (by positivity) (pr_pos n hn _ _)
      obtain ⟨_, _, h2⟩ := root2_ge _ _ _ _ hD.le h1
      -- the target at tier 0 is at least the positive value there
      have h3 : n 0 - 1 + n 0 ^ 2 / (W + 1 - n 0) ≤ R 0 := by
        refine (alt_le_iff n hn W _ _ _).1 ?_
        rw [Nat.sub_zero, alt_affine n L 0 _ (n 0 - 1), add_sub_cancel_left, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hd]
        linarith
      have := mul_le_mul_of_nonneg_left h3 hd.le
      rw [mul_add, mul_div_cancel₀ _ hd.ne'] at this
      nlinarith
    · simp only [δ, hp, ite_false]
      have := mul_le_mul_of_nonneg_left hR0 hd.le
      have e : (W + 1 - n 0) * (1 + (R 0 + n 0 ^ 2 / (W + 1 - n 0))) = (W + 1 - n 0) * (1 + R 0) + n 0 ^ 2 := by
        rw [← add_assoc, mul_add, mul_div_cancel₀ _ hd.ne']
      rw [e]; nlinarith
end
end EL.Gen
