/-
  **Any pattern of enzyme sharing.**  Every tier has two enzymes, the same on all its steps; an enzyme may act on any number of tiers.  The network is a graph: the enzymes are the
  vertices, a tier is an edge between its two enzymes.

  The safe loading is decided by the single tiers and by the *circuits* of the graph.  Put ω = W + 1 and, for a tier with n sites,
      ρ = (ω - n)/n        if its two enzymes have opposite signs,
      ρ = (ω + n)/(n + 1)  if they have the same sign.
  `reason`: an enzyme v with z_v ≠ 0 is explained by some tier, and the other enzyme u of this tier satisfies |z_u| > ρ |z_v|.
  Go from v to u, and on.  The graph is finite, so the way closes to a circuit, and on it the product of the ρ is < 1.  The number of sign changes around a circuit is even.
  So the network is safe if every product with an even number of opposite tiers is ≥ 1 on every circuit.  At the root of "product = 1" the inequalities become equalities, and
  they give the witness for every smaller ω (`ring_wit`).
-/
import EnzymeLoadingLean.Loads
import Mathlib.Dynamics.PeriodicPts.Defs

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network Function

variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε]

variable {A : Arch τ ε}

theorem Arch.Edges.of_act {e p : τ → A.Free} (E : A.Edges e p) {t : τ} {u v : A.Free} (h : u = e t ∧ v = p t ∨ u = p t ∧ v = e t) (i) : A.act t i = {u, v} := by
  rw [E.act]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, pair_comm _ _]

/-- the numbers of one tier: it explains v, u is its other enzyme -/
theorem edge_num (ω n l h v u : ℝ) (hn : 1 ≤ n) (hω : n ≤ ω) (h1 : 1 < ω) (hv : v ≠ 0) (lh : l ≤ h)
    (w : ∀ a b : ℝ, a < b → (a ≤ v ∧ v ≤ b) → (a ≤ u ∧ u ≤ b) → h - l < n * (b - a)) (s : Sr ω l h v) (c : (l ≤ 0 ∧ 0 ≤ h) ∨ Er l h u) :
    u ≠ 0 ∧ rho n ω (0 < v * u) * |v| < |u| ∧ (v * u < 0 → ω * |v| ≤ (if 0 < v then -l else h) ∧ l ≤ 0 ∧ 0 ≤ h) := by
  -- the case v > 0; the other one by a reflection
  have key : ∀ l h v u : ℝ, 0 < v → l ≤ h → (∀ a b : ℝ, a < b → (a ≤ v ∧ v ≤ b) → (a ≤ u ∧ u ≤ b) → h - l < n * (b - a)) → l ≤ -(ω * v) → ((l ≤ 0 ∧ 0 ≤ h) ∨ Er l h u) →
      (0 < u ∧ (ω + n) * v < (n + 1) * u) ∨ (u < 0 ∧ (ω - n) * v < n * -u ∧ l ≤ 0 ∧ 0 ≤ h) := by
    intro l h v u hv lh w s c
    have ov : n * v ≤ ω * v := mul_le_mul_of_nonneg_right hω hv.le
    have vv : v ≤ n * v := le_mul_of_one_le_left hv.le hn
    rcases lt_or_ge u 0 with hu | hu
    · right
      have := w u v (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      rcases c with c | ⟨_, a, _⟩ | ⟨a, _, _⟩
      · exact ⟨hu, by nlinarith, c⟩
      · linarith
      · linarith
    · rcases le_or_gt u v with uv | uv
      · exfalso
        have := w 0 v hv ⟨hv.le, le_rfl⟩ ⟨hu, uv⟩
        rcases uv.eq_or_lt with uv | uv
        · subst uv
          have q0 : 0 < (ω - 1) * u / n := div_pos (mul_pos (by linarith) hv) (by linarith)
          have := w u (u + (ω - 1) * u / n) (by linarith) ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩
          rw [add_sub_cancel_left, mul_div_cancel₀ _ (by linarith)] at this
          rcases c with c | ⟨_, a, b⟩ | ⟨_, a, _⟩ <;> nlinarith
        · have := w u v uv ⟨uv.le, le_rfl⟩ ⟨le_rfl, uv.le⟩
          rcases c with c | ⟨_, a, b⟩ | ⟨_, a, _⟩
          · nlinarith
          · nlinarith
          · linarith
      · left
        have := w v u uv ⟨le_rfl, uv.le⟩ ⟨uv.le, le_rfl⟩
        rcases c with c | ⟨_, a, b⟩ | ⟨_, a, _⟩
        · exact ⟨by linarith, by nlinarith⟩
        · exact ⟨a, by nlinarith⟩
        · linarith
  have hn0 : 0 < n := by linarith
  have conc : ∀ v u : ℝ, 0 < v → (0 < u ∧ (ω + n) * v < (n + 1) * u) ∨ (u < 0 ∧ (ω - n) * v < n * -u) → u ≠ 0 ∧ rho n ω (0 < v * u) * v < |u| := by
    rintro v u hv (⟨a, b⟩ | ⟨a, b⟩)
    · refine ⟨a.ne', ?_⟩
      rw [rho, ite_eq_left (mul_pos hv a), abs_of_pos a, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
    · refine ⟨a.ne, ?_⟩
      rw [rho, ite_eq_right (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hv.le a.le)), abs_of_neg a, div_mul_eq_mul_div, div_lt_iff₀ hn0]; linarith
  rcases lt_or_gt_of_ne hv with hv | hv
  · have r := key (-h) (-l) (-v) (-u) (by linarith) (by linarith) (fun a b ab h1 h2 => by have := w (-b) (-a) (by linarith) ⟨by linarith [h1.2], by linarith [h1.1]⟩ ⟨by linarith [h2.2], by linarith [h2.1]⟩; linarith)
      (by rcases s with s | s <;> linarith [s.1, s.2]) (by
        rcases c with c | ⟨a, b, c⟩ | ⟨a, b, c⟩
        exacts [Or.inl ⟨by linarith [c.2], by linarith [c.1]⟩, Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩), Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)])
    have q := conc (-v) (-u) (by linarith) (r.imp id fun h => ⟨h.1, h.2.1⟩)
    rw [neg_mul_neg, abs_neg] at q
    refine ⟨neg_ne_zero.1 q.1, by rw [abs_of_neg hv]; exact q.2, fun hu => ?_⟩
    have hu : 0 < u := by by_contra hc; exact absurd (mul_nonneg_of_nonpos_of_nonpos hv.le (not_lt.1 hc)) (not_le.2 hu)
    rcases r with r | r
    · linarith [r.1]
    · rw [ite_eq_right (not_lt.2 hv.le), abs_of_neg hv]
      exact ⟨by rcases s with s | s <;> linarith [s.1, s.2], by linarith [r.2.2.2], by linarith [r.2.2.1]⟩
  · have s' : l ≤ -(ω * v) := by rcases s with s | s <;> linarith [s.1, s.2]
    have r := key l h v u hv lh w s' c
    have q := conc v u hv (r.imp id fun h => ⟨h.1, h.2.1⟩)
    rw [abs_of_pos hv]
    refine ⟨q.1, q.2, fun hu => ?_⟩
    rw [ite_eq_left hv]
    rcases r with r | r
    · exact absurd (mul_pos hv r.1) (not_lt.2 hu.le)
    · exact ⟨by linarith, r.2.2⟩

/-- the rules on all tiers, for the free species -/
structure Arch.ClosedOnV (A : Arch τ ε) (W : A.Free → ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (C : A.Free → Prop) : Prop where
  same : ∀ t, ∀ k k', C (.inr ⟨t, k⟩) → C (.inr ⟨t, k'⟩)
  m : ∀ t, lo t ≤ 0 → 0 ≤ hi t → ∀ k, C (.inr ⟨t, k⟩)
  e : ∀ t, ∀ i, ∀ e ∈ A.act t i, C e → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → ∀ k, C (.inr ⟨t, k⟩)
  s : ∀ t, ∀ i, ∀ e ∈ A.act t i, (∀ k, C (.inr ⟨t, k⟩)) → ((0 ≤ z e ∧ lo t ≤ -((W e + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W e + 1) * z e) ≤ hi t)) → C e

theorem closedOn_allV (W : A.Free → ℝ) (z : A.Free → ℝ) (lo hi : τ → ℝ) (hC : ∀ C, A.ClosedV W lo hi z C → ∀ l, C l) (C : A.Free → Prop) (H : A.ClosedOnV W lo hi z C) (f : A.Free) : C f := by
  have hw : ∀ e : A.Free, Sum.elim (fun e => C (.inl e)) (fun t => ∀ k, C (.inr ⟨t, k⟩)) (A.lw e) ↔ C e := by
    rintro (e | ⟨t, k⟩); exacts [Iff.rfl, ⟨fun h => h k, fun h k' => H.same t k k' h⟩]
  have := hC (Sum.elim (fun e => C (.inl e)) (fun t => ∀ k, C (.inr ⟨t, k⟩))) ⟨H.m, fun t i e he h1 h2 => H.e t i e he ((hw e).1 h1) h2, fun t i e he h1 h2 => (hw e).2 (H.s t i e he h1 h2)⟩
  exact (hw f).1 (this _)

/-- **the reason of an enzyme** -/
theorem reason [Fintype τ] {e p : τ → A.Free} (E : A.Edges e p) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (hn : ∀ t i, ∀ f ∈ A.act t i, (A.n t : ℝ) ≤ W f + 1) (z : A.Free → ℝ) (lo hi : τ → ℝ)
    (lh : ∀ t, lo t ≤ hi t) (w : ∀ t, ∀ a b : ℝ, a < b → (a ≤ z (e t) ∧ z (e t) ≤ b) → (a ≤ z (p t) ∧ z (p t) ≤ b) → hi t - lo t < A.n t * (b - a))
    (hC : ∀ C, A.ClosedOnV W lo hi z C → ∀ f, C f) (v : A.Free) (hv : ∃ t, v = e t ∨ v = p t) (h0 : z v ≠ 0) :
    ∃ t u, (v = e t ∧ u = p t ∨ v = p t ∧ u = e t) ∧ z u ≠ 0 ∧ rho (A.n t) (W v + 1) (0 < z v * z u) * |z v| < |z u| ∧
      (z v * z u < 0 → (W v + 1) * |z v| ≤ (if 0 < z v then -lo t else hi t) ∧ lo t ≤ 0 ∧ 0 ≤ hi t) := by
  by_contra hno
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have notier : ∀ t k, v ≠ .inr ⟨t, k⟩ := by
    rintro t k rfl; obtain ⟨s, h | h⟩ := hv
    exacts [(E.out s t).1 (h ▸ rfl), (E.out s t).2 (h ▸ rfl)]
  -- no tier that is explained without v explains v
  have bad : ∀ t, ∀ u, (v = e t ∧ u = p t ∨ v = p t ∧ u = e t) → ((lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (z u)) → ¬ Sr (W v + 1) (lo t) (hi t) (z v) := fun t u h c s =>
    hno ⟨t, u, h, edge_num (W v + 1) (A.n t) (lo t) (hi t) (z v) (z u) (hN t) (hn t ⟨0, A.hn t⟩ v (by rw [E.of_act h]; exact mem_insert_self _ _)) (by linarith [hW v]) h0 (lh t) (fun a b ab h1 h2 => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [w t a b ab h1 h2, w t a b ab h2 h1]) s c⟩
  refine hC (fun f => f ≠ v ∧ ∀ t k, f = .inr ⟨t, k⟩ → ∀ u, (v = e t ∧ u = p t ∨ v = p t ∧ u = e t) → (lo t ≤ 0 ∧ 0 ≤ hi t) ∨ Er (lo t) (hi t) (z u)) ⟨fun t k k' h => ?_, fun t h1 h2 k => ?_, fun t i f hf h h' k => ?_,
    fun t i f hf h h' => ?_⟩ v |>.1 rfl
  · exact ⟨(notier t k').symm, fun t' k2 h2 => by cases h2; exact h.2 t k rfl⟩
  · exact ⟨(notier t k).symm, fun t' k2 h2 => by cases h2; exact fun _ _ => Or.inl ⟨h1, h2⟩⟩
  · refine ⟨(notier t k).symm, fun t' k2 h2 => ?_⟩
    cases h2
    intro u hu
    rw [E.of_act hu, mem_insert, mem_singleton] at hf
    obtain rfl := hf.resolve_left h.1
    exact Or.inr h'
  · have ft : ∀ s k, f ≠ .inr ⟨s, k⟩ := by
      rintro s k rfl; rw [E.act, mem_insert, mem_singleton] at hf
      rcases hf with h | h; exacts [(E.out t s).1 (h ▸ rfl), (E.out t s).2 (h ▸ rfl)]
    refine ⟨?_, fun s k h => absurd h (ft s k)⟩
    rintro rfl
    rw [E.act, mem_insert, mem_singleton] at hf
    rcases hf with r | r
    · exact bad t (p t) (Or.inl ⟨r, rfl⟩) ((h 0).2 t 0 rfl _ (Or.inl ⟨r, rfl⟩)) h'
    · exact bad t (e t) (Or.inr ⟨r, rfl⟩) ((h 0).2 t 0 rfl _ (Or.inr ⟨r, rfl⟩)) h'

theorem rho_pos {n ω : ℝ} (hn : 1 ≤ n) (hω : n ≤ ω) (s : Prop) [Decidable s] : 0 ≤ rho n ω s := by
  unfold rho; split_ifs; exacts [div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)]

theorem rho_same {n ω : ℝ} (hn : 1 ≤ n) (hω : 1 ≤ ω) (s : Prop) [Decidable s] (h : s) : 1 ≤ rho n ω s := by
  rw [rho, ite_eq_left h, le_div_iff₀ (by linarith)]; linarith

/-- the number of sign changes around a circuit is even -/
theorem sign_parity (a : ℕ → ℝ) (k : ℕ) (hk : a k = a 0) (h0 : ∀ i, a i ≠ 0) : ((range k).filter fun i => 0 < a i * a (i + 1)).card % 2 = k % 2 := by
  have key : ∀ m, (0 < a 0 * a m ↔ ((range m).filter fun i => ¬ 0 < a i * a (i + 1)).card % 2 = 0) := by
    intro m
    induction m with
    | zero => simpa using mul_self_pos.2 (h0 0)
    | succ m ih =>
      rw [range_add_one, filter_insert]
      have sq := mul_self_pos.2 (h0 m)
      have e : a 0 * a (m + 1) * (a m * a m) = (a 0 * a m) * (a m * a (m + 1)) := by ring
      by_cases h : 0 < a m * a (m + 1)
      · rw [ite_eq_right (not_not.2 h), ← ih]
        constructor
        · intro h'; have := mul_pos h' sq; rw [e] at this; exact pos_of_mul_pos_left this h.le
        · intro h'; have := mul_pos h' h; rw [← e] at this; exact pos_of_mul_pos_left this sq.le
      · rw [ite_eq_left h, card_insert_of_notMem (by simp)]
        have h2 : a m * a (m + 1) < 0 := lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero (h0 _) (h0 _))
        have i2 : (0 < a 0 * a (m + 1)) ↔ ¬ 0 < a 0 * a m := by
          constructor
          · intro h' hc; have := mul_pos h' sq; rw [e] at this; linarith [mul_neg_of_pos_of_neg hc h2]
          · intro h'; have h3 : a 0 * a m < 0 := lt_of_le_of_ne (not_lt.1 h') (mul_ne_zero (h0 _) (h0 _))
            have := mul_pos_of_neg_of_neg h3 h2; rw [← e] at this; exact pos_of_mul_pos_left this sq.le
        rw [i2, ih]; omega
  have := (key k).1 (by rw [hk]; exact mul_self_pos.2 (h0 0))
  have c := card_filter_add_card_filter_not (s := range k) (fun i => 0 < a i * a (i + 1))
  rw [card_range] at c; omega

/-- a chain of strict inequalities around a circuit -/
theorem chain_lt (a r : ℕ → ℝ) (k : ℕ) (hk : 0 < k) (last : a k = a 0) (ha : ∀ i, 0 < a i) (hr : ∀ i < k, 0 ≤ r i) (h : ∀ i < k, r i * a i < a (i + 1)) : ∏ i ∈ range k, r i < 1 := by
  have key : ∀ m ≤ k, 0 < m → (∏ i ∈ range m, r i) * a 0 < a m := by
    intro m
    induction m with
    | zero => exact fun _ h => absurd h (lt_irrefl _)
    | succ m ih =>
      intro hm _
      rw [prod_range_succ]
      have h2 := h m (by omega); have h3 := hr m (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simpa using h2
      · have := mul_le_mul_of_nonneg_left (ih (by omega) h0).le h3; nlinarith
  have := key k le_rfl hk
  rw [last] at this
  by_contra hc; nlinarith [ha 0]

theorem one_le_prod_real {ι : Type} (I : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ I, 1 ≤ f i) : 1 ≤ ∏ i ∈ I, f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **the certificate**: every circuit has all its products ≥ 1 -/
theorem good_safe [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (hG : A.Good W) : A.SafeAt W := by
  classical
  obtain ⟨hn, hr⟩ := hG
  refine safe_ofV W hW fun z lo hi hK hlh hatt hC0 => ?_
  have hC := closedOn_allV W z lo hi hC0
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have lh : ∀ t, lo t ≤ hi t := fun t => (hlh t 0).1.trans (hlh t 0).2
  have w : ∀ t, ∀ a b : ℝ, a < b → (a ≤ z (e t) ∧ z (e t) ≤ b) → (a ≤ z (p t) ∧ z (p t) ≤ b) → hi t - lo t < A.n t * (b - a) := fun t a b ab h1 h2 => by
    obtain ⟨k, k', e1, e2⟩ := hatt t
    rw [e1, e2]
    exact tier_lt z t a b ab (fun i => hK t i a b ab (fun f hf => by rw [E.act] at hf; rcases mem_insert.1 hf with rfl | hf; exacts [h1, mem_singleton.1 hf ▸ h2])) k k'
  -- the enzymes are 0
  have ez : ∀ v, (∃ t, v = e t ∨ v = p t) → z v = 0 := by
    intro v0 hv0
    by_contra h0
    let V := {v : A.Free // (∃ t, v = e t ∨ v = p t) ∧ z v ≠ 0}
    have R : ∀ v : V, ∃ t, ∃ u : V, (v.1 = e t ∧ u.1 = p t ∨ v.1 = p t ∧ u.1 = e t) ∧ rho (A.n t) (W v.1 + 1) (0 < z v.1 * z u.1) * |z v.1| < |z u.1| ∧
        (z v.1 * z u.1 < 0 → (W v.1 + 1) * |z v.1| ≤ (if 0 < z v.1 then -lo t else hi t) ∧ lo t ≤ 0 ∧ 0 ≤ hi t) := fun v => by
      obtain ⟨t, u, h, h1, h2⟩ := reason E W hW hn z lo hi lh w hC v.1 v.2.1 v.2.2
      exact ⟨t, ⟨u, ⟨t, by rcases h with h | h; exacts [Or.inr h.2, Or.inl h.2]⟩, h1⟩, h, h2⟩
    choose T f hf using R
    -- the way closes
    obtain ⟨i, j, hij, hh⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] ⟨v0, hv0, h0⟩)
    obtain ⟨x, hx⟩ : ∃ x, x ∈ periodicPts f := by
      wlog hl : i < j generalizing i j
      · exact this j i hij.symm hh.symm (by omega)
      refine ⟨f^[i] ⟨v0, hv0, h0⟩, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
      show f^[j - i] _ = _
      rw [← iterate_add_apply, Nat.sub_add_cancel hl.le]; exact hh.symm
    have k0 := minimalPeriod_pos_of_mem_periodicPts hx
    set k := minimalPeriod f x with ek
    let c : ℕ → V := fun m => f^[m] x
    have cs : ∀ m, c (m + 1) = f (c m) := fun m => iterate_succ_apply' f m x
    have ck : c k = c 0 := iterate_minimalPeriod
    have ci : ∀ i < k, ∀ j < k, c i = c j → i = j := fun i hi j hj h => iterate_injOn_Iio_minimalPeriod hi hj h
    have nef : ∀ v, v ≠ f v := fun v hv => by
      rcases (hf v).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← hv] at b
      exacts [E.ne _ (a.symm.trans b), E.ne _ (b.symm.trans a)]
    have k2 : 2 ≤ k := by
      by_contra h
      have k1 : k = 1 := by omega
      rw [k1] at ck; exact nef (c 0) (ck.symm.trans (cs 0))
    have act : ∀ m j, A.act (T (c m)) j = {(c m).1, (c (m + 1)).1} := fun m j => by rw [cs]; exact E.of_act (hf (c m)).1 j
    have cn : ∀ m, c m ≠ c (m + 1) := fun m => by rw [cs]; exact nef _
    have ht : ∀ i < k, ∀ j < k, T (c i) = T (c j) → i = j := by
      intro i hik j hj h
      by_contra hne
      have q : ∀ (s s' : τ), s = s' → ∀ x, x ∈ A.act s ⟨0, A.hn s⟩ → x ∈ A.act s' ⟨0, A.hn s'⟩ := by rintro s _ rfl x hx; exact hx
      have ei : (c i).1 = (c (j + 1)).1 := by
        have := q _ _ h (c i).1 (by rw [act i]; simp)
        rw [act j, mem_insert, mem_singleton] at this
        exact this.resolve_left (fun h => hne (ci i hik j hj (Subtype.ext h)))
      have ej : (c j).1 = (c (i + 1)).1 := by
        have := q _ _ h.symm (c j).1 (by rw [act j]; simp)
        rw [act i, mem_insert, mem_singleton] at this
        exact this.resolve_left (fun h => hne (ci j hj i hik (Subtype.ext h)).symm)
      have wd : ∀ a b : ℝ, a < b → (a ≤ z (c i).1 ∧ z (c i).1 ≤ b) → (a ≤ z (c j).1 ∧ z (c j).1 ≤ b) → hi (T (c i)) - lo (T (c i)) < A.n (T (c i)) * (b - a) := fun a b ab h1 h2 => by
        rcases (hf (c i)).1 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [← cs, ← ej] at y <;> rw [x] at h1 <;> rw [y] at h2
        exacts [w _ a b ab h1 h2, w _ a b ab h2 h1]
      -- one tier explains both of its enzymes
      have ri := (hf (c i)).2; have rj := (hf (c j)).2
      rw [← cs, ← ej] at ri; rw [← cs, ← ei, ← h] at rj
      have a0 := abs_pos.2 (c i).2.2; have b0 := abs_pos.2 (c j).2.2
      by_cases s : 0 < z (c i).1 * z (c j).1
      · have q1 := rho_same (hN (T (c i))) (show (1 : ℝ) ≤ W (c i).1 + 1 by linarith [hW (c i).1]) _ s
        have q2 := rho_same (hN (T (c i))) (show (1 : ℝ) ≤ W (c j).1 + 1 by linarith [hW (c j).1]) (0 < z (c j).1 * z (c i).1) (by rwa [mul_comm])
        nlinarith [ri.1, rj.1]
      · have s : z (c i).1 * z (c j).1 < 0 := lt_of_le_of_ne (not_lt.1 s) (mul_ne_zero (c i).2.2 (c j).2.2)
        have r1 := (ri.2 s).1; have r2 := (rj.2 (by rwa [mul_comm])).1
        have hω := hn (T (c i)) ⟨0, A.hn _⟩ (c i).1 (by rw [act i]; simp)
        have hω2 := hn (T (c i)) ⟨0, A.hn _⟩ (c j).1 (by rw [act i, ej]; simp)
        rcases lt_or_gt_of_ne (c i).2.2 with a | a
        · have b : 0 < z (c j).1 := by by_contra hc; exact absurd (mul_nonneg_of_nonpos_of_nonpos a.le (not_lt.1 hc)) (not_le.2 s)
          rw [ite_eq_right (not_lt.2 a.le), abs_of_neg a] at r1; rw [ite_eq_left b, abs_of_pos b] at r2
          have := wd (z (c i).1) (z (c j).1) (by linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          nlinarith
        · have b : z (c j).1 < 0 := by by_contra hc; exact absurd (mul_nonneg a.le (not_lt.1 hc)) (not_le.2 s)
          rw [ite_eq_left a, abs_of_pos a] at r1; rw [ite_eq_right (not_lt.2 b.le), abs_of_neg b] at r2
          have := wd (z (c j).1) (z (c i).1) (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
          nlinarith
    -- the circuit and its product
    have rp : ∀ m, 0 ≤ rho (A.n (T (c m))) (W (c m).1 + 1) (0 < z (c m).1 * z (c (m + 1)).1) := fun m => rho_pos (hN _) (hn _ ⟨0, A.hn _⟩ _ (by rw [act m]; simp)) _
    have lt1 := chain_lt (fun m => |z (c m).1|) _ k k0 (by simp only [ck]) (fun m => abs_pos.2 (c m).2.2) (fun m _ => rp m) (fun m _ => by have := (hf (c m)).2.1; rw [← cs] at this; exact this)
    have e : ringProdAt A k (fun m => (c m).1) (fun m => T (c m)) ((range k).filter fun m => 0 < z (c m).1 * z (c (m + 1)).1) W = ∏ m ∈ range k, rho (A.n (T (c m))) (W (c m).1 + 1) (0 < z (c m).1 * z (c (m + 1)).1) :=
      prod_congr rfl fun m hm => by simp only [rho, mem_filter, hm, true_and]
    by_cases hS : ((range k).filter fun m => 0 < z (c m).1 * z (c (m + 1)).1) = range k
    · -- all signs are equal
      have all : ∀ m ∈ range k, 0 < z (c m).1 * z (c (m + 1)).1 := fun m hm => by rw [← hS] at hm; exact (mem_filter.1 hm).2
      exact absurd (one_le_prod_real _ _ fun m hm => rho_same (hN (T (c m))) (show (1 : ℝ) ≤ W (c m).1 + 1 by linarith [hW (c m).1]) _ (all m hm)) (not_le.2 lt1)
    · have P := hr k (fun m => (c m).1) (fun m => T (c m)) ⟨k2, fun i _ j => act i j, congrArg _ ck, ht, fun i hi j hj h => ci i hi j hj (Subtype.ext h)⟩
        ((range k).filter fun m => 0 < z (c m).1 * z (c (m + 1)).1) (filter_subset _ _) (sign_parity (fun m => z (c m).1) k (by rw [ck]) (fun m => (c m).2.2)) hS
      rw [e] at P; exact absurd P (not_le.2 lt1)
  -- so every tier is constant, and it has both signs
  have cst : ∀ t, hi t ≤ lo t := fun t => by
    by_contra hc; push Not at hc
    have h0 : (0 : ℝ) < A.n t := by linarith [hN t]
    have q : 0 < (hi t - lo t) / A.n t := div_pos (by linarith) h0
    have := w t 0 ((hi t - lo t) / A.n t) q (by rw [ez _ ⟨t, Or.inl rfl⟩]; exact ⟨le_rfl, q.le⟩) (by rw [ez _ ⟨t, Or.inr rfl⟩]; exact ⟨le_rfl, q.le⟩)
    rw [sub_zero, mul_div_cancel₀ _ h0.ne'] at this; exact lt_irrefl _ this
  have mix : ∀ t, lo t ≤ 0 ∧ 0 ≤ hi t := fun t => by
    by_contra hc
    refine hC (fun f => ∀ k, f ≠ .inr ⟨t, k⟩) ⟨fun s k k' h k2 h2 => ?_, fun s h1 h2 k k2 h => ?_, fun s i f hf h h' k k2 h2 => ?_, fun s i f hf h h' k h2 => ?_⟩ (.inr ⟨t, 0⟩) 0 rfl
    · cases h2; exact h k rfl
    · cases h; exact hc ⟨h1, h2⟩
    · have : z f = 0 := ez f ⟨s, by rw [E.act] at hf; simpa using hf⟩
      rw [this] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
    · rw [E.act, mem_insert, mem_singleton] at hf; subst h2
      rcases hf with h | h; exacts [(E.out s t).1 (h ▸ rfl), (E.out s t).2 (h ▸ rfl)]
  rintro (f | ⟨t, k⟩)
  · obtain ⟨t, i, hf⟩ := A.hext f
    exact ez _ ⟨t, by rw [E.act] at hf; simpa using hf⟩
  · have a := hlh t k; have b := mix t; have c := cst t
    exact le_antisymm (by linarith) (by linarith)

theorem rho_cont (n : ℝ) (s : Prop) [Decidable s] : Continuous fun ω => rho n ω s := by
  unfold rho; split_ifs <;> fun_prop

/-- beyond ω = 2 n every factor is ≥ 1 -/
theorem good_any (N : ℕ) (hN : ∀ t, A.n t ≤ N) (N1 : 1 ≤ N) : A.Good (fun _ => 2 * N - 1) := by
  have h1 : ∀ t, (1 : ℝ) ≤ A.n t := fun t => by exact_mod_cast A.hn t
  have h2 : ∀ t, (A.n t : ℝ) ≤ N := fun t => by exact_mod_cast hN t
  have h3 : (1 : ℝ) ≤ N := by exact_mod_cast N1
  refine ⟨fun t _ _ _ => by linarith [h2 t], fun k c t _ S _ _ _ => one_le_prod_real _ _ fun i _ => ?_⟩
  have a := h1 (t i); have b := h2 (t i)
  unfold rho; split_ifs <;> rw [le_div_iff₀ (by linarith)] <;> linarith

/-! ### the witness -/

/-- the values l, h of the ends of a tier that explains x, when y is its other enzyme -/
theorem edge_pick (ω ω' n x : ℝ) (s : Prop) [Decidable s] (hn : 1 ≤ n) (hω : n ≤ ω') (h1 : 1 < ω) (h2 : ω < ω') (hx : x ≠ 0) :
    ∃ l h, |h - l| < n * |x - rho n ω' s * (if s then 1 else -1) * x| ∧ (l + ω * x) * x < 0 ∧ (s → (h + rho n ω' s * (if s then 1 else -1) * x) * h < 0) ∧ (¬ s → l * h < 0) := by
  have key : ∀ x : ℝ, 0 < x → ∃ l h, |h - l| < n * |x - rho n ω' s * (if s then 1 else -1) * x| ∧ (l + ω * x) * x < 0 ∧ (s → (h + rho n ω' s * (if s then 1 else -1) * x) * h < 0) ∧ (¬ s → l * h < 0) := by
    intro x hx
    have gap : 0 < (ω' - ω) * x := mul_pos (by linarith) hx
    have wx : x < ω * x := by nlinarith
    by_cases hs : s
    · simp only [rho, ite_eq_left hs, mul_one]
      set b := (ω' + n) / (n + 1) * x with hb
      have eb : (n + 1) * b = (ω' + n) * x := by rw [hb]; field_simp
      have xb : x < b := by nlinarith
      obtain ⟨δ, d0, d1⟩ := exists_between (lt_min (half_pos gap) (hx.trans xb))
      have d2 := d1.trans_le (min_le_left _ _); have d3 := d1.trans_le (min_le_right _ _)
      refine ⟨-(ω * x + δ), -(b - δ), ?_, by nlinarith, fun _ => by nlinarith, fun h => absurd hs h⟩
      rw [abs_sub_comm x b, abs_of_pos (sub_pos.2 xb), abs_lt]
      constructor <;> nlinarith
    · simp only [rho, ite_eq_right hs]
      have eb : n * ((ω' - n) / n * x) = (ω' - n) * x := by field_simp
      have b0 : 0 ≤ (ω' - n) / n * x := mul_nonneg (div_nonneg (by linarith) (by linarith)) hx.le
      set b := (ω' - n) / n * x with hb
      rw [show x - (ω' - n) / n * -1 * x = x + b by rw [hb]; ring]
      refine ⟨-(ω * x + (ω' - ω) * x / 4), (ω' - ω) * x / 4, ?_, by nlinarith, fun h => absurd h hs, fun _ => by nlinarith⟩
      rw [abs_of_pos (show 0 < x + b by linarith), abs_of_pos (by linarith)]; nlinarith
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨l, m, a, b, c, d⟩ := key (-x) (by linarith)
    refine ⟨-l, -m, ?_, by linarith, fun hs => by linarith [c hs], fun hs => by linarith [d hs]⟩
    rw [show -m - -l = -(m - l) by ring, abs_neg, show x - rho n ω' s * (if s then 1 else -1) * x = -(-x - rho n ω' s * (if s then 1 else -1) * -x) by ring, abs_neg]; exact a
  · exact key x h

/-- **the witness of a circuit** below the root of "product = 1" -/
theorem ring_wit [Fintype τ] {e p : τ → A.Free} (E : A.Edges e p) {k : ℕ} {c : ℕ → A.Free} {t : ℕ → τ} (R : A.Ring k c t) (S : Finset ℕ) (hS : S ⊆ range k) (hpar : S.card % 2 = k % 2) (hne : S ≠ range k)
    (W Ws : A.Free → ℝ) (hW : ∀ f, 0 < W f) (hlt : ∀ f, W f < Ws f) (hn : ∀ i < k, (A.n (t i) : ℝ) ≤ Ws (c i) + 1) (hP : ringProdAt A k c t S Ws = 1) : ∃ T z d, WitV A W T z d := by
  classical
  have k0 : 0 < k := by have := R.two; omega
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  let q : ℕ → ℝ := fun i => rho (A.n (t i)) (Ws (c i) + 1) (i ∈ S) * (if i ∈ S then 1 else -1)
  let v : ℕ → ℝ := fun i => ∏ j ∈ range i, q j
  have vs : ∀ i, v (i + 1) = q i * v i := fun i => by simp only [v, prod_range_succ]; ring
  have v0 : v 0 = 1 := rfl
  have vk : v k = v 0 := by
    rw [v0]
    simp only [v, q, prod_mul_distrib]
    rw [show ∏ i ∈ range k, rho (A.n (t i)) (Ws (c i) + 1) (i ∈ S) = 1 from hP, one_mul, prod_ite, prod_const_one, one_mul, prod_const]
    refine Even.neg_one_pow ?_
    have a := card_filter_add_card_filter_not (s := range k) (fun i => i ∈ S)
    rw [card_range, show (range k).filter (fun i => i ∈ S) = S by ext i; simpa using fun h => mem_range.1 (hS h)] at a
    rw [Nat.even_iff]; omega
  have rne : ∀ i < k, rho (A.n (t i)) (Ws (c i) + 1) (i ∈ S) ≠ 0 := fun i hi h => by
    have : ringProdAt A k c t S Ws = 0 := prod_eq_zero (mem_range.2 hi) h
    rw [hP] at this; exact one_ne_zero this
  have vne : ∀ i ≤ k, v i ≠ 0 := fun i hi => prod_ne_zero_iff.2 fun j hj => mul_ne_zero (rne j (by have := mem_range.1 hj; omega)) (by split_ifs <;> norm_num)
  have pick : ∀ i, ∃ l h, i < k → |h - l| < A.n (t i) * |v i - v (i + 1)| ∧ (l + (W (c i) + 1) * v i) * v i < 0 ∧ (i ∈ S → (h + v (i + 1)) * h < 0) ∧ (i ∉ S → l * h < 0) := fun i => by
    by_cases hi : i < k
    · obtain ⟨l, h, a⟩ := edge_pick (W (c i) + 1) (Ws (c i) + 1) (A.n (t i)) (v i) (i ∈ S) (hN _) (hn i hi) (by linarith [hW (c i)]) (by linarith [hlt (c i)]) (vne i hi.le)
      exact ⟨l, h, fun _ => by rw [vs]; exact a⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose l h hlh using pick
  have ce : ∀ i < k, ∃ s, c i = e s ∨ c i = p s := fun i hi => ⟨t i, by
    have : c i ∈ A.act (t i) ⟨0, A.hn _⟩ := by rw [R.act i hi]; simp
    rw [E.act] at this; simpa using this⟩
  have cout : ∀ i < k, ∀ s, A.lw (c i) ≠ .inr s := fun i hi s => by
    obtain ⟨s', h | h⟩ := ce i hi <;> rw [h]
    exacts [(E.out s' s).1, (E.out s' s).2]
  obtain ⟨z, zs, zx, zo⟩ := lines (A := A) (T := k) (fun i => t i) (fun i j h => Fin.ext (R.injt i i.2 j j.2 h)) (fun i : Fin k => c i)
    (fun i j h => Fin.ext (R.injc i i.2 j j.2 (E.inj _ _ (ce i i.2) (ce j j.2) h))) (fun i j => cout i i.2 _) (fun i => v i) l h
  have zc : ∀ i ≤ k, z (c i) = v i := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact zx ⟨i, hi⟩
    · rw [R.last, vk]; exact zx ⟨0, k0⟩
  have zt : ∀ i < k, ∀ j, z (.inr ⟨t i, j⟩) = l i + j * ((h i - l i) / A.n (t i)) := fun i hi j => zs ⟨i, hi⟩ j
  have zl : ∀ i < k, z (.inr ⟨t i, 0⟩) = l i := fun i hi => by rw [zt i hi]; simp
  have zh : ∀ i < k, z (.inr ⟨t i, Fin.last _⟩) = h i := fun i hi => by
    have := hN (t i); rw [zt i hi, Fin.val_last]; field_simp; ring
  have cc : ∀ i < k, c i ≠ c (i + 1) := fun i hi h => by
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with h2 | h2
    · have := R.injc i hi (i + 1) h2 h; omega
    · rw [show i + 1 = k from h2, R.last] at h; have := R.injc i hi 0 k0 h; have := R.two; omega
  let T := (range k).image t
  have tT : ∀ i < k, t i ∈ T := fun i hi => mem_image_of_mem _ (mem_range.2 hi)
  have Tt : ∀ s ∈ T, ∃ i < k, t i = s := fun s hs => by obtain ⟨i, hi, h⟩ := mem_image.1 hs; exact ⟨i, mem_range.1 hi, h⟩
  have a1 : ∀ i < k, ∀ j, c i ∈ A.act (t i) j := fun i hi j => by rw [R.act i hi]; simp
  have a2 : ∀ i < k, ∀ j, c (i + 1) ∈ A.act (t i) j := fun i hi j => by rw [R.act i hi]; simp
  refine ⟨T, z, fun s f => ∃ i < k, i ∈ S ∧ s = t i ∧ f = c (i + 1), ⟨⟨_, tT 0 k0⟩, fun s hs j => ?_, fun s hs k1 k2 => zo s (fun i hi => hs (hi ▸ tT i i.2)) k1 k2, fun C hC => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Tt s hs
    have n0 : (0 : ℝ) < A.n (t i) := by linarith [hN (t i)]
    have st : |z (.inr ⟨t i, j.succ⟩) - z (.inr ⟨t i, j.castSucc⟩)| < |z (c i) - z (c (i + 1))| := by
      rw [zc i hi.le, zc (i + 1) hi, zt i hi, zt i hi, show l i + ((j.succ : Fin _) : ℕ) * ((h i - l i) / A.n (t i)) - (l i + ((j.castSucc : Fin _) : ℕ) * ((h i - l i) / A.n (t i))) = (h i - l i) / A.n (t i) by
        simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring, abs_div, abs_of_pos n0, div_lt_iff₀ n0, mul_comm]
      exact (hlh i hi).1
    rcases le_total (z (c (i + 1))) (z (c i)) with g | g
    · exact Or.inr ⟨c i, a1 i hi j, c (i + 1), a2 i hi j, by rwa [abs_of_nonneg (sub_nonneg.2 g)] at st⟩
    · exact Or.inr ⟨c (i + 1), a2 i hi j, c i, a1 i hi j, by rwa [abs_of_nonpos (sub_nonpos.2 g), neg_sub] at st⟩
  · have L1 : ∀ i < k, Laws A T (.inr (t i)) := fun i hi => Or.inl ⟨_, tT i hi, rfl⟩
    have L2 : ∀ i < k, Laws A T (A.lw (c i)) := fun i hi => Or.inr ⟨_, tT i hi, ⟨0, A.hn _⟩, _, a1 i hi _, rfl⟩
    have L3 : ∀ i < k, Laws A T (A.lw (c (i + 1))) := fun i hi => Or.inr ⟨_, tT i hi, ⟨0, A.hn _⟩, _, a2 i hi _, rfl⟩
    -- a tier explains its first enzyme
    have s1 : ∀ i < k, C (.inr (t i)) → C (A.lw (c i)) := fun i hi h0 => by
      refine hC.s (t i) ⟨0, A.hn _⟩ 0 (c i) (a1 i hi _) (Or.inl rfl) ?_ (L1 i hi) (L2 i hi) h0 (by rw [zl i hi, zc i hi.le]; exact (hlh i hi).2.1)
      rintro ⟨j, hj, _, h1, h2⟩
      obtain rfl := R.injt i hi j hj h1; exact cc i hi h2
    -- it has both signs, or its second enzyme explains it
    have s2 : ∀ i < k, i ∉ S → C (.inr (t i)) := fun i hi hi' => hC.m (t i) 0 (Fin.last _) (L1 i hi) (by rw [zl i hi, zh i hi]; exact (hlh i hi).2.2.2 hi')
    have s3 : ∀ i < k, C (A.lw (c (i + 1))) → C (.inr (t i)) := fun i hi h0 => by
      by_cases hi' : i ∈ S
      · exact hC.e (t i) ⟨A.n (t i) - 1, by have := A.hn (t i); omega⟩ (Fin.last _) (Fin.last _) (c (i + 1)) (a2 i hi _) (Or.inr (by have := A.hn (t i); ext; simp; omega)) ⟨i, hi, hi', rfl, rfl⟩ (L1 i hi) (L3 i hi) h0
          (by rw [zh i hi, zc (i + 1) hi]; exact (hlh i hi).2.2.1 hi')
      · exact s2 i hi hi'
    have down : ∀ m i, i + m ≤ k → C (A.lw (c (i + m))) → C (A.lw (c i)) := by
      intro m
      induction m with
      | zero => exact fun _ _ h => h
      | succ m ih => exact fun i hi h => ih i (by omega) (s1 _ (by omega) (s3 (i + m) (by omega) h))
    obtain ⟨i0, h0, h0'⟩ : ∃ i < k, i ∉ S := by
      by_contra hc; push Not at hc
      exact hne (Subset.antisymm hS fun i hi => hc i (mem_range.1 hi))
    have c0 : C (A.lw (c k)) := by rw [R.last]; exact down i0 0 (by omega) (by rw [Nat.zero_add]; exact s1 i0 h0 (s2 i0 h0 h0'))
    have call : ∀ i ≤ k, C (A.lw (c i)) := fun i hi => down (k - i) i (by omega) (by rwa [Nat.add_sub_cancel' hi])
    rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, j, f, hf, rfl⟩) <;> obtain ⟨i, hi, rfl⟩ := Tt s hs
    · exact s3 i hi (call _ hi)
    · rw [R.act i hi, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl; exacts [call i hi.le, call _ hi]

/-- **the witness of one tier** that is too large for one of its enzymes -/
theorem tier_witV [Fintype τ] (t : τ) (e p : A.Free) (ha : ∀ i, A.act t i = {e, p}) (hl : A.lw e ≠ A.lw p) (h1 : A.lw e ≠ .inr t) (h2 : A.lw p ≠ .inr t) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f)
    (hlt : W e + 1 < A.n t) : ∃ T z d, WitV A W T z d := by
  classical
  have n0 : (0 : ℝ) < A.n t := by linarith [hW e]
  have wp : 0 < W p + 1 := by linarith [hW p]
  set g : ℝ := A.n t - (W e + 1) with hg
  have g0 : 0 < g := by linarith
  set b : ℝ := g / (4 * (W p + 1)) with hb
  have b0 : 0 < b := by positivity
  have eb : (W p + 1) * b = g / 4 := by rw [hb]; field_simp
  obtain ⟨z, zs, zx, zo⟩ := lines (A := A) (T := 1) (fun _ => t) (fun _ _ _ => Subsingleton.elim _ _) (two e p) (two_xi hl) (fun j _ => two_out h1 h2 j) (fun j => if j = 0 then 1 else -b) (fun _ => -(W e + 1 + g / 8)) (fun _ => g / 2)
  have ze : z e = 1 := by simpa [two] using zx 0
  have zp : z p = -b := by simpa [two] using zx 1
  have zt : ∀ j : Fin (A.n t + 1), z (.inr ⟨t, j⟩) = -(W e + 1 + g / 8) + j * ((g / 2 - -(W e + 1 + g / 8)) / A.n t) := fun j => zs 0 j
  have z0 : z (.inr ⟨t, 0⟩) = -(W e + 1 + g / 8) := by rw [zt]; simp
  have zl : z (.inr ⟨t, Fin.last _⟩) = g / 2 := by rw [zt, Fin.val_last]; field_simp; ring
  refine ⟨{t}, z, fun _ _ => False, ⟨⟨t, mem_singleton_self t⟩, fun s hs j => ?_, fun s hs k1 k2 => zo s (fun _ h => hs (h ▸ mem_singleton_self _)) k1 k2, fun C hC => ?_⟩⟩
  · obtain rfl := mem_singleton.1 hs
    refine Or.inr ⟨e, by rw [ha]; simp, p, by rw [ha]; simp, ?_⟩
    rw [ze, zp, zt, zt, show ∀ a c : ℝ, a + ((j.succ : Fin _) : ℕ) * c - (a + ((j.castSucc : Fin _) : ℕ) * c) = c by intro a c; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring,
      abs_of_pos (div_pos (by linarith [hW e]) n0), div_lt_iff₀ n0]
    have := mul_pos b0 n0; linarith
  · have ea : ∀ i, e ∈ A.act t i := fun i => by rw [ha]; simp
    have pa : ∀ i, p ∈ A.act t i := fun i => by rw [ha]; simp
    have L0 : Laws A {t} (.inr t) := Or.inl ⟨t, mem_singleton_self _, rfl⟩
    have Le : Laws A {t} (A.lw e) := Or.inr ⟨t, mem_singleton_self _, ⟨0, A.hn _⟩, e, ea _, rfl⟩
    have Lp : Laws A {t} (A.lw p) := Or.inr ⟨t, mem_singleton_self _, ⟨0, A.hn _⟩, p, pa _, rfl⟩
    have c0 : C (.inr t) := hC.m t 0 (Fin.last _) L0 (by rw [z0, zl]; have := hW e; nlinarith)
    have ce : C (A.lw e) := hC.s t ⟨0, A.hn _⟩ 0 e (ea _) (Or.inl rfl) id L0 Le c0 (by rw [z0, ze]; linarith)
    have cp : C (A.lw p) := hC.s t ⟨A.n t - 1, by have := A.hn t; omega⟩ (Fin.last _) p (pa _) (Or.inr (by have := A.hn t; ext; simp; omega)) id L0 Lp c0 (by
      rw [zl, zp, show (W p + 1) * -b = -(g / 4) by rw [mul_neg, eb], mul_neg, neg_lt_zero]; exact mul_pos (by linarith) b0)
    rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, i, f, hf, rfl⟩) <;> obtain rfl := mem_singleton.1 hs
    · exact c0
    · rw [ha, mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl; exacts [ce, cp]

/-- a product < 1 becomes 1 when all bounds W are raised by the same amount -/
theorem raise (k : ℕ) (c : ℕ → A.Free) (t : ℕ → τ) (S : Finset ℕ) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (h : ringProdAt A k c t S W < 1) (hS : S ⊆ range k) (hne : S ≠ range k)
    (hn : ∀ i < k, (A.n (t i) : ℝ) ≤ W (c i) + 1) : ∃ s, 0 < s ∧ ringProdAt A k c t S (fun f => W f + s) = 1 := by
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have cont : Continuous fun s : ℝ => ringProdAt A k c t S (fun f => W f + s) := by
    unfold ringProdAt; refine continuous_finsetProd _ fun i _ => ?_
    exact (rho_cont (A.n (t i)) (i ∈ S)).comp (by fun_prop)
  let N : ℝ := ∑ i ∈ range k, 2 * (A.n (t i) : ℝ)
  have big : 1 ≤ ringProdAt A k c t S (fun f => W f + N) := by
    refine one_le_prod_real _ _ fun i hi => ?_
    have a := single_le_sum (f := fun i => 2 * (A.n (t i) : ℝ)) (fun i _ => by positivity) hi
    have b := hW (c i); have c1 := hN (t i)
    have a : 2 * (A.n (t i) : ℝ) ≤ N := a
    unfold rho; split_ifs <;> rw [le_div_iff₀ (by linarith)] <;> linarith
  have N0 : 0 ≤ N := sum_nonneg fun i _ => by positivity
  obtain ⟨s, ⟨s0, _⟩, hs⟩ := intermediate_value_Icc N0 cont.continuousOn (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using h.le, big⟩)
  refine ⟨s, lt_of_le_of_ne s0 fun h0 => ?_, hs⟩
  subst h0; simp at hs; linarith

/-- **the safe loadings with a bound for each enzyme**: the conditions `Good` are exact -/
theorem loads_exact [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) :
    (A.Good W → A.SafeAt W) ∧ (A.Connected → ¬ A.Good W → ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ A.LoadAt x W ∧ (-1 : ℝ) ^ A.net.rank * er (A.net.jac k x) A.net.rank < 0 ∧
      ∃ μ : ℝ, 0 < μ ∧ ∃ v : A.Sp → ℝ, v ≠ 0 ∧ (A.net.jac k x).mulVec v = μ • v) := by
  refine ⟨good_safe E W hW, fun hA hG => ?_⟩
  have wit : ∃ T z d, WitV A W T z d := by
    by_cases h1 : ∀ t i, ∀ f ∈ A.act t i, (A.n t : ℝ) ≤ W f + 1
    · have h2 : ¬ ∀ k c t, A.Ring k c t → ∀ S ⊆ range k, S.card % 2 = k % 2 → S ≠ range k → 1 ≤ ringProdAt A k c t S W := fun h => hG ⟨h1, h⟩
      push Not at h2
      obtain ⟨k, c, t, R, S, hS, par, hne, hlt⟩ := h2
      have hn : ∀ i < k, (A.n (t i) : ℝ) ≤ W (c i) + 1 := fun i hi => h1 _ ⟨0, A.hn _⟩ _ (by rw [R.act i hi]; simp)
      obtain ⟨s, s0, hs⟩ := raise k c t S W hW hlt hS hne hn
      exact ring_wit E R S hS par hne W _ hW (fun f => by linarith) (fun i hi => by have := hn i hi; linarith) hs
    · push Not at h1
      obtain ⟨t, i, f, hf, hlt⟩ := h1
      have ne := fun h => E.ne t (E.inj _ _ ⟨t, Or.inl rfl⟩ ⟨t, Or.inr rfl⟩ h)
      rw [E.act, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact tier_witV t (e t) (p t) (E.act t) ne (E.out t t).1 (E.out t t).2 W hW hlt
      · exact tier_witV t (p t) (e t) (fun i => by rw [E.act, pair_comm]) (Ne.symm ne) (E.out t t).2 (E.out t t).1 W hW hlt
  obtain ⟨T, z, d, H⟩ := wit
  obtain ⟨z', d', h1, h2, h3⟩ := extendV hW hA H
  obtain ⟨N, N1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ ∀ t, A.n t ≤ N := ⟨univ.sup A.n + 1, by omega, fun t => (le_sup (f := A.n) (mem_univ t)).trans (by omega)⟩
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have safe : A.Safe (1 / (2 * N - 1)) := good_safe E (fun _ => 2 * N - 1) (fun _ => by linarith) (good_any N hN N1)
  obtain ⟨k, x, a, b, c⟩ := unsafe_ofV W hW z' h1 d' h2 h3 (2 * N - 1) (by linarith) safe
  refine ⟨k, x, a, fun f => ?_, c, ?_⟩
  · unfold loading Arch.cat
    rw [sum_image (fun a _ b _ h => by injection h), div_le_div_iff₀ (b.1 _) (hW f)]
    linarith [b.2 f]
  · rw [jac_eq] at c ⊢; exact unstable_of_neg A.net _ x c

/-- **the safe loading for any pattern of sharing** -/
theorem graph_exact [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (W : ℝ) (hW : 0 < W) (hn : ∀ t, (A.n t : ℝ) ≤ W + 1)
    (hr : ∀ k c t, A.Ring k c t → ∀ S ⊆ range k, S.card % 2 = k % 2 → 1 ≤ ringProd A k t S (W + 1)) :
    A.Safe (1 / W) ∧ (A.Connected → ((∃ t, (A.n t : ℝ) = W + 1) ∨ ∃ k c t, A.Ring k c t ∧ ∃ S ⊆ range k, S.card % 2 = k % 2 ∧ S ≠ range k ∧ ringProd A k t S (W + 1) = 1) → A.Exact W) := by
  have hs : A.Safe (1 / W) := good_safe E (fun _ => W) (fun _ => hW) ⟨fun t _ _ _ => hn t, fun k c t R S h1 h2 _ => hr k c t R S h1 h2⟩
  refine ⟨hs, fun hA hat => ⟨hW, hs, fun lam hlam => ?_⟩⟩
  have hl : 0 < lam := (one_div_pos.2 hW).trans hlam
  obtain ⟨V, w1, w2⟩ := exists_between ((one_div_lt hW hl).1 hlam)
  have hV : 0 < V := (one_div_pos.2 hl).trans w1
  have bad : ¬ A.Good (fun _ => V) := by
    rintro ⟨g1, g2⟩
    rcases hat with ⟨t, h⟩ | ⟨k, c, t, R, S, h1, h2, h3, h4⟩
    · have := g1 t ⟨0, A.hn t⟩ (e t) (by rw [E.act]; simp); linarith
    · have g := g2 k c t R S h1 h2 h3
      have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
      have hv : ∀ i < k, (A.n (t i) : ℝ) ≤ V + 1 := fun i hi => g1 _ ⟨0, A.hn _⟩ (c i) (by rw [R.act i hi]; simp)
      refine absurd (by rw [h4]; exact g : ringProd A k t S (W + 1) ≤ ringProdAt A k c t S fun _ => V) (not_le.2 ?_)
      have p0 : 0 < ringProdAt A k c t S fun _ => V := one_pos.trans_le g
      refine prod_lt_prod_of_nonempty₀ (fun i hi => lt_of_le_of_ne (rho_pos (hN _) (hv i (mem_range.1 hi)) _) fun h0 => ?_) (fun i _ => ?_) ⟨0, mem_range.2 (by have := R.two; omega)⟩
      · rw [ringProdAt, prod_eq_zero hi h0.symm] at p0; exact lt_irrefl _ p0
      · have := hN (t i); unfold rho; split_ifs <;> exact div_lt_div_of_pos_right (by linarith) (by linarith)
  obtain ⟨k, x, a, b, _, d⟩ := (loads_exact E (fun _ => V) fun _ => hV).2 hA bad
  exact ⟨k, x, a, fun f => (b f).trans ((one_div_lt hV hl).2 w1 |>.le), d⟩

/-! ### the threshold as the largest critical number -/

/-- **a loading that is safe whatever the pattern of sharing is**: beyond ω = 2 n every factor is ≥ 1 -/
theorem safe_any_pattern [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (N : ℕ) (hN : ∀ t, A.n t ≤ N) (N1 : 1 ≤ N) : A.Safe (1 / (2 * N - 1)) := by
  have h1 : ∀ t, (1 : ℝ) ≤ A.n t := fun t => by exact_mod_cast A.hn t
  have h2 : ∀ t, (A.n t : ℝ) ≤ N := fun t => by exact_mod_cast hN t
  have h3 : (1 : ℝ) ≤ N := by exact_mod_cast N1
  refine (graph_exact E (2 * N - 1) (by linarith) (fun t => by linarith [h2 t]) fun k c t _ S _ _ => one_le_prod_real _ _ fun i _ => ?_).1
  have a := h1 (t i); have b := h2 (t i)
  unfold rho; split_ifs <;> rw [le_div_iff₀ (by linarith)] <;> linarith

/-- **a circuit of even length** whose tiers have the largest size: S = ∅ gives the product 1 at ω = 2 N -/
theorem even_exact [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (hA : A.Connected) (N : ℕ) (hN : ∀ t, A.n t ≤ N) (N1 : 1 ≤ N) {k : ℕ} {c : ℕ → A.Free} {t : ℕ → τ} (R : A.Ring k c t)
    (hk : k % 2 = 0) (ht : ∀ i < k, A.n (t i) = N) : A.Exact (2 * N - 1) := by
  have h1 : ∀ t, (1 : ℝ) ≤ A.n t := fun t => by exact_mod_cast A.hn t
  have h2 : ∀ t, (A.n t : ℝ) ≤ N := fun t => by exact_mod_cast hN t
  have h3 : (1 : ℝ) ≤ N := by exact_mod_cast N1
  refine (graph_exact E (2 * N - 1) (by linarith) (fun t => by linarith [h2 t]) fun k c t _ S _ _ => one_le_prod_real _ _ fun i _ => ?_).2 hA
    (Or.inr ⟨k, c, t, R, ∅, empty_subset _, by simp [hk], fun h => ?_, prod_eq_one fun i hi => ?_⟩)
  · have a := h1 (t i); have b := h2 (t i)
    unfold rho; split_ifs <;> rw [le_div_iff₀ (by linarith)] <;> linarith
  · have := R.two; have := congrArg Finset.card h; simp at this; omega
  · rw [rho, ite_eq_right (notMem_empty _), ht i (mem_range.1 hi), div_eq_one_iff_eq (by linarith)]; ring

/-- **the condition on total amounts** -/
theorem safe_totals [Fintype τ] [Fintype ε] {e p : τ → A.Free} (E : A.Edges e p) (W : A.Free → ℝ) (hW : ∀ f, 0 < W f) (hs : A.SafeAt W) (k : A.Re → ℝ) (x : A.Sp → ℝ) (hx : A.net.PosSteadyState k x)
    (h : ∀ t₀, ∀ f ∈ ({e t₀, p t₀} : Finset A.Free), (W f + 1) * (∑ t with f ∈ ({e t, p t} : Finset A.Free), A.substrateTotal x t) ≤ A.enzymeTotal x f) : StableSign (A.net.jac k x) A.net.rank := by
  have pos : ∀ s, 0 < x s := hx.2.1
  refine hs k x hx fun f => ?_
  have sb : ∑ c ∈ A.cat f, x c = ∑ c : A.Cpx, if A.enz c = f then x (.inr c) else 0 := by
    rw [Arch.cat, sum_image (fun _ _ _ _ h => Sum.inr_injective h), sum_filter]
  by_cases hf : ∃ t₀, f ∈ ({e t₀, p t₀} : Finset A.Free)
  · obtain ⟨t₀, hf⟩ := hf
    -- the bound amount of f is at most the total of its substrates
    have le : ∑ c ∈ A.cat f, x c ≤ ∑ t with f ∈ ({e t, p t} : Finset A.Free), A.substrateTotal x t := by
      calc ∑ c ∈ A.cat f, x c = ∑ c : A.Cpx, ∑ t with f ∈ ({e t, p t} : Finset A.Free), if c.1 = t then (if A.enz c = f then x (.inr c) else 0) else 0 := by
            rw [sb]; refine sum_congr rfl fun c _ => ?_
            rw [sum_ite_eq]
            by_cases q : A.enz c = f
            · have : c.1 ∈ univ.filter fun t => f ∈ ({e t, p t} : Finset A.Free) := by
                rw [mem_filter, ← E.act c.1 c.2.1, ← q]; exact ⟨mem_univ _, c.2.2.2⟩
              rw [ite_eq_left this]
            · simp [q]
        _ = ∑ t with f ∈ ({e t, p t} : Finset A.Free), ∑ c : A.Cpx, if c.1 = t then (if A.enz c = f then x (.inr c) else 0) else 0 := sum_comm
        _ ≤ _ := by
            refine sum_le_sum fun t _ => ?_
            refine (sum_le_sum (g := fun c : A.Cpx => if c.1 = t then x (.inr c) else 0) fun c _ => ?_).trans (le_add_of_nonneg_left (sum_nonneg fun k _ => (pos _).le))
            split_ifs <;> [exact le_rfl; exact (pos _).le; exact le_rfl]
    have q := h t₀ f hf
    rw [Arch.enzymeTotal] at q
    rw [loading, div_le_div_iff₀ (pos _) (hW f)]
    nlinarith [mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ W f + 1 by linarith [hW f])]
  · have : ∑ c ∈ A.cat f, x c = 0 := by
      rw [sb]; refine sum_eq_zero fun c _ => ite_eq_right fun q => hf ⟨c.1, ?_⟩
      rw [← E.act c.1 c.2.1, ← q]; exact c.2.2.2
    rw [loading, this, zero_div]; exact (one_div_pos.2 (hW f)).le

/-- a product < 1 has a root further on -/
theorem root_after {ι : Type} (I : Finset ι) (m : ι → ℝ) (hm : ∀ i ∈ I, 1 ≤ m i) (s : ι → Prop) [DecidablePred s] (ω : ℝ) (h1 : 1 ≤ ω) (h : ∏ i ∈ I, rho (m i) ω (s i) < 1) :
    ∃ ω', ω < ω' ∧ ∏ i ∈ I, rho (m i) ω' (s i) = 1 := by
  have S0 : 0 ≤ ∑ i ∈ I, 2 * m i := sum_nonneg fun i hi => by linarith [hm i hi]
  have big : 1 ≤ ∏ i ∈ I, rho (m i) (ω + ∑ i ∈ I, 2 * m i) (s i) := by
    refine one_le_prod_real _ _ fun i hi => ?_
    have a : 2 * m i ≤ ∑ i ∈ I, 2 * m i := single_le_sum (f := fun i => 2 * m i) (fun j hj => by linarith [hm j hj]) hi
    have b := hm i hi
    unfold rho; split_ifs <;> rw [le_div_iff₀ (by linarith)] <;> linarith
  obtain ⟨ω', ⟨a, _⟩, c⟩ := intermediate_value_Icc (show ω ≤ ω + ∑ i ∈ I, 2 * m i by linarith) (f := fun ω => ∏ i ∈ I, rho (m i) ω (s i)) (continuous_finsetProd _ fun i _ => rho_cont _ _).continuousOn ⟨h.le, big⟩
  refine ⟨ω', lt_of_le_of_ne a ?_, c⟩
  rintro rfl; exact h.ne c

omit [DecidableEq τ] in
/-- a product has at most one root beyond its opposite tiers -/
theorem root_unique (m : τ → ℝ) (hm : ∀ t, 1 ≤ m t) (U V : Finset τ) (hU : U.Nonempty) :
    {ω : ℝ | (∀ t ∈ U, m t ≤ ω) ∧ (∏ t ∈ U, (ω - m t) / m t) * ∏ t ∈ V, (ω + m t) / (m t + 1) = 1}.Subsingleton := by
  have key : ∀ a b : ℝ, a < b → (∀ t ∈ U, m t ≤ a) → (∏ t ∈ U, (a - m t) / m t) * ∏ t ∈ V, (a + m t) / (m t + 1) = 1 → (∏ t ∈ U, (b - m t) / m t) * ∏ t ∈ V, (b + m t) / (m t + 1) ≠ 1 := by
    intro a b ab ha e
    have a1 : 1 ≤ a := by obtain ⟨t, ht⟩ := hU; exact (hm t).trans (ha t ht)
    have p : ∀ t ∈ U, 0 < (a - m t) / m t := fun t ht => lt_of_le_of_ne (div_nonneg (by linarith [ha t ht]) (by linarith [hm t])) fun h => by
      rw [prod_eq_zero ht h.symm, zero_mul] at e; exact zero_ne_one e
    have q1 : ∏ t ∈ U, (a - m t) / m t < ∏ t ∈ U, (b - m t) / m t := prod_lt_prod_of_nonempty₀ p (fun t _ => div_lt_div_of_pos_right (by linarith) (by linarith [hm t])) hU
    have q2 : ∏ t ∈ V, (a + m t) / (m t + 1) ≤ ∏ t ∈ V, (b + m t) / (m t + 1) := prod_le_prod₀ (fun t _ => div_nonneg (by linarith [hm t]) (by linarith [hm t])) fun t _ => div_le_div_of_nonneg_right (by linarith) (by linarith [hm t])
    have q3 : 0 < ∏ t ∈ V, (a + m t) / (m t + 1) := prod_pos fun t _ => div_pos (by linarith [hm t]) (by linarith [hm t])
    exact fun h => absurd (h.trans e.symm) (mul_lt_mul q1 q2 q3 (Finset.prod_nonneg fun t ht => (p t ht).le.trans (div_le_div_of_nonneg_right (by linarith) (by linarith [hm t])))).ne'
  rintro a ⟨a1, a2⟩ b ⟨b1, b2⟩
  rcases lt_trichotomy a b with h | h | h
  exacts [absurd b2 (key a b h a1 a2), h, absurd a2 (key b a h b1 b2)]

/-- the product over the tiers of the circuit -/
theorem ringProd_split {k : ℕ} {c : ℕ → A.Free} {t : ℕ → τ} (R : A.Ring k c t) {S : Finset ℕ} (hS : S ⊆ range k) (ω : ℝ) :
    ringProd A k t S ω = (∏ s ∈ (range k \ S).image t, (ω - A.n s) / A.n s) * ∏ s ∈ S.image t, (ω + A.n s) / (A.n s + 1) := by
  rw [prod_image (fun i hi j hj h => R.injt i (mem_range.1 (mem_sdiff.1 hi).1) j (mem_range.1 (mem_sdiff.1 hj).1) h), prod_image (fun i hi j hj h => R.injt i (mem_range.1 (hS hi)) j (mem_range.1 (hS hj)) h),
    ringProd, ← prod_sdiff hS]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [rho, ite_eq_right (mem_sdiff.1 hi).2]
  · exact prod_congr rfl fun i hi => by rw [rho, ite_eq_left hi]

theorem crit_greatest [Fintype τ] [Nonempty τ] (A : Arch τ ε) : ∃ ω, IsGreatest {ω | A.Crit ω} ω := by
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have fin : {ω | A.Crit ω}.Finite := by
    refine ((Set.finite_range fun t => (A.n t : ℝ)).union (Set.finite_iUnion (ι := {UV : Finset τ × Finset τ // UV.1.Nonempty}) fun UV => (root_unique (fun t => (A.n t : ℝ)) hN UV.1.1 UV.1.2 UV.2).finite)).subset ?_
    rintro ω (⟨t, h⟩ | ⟨k, c, t, R, S, h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨t, h⟩
    · have ne : (range k \ S).Nonempty := sdiff_nonempty.2 fun h => h3 (Subset.antisymm h1 h)
      refine Or.inr (Set.mem_iUnion.2 ⟨⟨((range k \ S).image t, S.image t), ne.image _⟩, fun s hs => ?_, (ringProd_split R h1 ω).symm.trans h5⟩)
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      exact h4 i (mem_range.1 (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2
  obtain ⟨t⟩ := ‹Nonempty τ›
  obtain ⟨ω, h1, h2⟩ := Set.exists_max_image _ id fin ⟨(A.n t : ℝ), Or.inl ⟨t, rfl⟩⟩
  exact ⟨ω, h1, fun x hx => h2 x hx⟩

/-- beyond all critical numbers every product is ≥ 1 -/
theorem prod_of_crit {ω : ℝ} (h : ω ∈ upperBounds {ω | A.Crit ω}) (ω1 : ℝ) (hω : ω ≤ ω1) (h1 : 1 ≤ ω1) : (∀ t, (A.n t : ℝ) ≤ ω1) ∧
    ∀ k c t, A.Ring k c t → ∀ S ⊆ range k, S.card % 2 = k % 2 → 1 ≤ ringProd A k t S ω1 := by
  have hN : ∀ s, (1 : ℝ) ≤ A.n s := fun s => by exact_mod_cast A.hn s
  have sz : ∀ t, (A.n t : ℝ) ≤ ω1 := fun t => (h (Or.inl ⟨t, rfl⟩)).trans hω
  refine ⟨sz, fun k c t R S h2 h3 => ?_⟩
  by_contra hc
  by_cases hS : S = range k
  · exact hc (one_le_prod_real _ _ fun i hi => rho_same (hN _) h1 _ (hS ▸ hi))
  · obtain ⟨ω2, a, b⟩ := root_after (range k) (fun i => (A.n (t i) : ℝ)) (fun i _ => hN _) (fun i => i ∈ S) ω1 h1 (not_le.1 hc)
    have := h (Or.inr ⟨k, c, t, R, S, h2, h3, hS, fun i _ _ => (sz _).trans a.le, b⟩)
    linarith

/-- **Theorem (any pattern of sharing)**: ω* = the largest critical number; the safe loading is exactly 1/(ω* - 1), and every loading is safe if ω* = 1 -/
theorem graph_threshold [Fintype τ] [Fintype ε] [Nonempty τ] {e p : τ → A.Free} (E : A.Edges e p) :
    ∃ ω, IsGreatest {ω | A.Crit ω} ω ∧ (∀ W, 0 < W → ω ≤ W + 1 → A.Safe (1 / W)) ∧ (A.Connected → 1 < ω → A.Exact (ω - 1)) := by
  obtain ⟨ω, h1, h2⟩ := crit_greatest A
  refine ⟨ω, ⟨h1, h2⟩, fun W hW h => ?_, fun hA hω => ?_⟩
  · obtain ⟨a, b⟩ := prod_of_crit h2 (W + 1) h (by linarith)
    exact (graph_exact E W hW a b).1
  · obtain ⟨a, b⟩ := prod_of_crit h2 ω le_rfl hω.le
    refine (graph_exact E (ω - 1) (by linarith) (by simpa using a) (by simpa using b)).2 hA ?_
    rw [sub_add_cancel]
    exact h1.imp id fun ⟨k, c, t, R, S, q1, q2, q3, _, q5⟩ => ⟨k, c, t, R, S, q1, q2, q3, q5⟩

/-! ### many tiers with the same two enzymes -/

/-- **the two largest tiers decide** -/
theorem same_exact (m : ℕ) (hm : 1 ≤ m) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (a b : Fin m) (hab : a ≠ b) (h : ∀ t t' : Fin m, t ≠ t' → n t + n t' ≤ n a + n b) :
    (netSame m hm n hn).Exact ((n a : ℝ) + n b - 1) := by
  have hN : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  have h' : ∀ t t' : Fin m, t ≠ t' → (n t : ℝ) + n t' ≤ n a + n b := fun t t' q => by exact_mod_cast h t t' q
  have E : (netSame m hm n hn).Edges (fun _ => .inl 0) (fun _ => .inl 1) := ⟨fun _ _ => rfl, fun _ => by simp, by
    rintro f g ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ <;> simp [Arch.lw], fun _ _ => ⟨by simp [Arch.lw], by simp [Arch.lw]⟩⟩
  have sz : ∀ t : Fin m, (n t : ℝ) ≤ n a + n b := fun t => by
    by_cases q : t = a
    · subst q; linarith [hN b]
    · have := h' t a q; linarith [hN a]
  refine (graph_exact E _ (by linarith [hN a, hN b]) (fun t => by rw [sub_add_cancel]; exact sz t) fun k c t R S h1 h2 => ?_).2 ?_ (Or.inr ⟨2, fun i => .inl (if i % 2 = 0 then 0 else 1), fun i => if i = 0 then a else b, ?_, ∅, by simp, by simp, by
      intro q; have := congrArg Finset.card q; simp at this, ?_⟩)
  · -- a circuit has two tiers
    rw [sub_add_cancel]
    have mem : ∀ i < k, c i = .inl 0 ∨ c i = .inl 1 := fun i hi => by
      have : c i ∈ (netSame m hm n hn).act (t i) ⟨0, hn _⟩ := by rw [R.act i hi]; simp
      exact (mem_insert.1 this).imp id fun h => mem_singleton.1 h
    have k2 : k = 2 := by
      by_contra q
      have := R.two
      have i1 := R.injc 0 (by omega) 1 (by omega); have i2 := R.injc 0 (by omega) 2 (by omega); have i3 := R.injc 1 (by omega) 2 (by omega)
      rcases mem 0 (by omega) with x | x <;> rcases mem 1 (by omega) with y | y <;> rcases mem 2 (by omega) with w | w <;> rw [x, y] at i1 <;> rw [x, w] at i2 <;> rw [y, w] at i3 <;> simp at i1 i2 i3
    subst k2
    have ne : t 0 ≠ t 1 := fun q => by have := R.injt 0 (by omega) 1 (by omega) q; omega
    have q := h' _ _ ne
    have q0 := hN (t 0); have q1 := hN (t 1)
    show 1 ≤ ∏ i ∈ range 2, rho (n (t i)) _ (i ∈ S)
    rw [prod_range_succ, prod_range_one]
    by_cases s0 : 0 ∈ S <;> by_cases s1 : 1 ∈ S
    · exact one_le_mul_of_one_le_of_one_le (rho_same q0 (by linarith) _ s0) (rho_same q1 (by linarith) _ s1)
    · have : S = {0} := by ext i; have := @h1 i; simp only [mem_range, mem_singleton] at this ⊢; constructor
                           · intro hi; have := this hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl; exacts [rfl, absurd hi s1]
                           · rintro rfl; exact s0
      rw [this] at h2; simp at h2
    · have : S = {1} := by ext i; have := @h1 i; simp only [mem_range, mem_singleton] at this ⊢; constructor
                           · intro hi; have := this hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl; exacts [absurd hi s0, rfl]
                           · rintro rfl; exact s1
      rw [this] at h2; simp at h2
    · rw [rho, rho, ite_eq_right s0, ite_eq_right s1, div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n a + n b - n (t 0) - n (t 1) by linarith) (show (0 : ℝ) ≤ n a + n b by linarith)]
  · intro C hC hl
    have all : ∀ (t : Fin m), (C (.inr t) ↔ C (.inl 0)) ∧ (C (.inr t) ↔ C (.inl 1)) := fun t => ⟨hl t ⟨0, hn _⟩ (.inl 0) (mem_insert_self _ _), hl t ⟨0, hn _⟩ (.inl 1) (mem_insert_of_mem (mem_singleton_self _))⟩
    have c0 : C (.inl 0) := by
      obtain ⟨l | t, hl'⟩ := hC
      · fin_cases l
        · exact hl'
        · exact (all a).1.1 ((all a).2.2 hl')
      · exact (all t).1.1 hl'
    rintro (l | t)
    · fin_cases l
      · exact c0
      · exact (all a).2.1 ((all a).1.2 c0)
    · exact (all t).1.2 c0
  · refine ⟨le_rfl, fun i hi j => ?_, by simp, fun i hi j hj q => ?_, fun i hi j hj q => ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rfl
      · exact pair_comm _ _
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp_all
  · rw [sub_add_cancel, ringProd, prod_range_succ, prod_range_one]
    simp only [rho, notMem_empty, ite_false, ite_true, one_ne_zero, netSame]
    have := hN a; have := hN b; field_simp; ring

/-! ### a ring of enzymes -/

theorem nxt_val {N : ℕ} (t : Fin N) : ((nxt t : Fin N) : ℕ) = if (t : ℕ) + 1 = N then 0 else (t : ℕ) + 1 := by
  have := t.2
  show ((t : ℕ) + 1) % N = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem nxt_inj {N : ℕ} {s t : Fin N} (h : nxt s = nxt t) : s = t := by
  have a := congrArg Fin.val h
  rw [nxt_val, nxt_val] at a
  have := s.2; have := t.2
  ext; split_ifs at a <;> omega

theorem nxt_ne {N : ℕ} (hN : 2 ≤ N) (t : Fin N) : t ≠ nxt t := fun h => by
  have a := congrArg Fin.val h
  rw [nxt_val] at a; split_ifs at a <;> omega

/-- a set that contains with t also the next one is everything -/
theorem nxt_all {N : ℕ} (P : Fin N → Prop) (h : ∀ t, P t → P (nxt t)) (s : Fin N) (hs : P s) (t : Fin N) : P t := by
  have go : ∀ m a (ha : a < N), P ⟨a, ha⟩ → ∀ hb : a + m < N, P ⟨a + m, hb⟩ := by
    intro m
    induction m with
    | zero => exact fun a ha h _ => h
    | succ m ih =>
      intro a ha h0 hb
      have := h _ (ih a ha h0 (by omega))
      rwa [show nxt ⟨a + m, _⟩ = (⟨a + (m + 1), hb⟩ : Fin N) from Fin.ext (by rw [nxt_val]; simp only []; rw [ite_eq_right (by omega)]; omega)] at this
  have N0 : 0 < N := Nat.zero_lt_of_lt s.2
  have hl : P ⟨N - 1, by omega⟩ := by
    have := go (N - 1 - s) s s.2 hs (by omega)
    rwa [show (⟨(s : ℕ) + (N - 1 - s), _⟩ : Fin N) = ⟨N - 1, by omega⟩ from Fin.ext (by have := s.2; simp only []; omega)] at this
  have h0 : P ⟨0, N0⟩ := by
    have := h _ hl
    rwa [show nxt ⟨N - 1, _⟩ = (⟨0, N0⟩ : Fin N) from Fin.ext (by rw [nxt_val]; simp only []; rw [ite_eq_left (by omega)])] at this
  have := go t 0 N0 h0 (by have := t.2; omega)
  rwa [show (⟨0 + (t : ℕ), _⟩ : Fin N) = t from Fin.ext (by simp)] at this

section
variable {N : ℕ} {n : ℕ → ℕ} {hn : ∀ t, 1 ≤ n t}

theorem ring_edges (hN : 2 ≤ N) : (netRing N n hn).Edges (fun t => .inl t) (fun t => .inl (nxt t)) :=
  ⟨fun _ _ => rfl, fun t h => nxt_ne hN t (Sum.inl_injective h), by
    rintro f g ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ h <;> simpa [Arch.lw] using h, fun _ _ => ⟨by simp [Arch.lw], by simp [Arch.lw]⟩⟩

theorem ring_connected : (netRing N n hn).Connected := by
  intro C hC hl
  have a : ∀ t : Fin N, C (.inr t) ↔ C (.inl t) := fun t => hl t ⟨0, hn _⟩ (.inl t) (mem_insert_self _ _)
  have b : ∀ t : Fin N, C (.inr t) ↔ C (.inl (nxt t)) := fun t => hl t ⟨0, hn _⟩ (.inl (nxt t)) (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨s, hs⟩ : ∃ s : Fin N, C (.inl s) := by
    obtain ⟨l | t, h⟩ := hC; exacts [⟨l, h⟩, ⟨t, (a t).1 h⟩]
  have all := nxt_all (fun s => C (.inl s)) (fun t h => (b t).1 ((a t).2 h)) s hs
  rintro (l | t); exacts [all l, (a t).2 (all t)]

/-- the only circuit of a ring is the ring -/
theorem ring_only {k : ℕ} {c : ℕ → (netRing N n hn).Free} {t : ℕ → Fin N} (R : (netRing N n hn).Ring k c t) : (range k).image t = univ ∧ k = N := by
  have k2 := R.two
  have act : ∀ i < k, ({.inl (t i), .inl (nxt (t i))} : Finset (netRing N n hn).Free) = {c i, c (i + 1)} := fun i hi => R.act i hi ⟨0, hn _⟩
  have step : ∀ s, (∃ i < k, t i = s) → ∃ i < k, t i = nxt s := by
    rintro s ⟨i, hi, rfl⟩
    -- the enzyme nxt (t i) is c j for some j < k, and c j belongs to two tiers of the circuit
    have : (.inl (nxt (t i)) : (netRing N n hn).Free) ∈ ({c i, c (i + 1)} : Finset _) := by rw [← act i hi]; simp
    obtain ⟨j, hj, e⟩ : ∃ j < k, c j = .inl (nxt (t i)) := by
      rw [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact ⟨i, hi, h.symm⟩
      · rcases (Nat.succ_le_of_lt hi).lt_or_eq with h2 | h2
        · exact ⟨i + 1, h2, h.symm⟩
        · exact ⟨0, by omega, by rw [← R.last, ← show i + 1 = k from h2]; exact h.symm⟩
    obtain ⟨j', hj', ne, e'⟩ : ∃ j' < k, j' ≠ j ∧ c (j' + 1) = c j := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact ⟨k - 1, by omega, by omega, by rw [Nat.sub_add_cancel (by omega), R.last]⟩
      · exact ⟨j - 1, by omega, by omega, by rw [Nat.sub_add_cancel h0]⟩
    have two : ∀ m < k, .inl (nxt (t i)) ∈ ({c m, c (m + 1)} : Finset (netRing N n hn).Free) → t m = nxt (t i) ∨ t m = t i := fun m hm h => by
      rw [← act m hm, mem_insert, mem_singleton] at h
      rcases h with h | h
      exacts [Or.inl (Sum.inl_injective h).symm, Or.inr (nxt_inj (Sum.inl_injective h)).symm]
    have r1 := two j hj (by rw [e]; simp)
    have r2 := two j' hj' (by rw [e', e]; simp)
    rcases r1 with r1 | r1
    · exact ⟨j, hj, r1⟩
    · rcases r2 with r2 | r2
      · exact ⟨j', hj', r2⟩
      · exact absurd (R.injt j' hj' j hj (r2.trans r1.symm)) ne
  have im : (range k).image t = univ := by
    ext s; simp only [mem_image, mem_range, mem_univ, iff_true]
    exact nxt_all (fun s => ∃ i < k, t i = s) step (t 0) ⟨0, by omega, rfl⟩ s
  refine ⟨im, ?_⟩
  have := congrArg Finset.card im
  rwa [card_image_of_injOn (fun i hi j hj h => R.injt i (by simpa using hi) j (by simpa using hj) h), card_range, card_univ, Fintype.card_fin] at this

/-- the ring as a circuit -/
theorem ring_self (hN : 2 ≤ N) : (netRing N n hn).Ring N (fun i => .inl ⟨i % N, Nat.mod_lt _ (by omega)⟩) (fun i => ⟨i % N, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨hN, fun i hi j => ?_, by simp, fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
  · show ({.inl _, .inl _} : Finset (netRing N n hn).Free) = _
    congr 3; ext; simp [nxt]
  · simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h
  · simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

/-- the critical numbers of a ring that come from the circuit are the roots -/
theorem ring_roots (hN : 2 ≤ N) (ω : ℝ) : ω ∈ ringRoots N n ↔ ∃ k c t, (netRing N n hn).Ring k c t ∧ ∃ S ⊆ range k, S.card % 2 = k % 2 ∧ S ≠ range k ∧ (∀ i < k, i ∉ S → ((netRing N n hn).n (t i) : ℝ) ≤ ω) ∧
    ringProd (netRing N n hn) k t S ω = 1 := by
  constructor
  · rintro ⟨S, h1, h2, h3, h4⟩
    have R := ring_self (n := n) (hn := hn) hN
    let t : ℕ → Fin N := fun i => ⟨i % N, Nat.mod_lt _ (by omega)⟩
    have tv : ∀ s : Fin N, t s = s := fun s => Fin.ext (Nat.mod_eq_of_lt s.2)
    let S' := (range N).filter fun i => t i ∈ S
    have sub : S' ⊆ range N := filter_subset _ _
    have im : S'.image t = S := by
      ext s; simp only [S', mem_image, mem_filter, mem_range]
      exact ⟨by rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h, fun h => ⟨s, ⟨s.2, by rwa [tv]⟩, tv s⟩⟩
    have im' : (range N \ S').image t = univ \ S := by
      ext s; simp only [S', mem_image, mem_filter, mem_range, mem_sdiff, mem_univ, true_and, not_and]
      exact ⟨by rintro ⟨i, ⟨a, h⟩, rfl⟩; exact h a, fun h => ⟨s, ⟨s.2, fun _ => by rwa [tv]⟩, tv s⟩⟩
    have cd : S'.card = S.card := by rw [← im, card_image_of_injOn (fun i hi j hj h => R.injt i (mem_range.1 (sub hi)) j (mem_range.1 (sub hj)) h)]
    refine ⟨N, _, t, R, S', sub, by rw [cd, h1], fun h => h2 (by rw [← card_eq_iff_eq_univ, ← cd, h, card_range, Fintype.card_fin]), fun i hi h => h3 (t i) fun h' => h (mem_filter.2 ⟨mem_range.2 hi, h'⟩), ?_⟩
    rw [ringProd_split R sub, im, im']; exact h4
  · rintro ⟨k, c, t, R, S, h1, h2, h3, h4, h5⟩
    obtain ⟨im, rfl⟩ := ring_only R
    have inj : ∀ U ⊆ range k, Set.InjOn t U := fun U hU i hi j hj h => R.injt i (mem_range.1 (hU hi)) j (mem_range.1 (hU hj)) h
    have cd : (S.image t).card = S.card := card_image_of_injOn (inj S h1)
    have im' : (range k \ S).image t = univ \ S.image t := by rw [← im, image_sdiff_of_injOn (inj _ Subset.rfl) h1]
    refine ⟨S.image t, by rw [cd, h2], fun h => h3 (eq_of_subset_of_card_le h1 (by rw [← cd, h, card_univ, Fintype.card_fin, card_range])), fun s hs => ?_, ?_⟩
    · have : s ∈ (range k \ S).image t := by rw [im']; exact mem_sdiff.2 ⟨mem_univ _, hs⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 this
      exact h4 i (mem_range.1 (mem_sdiff.1 hi).1) (mem_sdiff.1 hi).2
    · rw [ringProd_split R h1, im'] at h5; exact h5

/-- **the safe loading of a ring of enzymes**: W* + 1 is the largest root -/
theorem ring_exact (hN : 2 ≤ N) : ∃ ω, IsGreatest (ringRoots N n) ω ∧ (netRing N n hn).Exact (ω - 1) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN1 : ∀ t, (1 : ℝ) ≤ n t := fun t => by exact_mod_cast hn t
  obtain ⟨ω, ⟨h1, h2⟩, _, h4⟩ := graph_threshold (ring_edges (n := n) (hn := hn) hN)
  have sub : ∀ x ∈ ringRoots N n, x ≤ ω := fun x hx => h2 (Or.inr ((ring_roots (hn := hn) hN x).1 hx))
  have hr : ω ∈ ringRoots N n := by
    rcases h1 with ⟨t0, h⟩ | h
    · -- the size of a tier is not the largest critical number: put this tier outside S
      exfalso
      have w1 : 1 ≤ ω := by rw [← h]; exact hN1 _
      have R := ring_self (n := n) (hn := hn) hN
      obtain ⟨S, s1, s2, s3⟩ : ∃ S ⊆ range N, S.card % 2 = N % 2 ∧ (t0 : ℕ) ∉ S := by
        rcases Nat.mod_two_eq_zero_or_one N with e | e
        · exact ⟨∅, empty_subset _, by simp [e], notMem_empty _⟩
        · exact ⟨{(nxt t0 : ℕ)}, by simp, by simp [e], fun h => nxt_ne hN t0 (Fin.ext (mem_singleton.1 h))⟩
      have := (prod_of_crit h2 ω le_rfl w1).2 _ _ _ R S s1 s2
      rw [ringProd, prod_eq_zero (mem_range.2 t0.2) (by
        rw [rho, ite_eq_right s3, div_eq_zero_iff]; left
        rw [← h]; simp [Nat.mod_eq_of_lt t0.2])] at this
      linarith
    · exact (ring_roots (hn := hn) hN ω).2 h
  refine ⟨ω, ⟨hr, sub⟩, h4 ring_connected ?_⟩
  obtain ⟨S, _, s2, s3, s4⟩ := hr
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by by_contra hc; push Not at hc; exact s2 (eq_univ_iff_forall.2 hc)
  refine lt_of_le_of_ne ((hN1 t).trans (s3 t ht)) fun h => ?_
  have e : (n t : ℝ) = ω := le_antisymm (s3 t ht) (h ▸ hN1 t)
  rw [prod_eq_zero (mem_sdiff.2 ⟨mem_univ t, ht⟩) (by rw [e, sub_self, zero_div]), zero_mul] at s4
  exact zero_ne_one s4
end
end EL.Gen

/-- **the result of this file** -/
theorem EL.graphs : EL.Statement.Graphs :=
  ⟨fun _ _ _ _ _ _ _ _ _ E W hW => EL.Gen.loads_exact E W hW, fun _ _ _ _ _ _ _ _ _ _ E => EL.Gen.graph_threshold E, fun _ _ _ _ _ _ _ _ _ E N h1 h2 => EL.Gen.safe_any_pattern E N h1 h2, fun _ _ _ _ _ _ _ _ _ E W hW hs k x hx h => EL.Gen.safe_totals E W hW hs k x hx h, EL.Gen.same_exact, fun _ hN _ _ => EL.Gen.ring_exact hN,
   fun _ _ _ _ _ _ _ _ _ E h W hW hn => (EL.Gen.graph_exact E W hW hn fun k c t R => absurd R (h k c t)).1, fun _ _ _ _ _ _ _ _ _ E hA N h1 h2 _ _ _ R hk ht => EL.Gen.even_exact E hA N h1 h2 R hk ht⟩
