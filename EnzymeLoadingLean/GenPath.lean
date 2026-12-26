/-
  **The criterion on a path of tiers**: T tiers of n t sites, the external enzymes ext t on tier t, and the top form of tier t - 1 on tier t.
  The test is stated with functions on ℕ: v (external enzymes), lo, hi, a (least value, greatest value and value of the top form of a tier).
  `path_safe`, `path_unsafe`: what remains of a threshold theorem is a statement about these numbers.
-/
import EnzymeLoadingLean.GenUnsafe

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {ε : Type} [Fintype ε] [DecidableEq ε]

/-- the enzymes of tier t of a path -/
def pathAct (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (t : Fin T) : Finset (ε ⊕ (Σ t : Fin T, Fin (n t + 1))) :=
  (ext t).image Sum.inl ∪ if h : 0 < t.1 then {Sum.inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩} else ∅

theorem mem_pathAct (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (t : Fin T) (f : ε ⊕ (Σ t : Fin T, Fin (n t + 1))) : f ∈ pathAct T n ext t ↔
    (∃ e ∈ ext t, f = .inl e) ∨ ∃ h : 0 < t.1, f = .inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩ := by
  unfold pathAct
  by_cases h : 0 < t.1
  · rw [dite_eq_left h, mem_union, mem_singleton, mem_image]
    constructor
    · rintro (⟨e, he, rfl⟩ | h')
      exacts [Or.inl ⟨e, he, rfl⟩, Or.inr ⟨h, h'⟩]
    · rintro (⟨e, he, rfl⟩ | ⟨_, h'⟩)
      exacts [Or.inl ⟨e, he, rfl⟩, Or.inr h']
  · rw [dite_eq_right h, union_empty, mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨h', _⟩)
      exacts [⟨e, he, rfl⟩, absurd h' h]

/-- the path -/
def path (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (hn : ∀ t, 1 ≤ n t) (h0 : (ext 0).Nonempty) (hext : ∀ e, ∃ t < T, e ∈ ext t) : Arch (Fin T) ε where
  n t := n t
  hn t := hn t
  act t _ := pathAct T n ext t
  hact t _ := by
    by_cases h : 0 < t.1
    · exact ⟨_, (mem_pathAct T n ext t _).2 (Or.inr ⟨h, rfl⟩)⟩
    · have : t.1 = 0 := by omega
      obtain ⟨e, he⟩ := h0
      exact ⟨_, (mem_pathAct T n ext t _).2 (Or.inl ⟨e, by rw [this]; exact he, rfl⟩)⟩
  hext e := by
    obtain ⟨t, ht, he⟩ := hext e
    exact ⟨⟨t, ht⟩, ⟨0, hn t⟩, (mem_pathAct T n ext ⟨t, ht⟩ _).2 (Or.inl ⟨e, he, rfl⟩)⟩

/-- the numbers of a tangent vector on a path -/
structure PData (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (v : ε → ℝ) (lo hi a : ℕ → ℝ) : Prop where
  mem : ∀ t < T, lo t ≤ a t ∧ a t ≤ hi t
  width : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ a (t - 1) ∧ a (t - 1) ≤ w) → hi t - lo t < n t * (w - u)

/-- the rules (M), (E), (S) on a path -/
structure PClosed (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (lo hi a : ℕ → ℝ) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, lo t ≤ 0 → 0 ≤ hi t → cT t
  e : ∀ t < T, ∀ e ∈ ext t, cE e → ((hi t < 0 ∧ 0 < v e ∧ -hi t ≤ v e) ∨ (0 < lo t ∧ v e < 0 ∧ lo t ≤ -v e)) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, cT t → ((0 ≤ v e ∧ lo t ≤ -((W + 1) * v e)) ∨ (v e ≤ 0 ∧ -((W + 1) * v e) ≤ hi t)) → cE e
  eU : ∀ t, t + 1 < T → cT t → ((hi (t + 1) < 0 ∧ 0 < a t ∧ -hi (t + 1) ≤ a t) ∨ (0 < lo (t + 1) ∧ a t < 0 ∧ lo (t + 1) ≤ -a t)) → cT (t + 1)
  sU : ∀ t, t + 1 < T → cT (t + 1) → ((0 ≤ a t ∧ lo (t + 1) ≤ -((W + 1) * a t)) ∨ (a t ≤ 0 ∧ -((W + 1) * a t) ≤ hi (t + 1))) → cT t

section
variable {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {hn : ∀ t, 1 ≤ n t} {h0 : (ext 0).Nonempty} {hext : ∀ e, ∃ t < T, e ∈ ext t}

theorem mem_act (t : Fin T) (i) (f : (path T n ext hn h0 hext).Free) : f ∈ (path T n ext hn h0 hext).act t i ↔
    (∃ e ∈ ext t, f = .inl e) ∨ ∃ h : 0 < t.1, f = .inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩ :=
  mem_pathAct T n ext t f

/-- **safe side on a path** -/
theorem path_safe (W : ℝ) (hW : 0 < W)
    (H : ∀ (v : ε → ℝ) (lo hi a : ℕ → ℝ), PData T n ext v lo hi a →
      (∀ cE cT, PClosed T ext W v lo hi a cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) → (∀ e, v e = 0) ∧ ∀ t < T, lo t = 0 ∧ hi t = 0) :
    (path T n ext hn h0 hext).Safe (1 / W) := by
  refine safe_of W hW (fun z lo hi hK hlh hatt hC => ?_)
  let lo' : ℕ → ℝ := fun t => if h : t < T then lo ⟨t, h⟩ else 0
  let hi' : ℕ → ℝ := fun t => if h : t < T then hi ⟨t, h⟩ else 0
  let a' : ℕ → ℝ := fun t => if h : t < T then z (.inr ⟨⟨t, h⟩, Fin.last _⟩) else 0
  have eL : ∀ t (h : t < T), lo' t = lo ⟨t, h⟩ := fun t h => dite_eq_left h
  have eH : ∀ t (h : t < T), hi' t = hi ⟨t, h⟩ := fun t h => dite_eq_left h
  have eA : ∀ t (h : t < T), a' t = z (.inr ⟨⟨t, h⟩, Fin.last _⟩) := fun t h => dite_eq_left h
  have hdat : PData T n ext (fun e => z (.inl e)) lo' hi' a' := by
    refine ⟨fun t ht => ?_, fun t ht u w huw h1 h2 => ?_⟩
    · rw [eL t ht, eH t ht, eA t ht]; exact hlh _ _
    · rw [eL t ht, eH t ht]
      obtain ⟨k, k', e1, e2⟩ := hatt ⟨t, ht⟩
      let Z : ℕ → ℝ := fun j => if h : j < n t + 1 then z (.inr ⟨⟨t, ht⟩, ⟨j, h⟩⟩) else 0
      have eZ : ∀ j : Fin (n t + 1), Z j = z (.inr ⟨⟨t, ht⟩, j⟩) := fun j => dite_eq_left j.2
      have := path_lt Z (n t) (hn t) (w - u) (by linarith) (fun i hi => by
        have h3 := hK ⟨t, ht⟩ ⟨i, hi⟩ u w huw (fun e he => by
          rcases (mem_act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h, rfl⟩
          · exact h1 e' he'
          · have := h2 h; rwa [eA (t - 1) (by omega)] at this)
        have e3 := eZ (Fin.succ ⟨i, hi⟩); have e4 := eZ (Fin.castSucc ⟨i, hi⟩)
        simp only [Fin.val_succ, Fin.val_castSucc] at e3 e4
        rw [e3, e4]; exact h3) k k' (by have := k.2; simp only [path] at this; omega) (by have := k'.2; simp only [path] at this; omega)
      have e5 : Z k = lo ⟨t, ht⟩ := (eZ k).trans e1.symm
      have e6 : Z k' = hi ⟨t, ht⟩ := (eZ k').trans e2.symm
      rw [e5, e6] at this; exact this
  obtain ⟨r1, r2⟩ := H (fun e => z (.inl e)) lo' hi' a' hdat (fun cE cT hc => by
    have := hC (Sum.elim cE (fun t => cT t.1)) ⟨fun t h1 h2 => hc.m t.1 t.2 (by rw [eL t.1 t.2]; exact h1) (by rw [eH t.1 t.2]; exact h2), fun t _ e he h1 h2 => ?_, fun t _ e he h1 h2 => ?_⟩
    · exact ⟨fun e => this (.inl e), fun t ht => this (.inr ⟨t, ht⟩)⟩
    · rcases (mem_act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h, rfl⟩
      · exact hc.e t.1 t.2 e' he' h1 (by rw [eL t.1 t.2, eH t.1 t.2]; exact h2)
      · have h3 := hc.eU (t.1 - 1) (by omega) h1
        rw [show t.1 - 1 + 1 = t.1 by omega] at h3
        exact h3 (by rw [eL t.1 t.2, eH t.1 t.2, eA (t.1 - 1) (by omega)]; exact h2)
    · rcases (mem_act _ _ _).1 he with ⟨e', he', rfl⟩ | ⟨h, rfl⟩
      · exact hc.s t.1 t.2 e' he' h1 (by rw [eL t.1 t.2, eH t.1 t.2]; exact h2)
      · have h3 := hc.sU (t.1 - 1) (by omega)
        rw [show t.1 - 1 + 1 = t.1 by omega] at h3
        exact h3 h1 (by rw [eL t.1 t.2, eH t.1 t.2, eA (t.1 - 1) (by omega)]; exact h2))
  rintro (e | ⟨t, k⟩)
  · exact r1 e
  · obtain ⟨p, q⟩ := r2 t.1 t.2
    rw [eL t.1 t.2] at p; rw [eH t.1 t.2] at q
    obtain ⟨p', q'⟩ := hlh t k
    change lo t = 0 at p; change hi t = 0 at q
    linarith

/-- the strict rules for forms on a straight line from l t to h t -/
structure PStrict (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, l t * h t < 0 → cT t
  e : ∀ t < T, ∀ e ∈ ext t, d t e → cE e → ((l t + v e) * h t < 0 ∨ (h t + v e) * l t < 0) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, ¬ d t e → cT t → ((l t + (W + 1) * v e) * v e < 0 ∨ (h t + (W + 1) * v e) * v e < 0) → cE e
  eU : ∀ t, t + 1 < T → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)

/-- the strict rules with a direction for the top forms: tier t + 1 is explained by tier t if dU (t + 1), otherwise it explains tier t -/
structure PStrictU (T : ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop) (cE : ε → Prop) (cT : ℕ → Prop) : Prop where
  m : ∀ t < T, l t * h t < 0 → cT t
  e : ∀ t < T, ∀ e ∈ ext t, d t e → cE e → ((l t + v e) * h t < 0 ∨ (h t + v e) * l t < 0) → cT t
  s : ∀ t < T, ∀ e ∈ ext t, ¬ d t e → cT t → ((l t + (W + 1) * v e) * v e < 0 ∨ (h t + (W + 1) * v e) * v e < 0) → cE e
  eU : ∀ t, t + 1 < T → dU (t + 1) → cT t → ((l (t + 1) + h t) * h (t + 1) < 0 ∨ (h (t + 1) + h t) * l (t + 1) < 0) → cT (t + 1)
  sU : ∀ t, t + 1 < T → ¬ dU (t + 1) → cT (t + 1) → ((l (t + 1) + (W + 1) * h t) * h t < 0 ∨ (h (t + 1) + (W + 1) * h t) * h t < 0) → cT t

/-- **unsafe side on a path**: the input of `exact_of` -/
theorem path_unsafeU (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop) (dU : ℕ → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrictU T ext W v l h d dU cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) :
    ∃ (z : (path T n ext hn h0 hext).Free → ℝ) (d : Fin T → (path T n ext hn h0 hext).Free → Prop),
      (path T n ext hn h0 hext).Kin z ∧ (∀ l, (path T n ext hn h0 hext).Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  let A := path T n ext hn h0 hext
  have hnR : ∀ t, (0 : ℝ) < n t := fun t => by exact_mod_cast hn t
  let z : A.Free → ℝ := Sum.elim v (fun p => l p.1 + p.2.1 * ((h p.1 - l p.1) / n p.1))
  let d' : Fin T → A.Free → Prop := fun t => Sum.elim (fun e => d t.1 e) (fun _ => dU t.1)
  have z0 : ∀ t : Fin T, z (.inr ⟨t, 0⟩) = l t := fun t => by simp [z]
  have zn : ∀ t : Fin T, z (.inr ⟨t, Fin.last _⟩) = h t := fun t => by
    have := (hnR t).ne'
    show l t + ((n t : ℕ) : ℝ) * ((h t - l t) / n t) = h t
    field_simp; ring
  -- the first and the last step
  let f0 : ∀ t : Fin T, Fin (A.n t) := fun t => ⟨0, A.hn t⟩
  let f1 : ∀ t : Fin T, Fin (A.n t) := fun t => ⟨A.n t - 1, by have := A.hn t; omega⟩
  have k0 : ∀ t, (0 : Fin (A.n t + 1)) = (f0 t).castSucc ∨ (0 : Fin (A.n t + 1)) = (f0 t).succ := fun t => Or.inl rfl
  have k1 : ∀ t, Fin.last (A.n t) = (f1 t).castSucc ∨ Fin.last (A.n t) = (f1 t).succ := fun t => Or.inr (by
    have := A.hn t; ext; simp [f1]; omega)
  have hF' : ∀ L, A.Forced W z d' L := by
    have := hF (fun e => A.Forced W z d' (.inl e)) (fun t => ∀ ht : t < T, A.Forced W z d' (.inr ⟨t, ht⟩)) ⟨fun t ht h1 _ => ?_, fun t ht e he hd h1 h2 _ => ?_, fun t ht e he hd h1 h2 => ?_, fun t ht hd h1 h2 _ => ?_, fun t ht hd h1 h2 _ => ?_⟩
    · rintro (e | t)
      exacts [this.1 e, this.2 t.1 t.2 t.2]
    · exact Arch.Forced.m (⟨t, ht⟩ : Fin T) 0 (Fin.last _) (by rw [z0, zn]; exact h1)
    · have hm : ∀ i, (Sum.inl e : A.Free) ∈ A.act ⟨t, ht⟩ i := fun i => (mem_act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)
      rcases h2 with h2 | h2
      · exact Arch.Forced.e (⟨t, ht⟩ : Fin T) (.inl e) (f0 _) 0 (Fin.last _) (hm _) (k0 _) (show _ from hd) h1 (by rw [z0, zn]; exact h2)
      · exact Arch.Forced.e (⟨t, ht⟩ : Fin T) (.inl e) (f1 _) (Fin.last _) 0 (hm _) (k1 _) (show _ from hd) h1 (by rw [z0, zn]; exact h2)
    · have hm : ∀ i, (Sum.inl e : A.Free) ∈ A.act ⟨t, ht⟩ i := fun i => (mem_act _ _ _).2 (Or.inl ⟨e, he, rfl⟩)
      rcases h2 with h2 | h2
      · exact Arch.Forced.s (⟨t, ht⟩ : Fin T) (.inl e) (f0 _) 0 (hm _) (k0 _) (show _ from hd) (h1 ht) (by rw [z0]; exact h2)
      · exact Arch.Forced.s (⟨t, ht⟩ : Fin T) (.inl e) (f1 _) (Fin.last _) (hm _) (k1 _) (show _ from hd) (h1 ht) (by rw [zn]; exact h2)
    · let f : A.Free := .inr ⟨⟨t, by omega⟩, Fin.last _⟩
      have hm : ∀ i, f ∈ A.act ⟨t + 1, ht⟩ i := fun i => (mem_act _ _ _).2 (Or.inr ⟨Nat.succ_pos t, rfl⟩)
      have hf : z f = h t := zn ⟨t, by omega⟩
      rcases h2 with h2 | h2
      · exact Arch.Forced.e (⟨t + 1, ht⟩ : Fin T) f (f0 _) 0 (Fin.last _) (hm _) (k0 _) (show _ from hd) (h1 (by omega)) (by rw [z0, hf]; erw [zn]; exact h2)
      · exact Arch.Forced.e (⟨t + 1, ht⟩ : Fin T) f (f1 _) (Fin.last _) 0 (hm _) (k1 _) (show _ from hd) (h1 (by omega)) (by rw [z0, hf]; erw [zn]; exact h2)
    · let f : A.Free := .inr ⟨⟨t, by omega⟩, Fin.last _⟩
      have hm : ∀ i, f ∈ A.act ⟨t + 1, ht⟩ i := fun i => (mem_act _ _ _).2 (Or.inr ⟨Nat.succ_pos t, rfl⟩)
      have hf : z f = h t := zn ⟨t, by omega⟩
      rcases h2 with h2 | h2
      · exact Arch.Forced.s (⟨t + 1, ht⟩ : Fin T) f (f0 _) 0 (hm _) (k0 _) (show _ from hd) (h1 ht) (by rw [z0, hf]; exact h2)
      · exact Arch.Forced.s (⟨t + 1, ht⟩ : Fin T) f (f1 _) (Fin.last _) (hm _) (k1 _) (show _ from hd) (h1 ht) (by rw [hf]; erw [zn]; exact h2)
  refine ⟨z, d', fun t i u w huw hE => ?_, hF', ?_⟩
  · have h1 := hw t.1 t.2 u w huw (fun e he => hE (.inl e) ((mem_act _ _ _).2 (Or.inl ⟨e, he, rfl⟩))) (fun ht => by
      have := hE (.inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩) ((mem_act _ _ _).2 (Or.inr ⟨ht, rfl⟩))
      rwa [zn] at this)
    have e1 : z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) = (h t - l t) / n t := by
      simp only [z, Sum.elim_inr, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    rw [e1, abs_div, abs_of_pos (hnR _), div_lt_iff₀ (hnR _)]; linarith
  · by_contra hne
    push Not at hne
    have : ∀ L, A.Forced W z d' L → False := by
      intro L hL
      induction hL with
      | m t k k' h => rw [hne] at h; simp at h
      | e t e i k k' _ _ _ _ h _ => rw [hne (.inr ⟨t, k'⟩)] at h; simp at h
      | s t e i k _ _ _ _ h _ => rw [hne e] at h; simp at h
    exact this (.inr ⟨0, hT⟩) (hF' _)

/-- the same with all tiers explained downwards -/
theorem path_unsafe (hT : 0 < T) (W : ℝ) (v : ε → ℝ) (l h : ℕ → ℝ) (d : ℕ → ε → Prop)
    (hw : ∀ t < T, ∀ u w : ℝ, u < w → (∀ e ∈ ext t, u ≤ v e ∧ v e ≤ w) → (0 < t → u ≤ h (t - 1) ∧ h (t - 1) ≤ w) → |h t - l t| < n t * (w - u))
    (hF : ∀ cE cT, PStrict T ext W v l h d cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t) :
    ∃ (z : (path T n ext hn h0 hext).Free → ℝ) (d : Fin T → (path T n ext hn h0 hext).Free → Prop),
      (path T n ext hn h0 hext).Kin z ∧ (∀ l, (path T n ext hn h0 hext).Forced W z d l) ∧ ∃ f, z f ≠ 0 :=
  path_unsafeU hT W v l h d (fun _ => True) hw (fun cE cT C => hF cE cT ⟨C.m, C.e, C.s, fun t ht => C.eU t ht trivial⟩)
end
end EL.Gen
