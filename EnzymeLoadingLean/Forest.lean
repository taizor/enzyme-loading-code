/-
  **Theorem 7 of the paper (composition)**: a forest of tiers in which every external enzyme acts on one tier only is safe at loading 1/W,
  W > 0, W ≥ n_t - 1 for every tier.

  Any number of kinases and phosphatases may act on a tier, each on any of its steps; a form may drive several tiers, a tier may be driven by
  forms of several tiers.  `Forest`: every nonempty set S of tiers contains a tier with at most one link inside S (no cycle, directions
  forgotten).

  Proof.  Let z pass the test.  A nonzero tier t with both signs has a driving form y ≠ 0 that t does not explain by the rule (S);
  otherwise all enzymes of t lie in [-hi/ω, -lo/ω], and t is less than n (hi - lo)/ω ≤ hi - lo wide.  Any other nonzero tier is explained by
  a neighbour that is explained earlier.  Going from each nonzero tier to this neighbour never returns along the same link, which is
  impossible in a finite forest.  So z = 0.
-/
import EnzymeLoadingLean.Gen

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- the form k of tier u drives tier t -/
def Arch.Drives (u : τ) (k : Fin (A.n u + 1)) (t : τ) : Prop := ∃ i, Sum.inr ⟨u, k⟩ ∈ A.act t i

/-- a link: (⟨u, k⟩, t) with the form k of u driving t -/
abbrev Arch.Link (A : Arch τ ε) : Type := (Σ u : τ, Fin (A.n u + 1)) × τ
def Arch.IsLink (l : A.Link) : Prop := A.Drives l.1.1 l.1.2 l.2

/-- the graph of the tiers is a forest -/
structure Arch.Forest : Prop where
  self : ∀ u k, ¬ A.Drives u k u
  leaf : ∀ S : Finset τ, S.Nonempty → ∃ t ∈ S, ∀ l l' : A.Link, A.IsLink l → A.IsLink l' → l.1.1 ∈ S → l.2 ∈ S → l'.1.1 ∈ S → l'.2 ∈ S →
    (l.1.1 = t ∨ l.2 = t) → (l'.1.1 = t ∨ l'.2 = t) → l = l'

/-- a map of a finite set to itself has a nonempty set on which it is onto -/
theorem exists_onto {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α) (hS : S.Nonempty) (h : ∀ a ∈ S, f a ∈ S) : ∃ R ⊆ S, R.Nonempty ∧ R.image f = R := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases he : S.image f = S
    · exact ⟨S, Subset.rfl, hS, he⟩
    · have hs : S.image f ⊆ S := fun x hx => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; exact h a ha
      obtain ⟨R, h1, h2, h3⟩ := ih (S.image f) (hs.ssubset_of_ne he) (hS.image f) (fun a ha => mem_image_of_mem _ (hs ha))
      exact ⟨R, h1.trans hs, h2, h3⟩

variable {A}

/-- the laws explained in m rounds -/
def Rd (W : ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) : ℕ → ε ⊕ τ → Prop
  | 0, _ => False
  | m + 1, l => Rd W lo hi z m l ∨ (∃ t, l = .inr t ∧ lo t ≤ 0 ∧ 0 ≤ hi t) ∨
      (∃ t i, ∃ e ∈ A.act t i, l = .inr t ∧ Rd W lo hi z m (A.lw e) ∧ ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e))) ∨
      (∃ t i, ∃ e ∈ A.act t i, l = A.lw e ∧ Rd W lo hi z m (.inr t) ∧ ((0 ≤ z e ∧ lo t ≤ -((W + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W + 1) * z e) ≤ hi t)))

theorem Rd_closed (W : ℝ) (lo hi : τ → ℝ) (z : A.Free → ℝ) : A.Closed W lo hi z (fun l => ∃ m, Rd W lo hi z m l) where
  m t h1 h2 := ⟨1, Or.inr (Or.inl ⟨t, rfl, h1, h2⟩)⟩
  e t i e he h1 h2 := by obtain ⟨m, hm⟩ := h1; exact ⟨m + 1, Or.inr (Or.inr (Or.inl ⟨t, i, e, he, rfl, hm, h2⟩))⟩
  s t i e he h1 h2 := by obtain ⟨m, hm⟩ := h1; exact ⟨m + 1, Or.inr (Or.inr (Or.inr ⟨t, i, e, he, rfl, hm, h2⟩))⟩

/-- **Theorem 7 of the paper** -/
theorem Theorem7 (W : ℝ) (hW : 0 < W) (hn : ∀ t, (A.n t : ℝ) - 1 ≤ W) (hF : A.Forest)
    (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → t = t') : A.Safe (1 / W) := by
  classical
  refine safe_of W hW (fun z lo hi hK hlh hatt hC => ?_)
  have hall := hC _ (Rd_closed W lo hi z)
  have hlo : ∀ t, lo t ≤ hi t := fun t => (hlh t 0).1.trans (hlh t 0).2
  -- the round of a law
  let rk : ε ⊕ τ → ℕ := fun l => Nat.find (hall l)
  have rk1 : ∀ l, Rd W lo hi z (rk l) l := fun l => Nat.find_spec (hall l)
  have rk2 : ∀ l m, Rd W lo hi z m l → rk l ≤ m := fun l m h => Nat.find_min' (hall l) h
  -- how a law is explained
  have why : ∀ l, (∃ t, l = .inr t ∧ lo t ≤ 0 ∧ 0 ≤ hi t) ∨
      (∃ t i, ∃ e ∈ A.act t i, l = .inr t ∧ rk (A.lw e) < rk l ∧ ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e))) ∨
      (∃ t i, ∃ e ∈ A.act t i, l = A.lw e ∧ rk (.inr t) < rk l ∧ ((0 ≤ z e ∧ lo t ≤ -((W + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W + 1) * z e) ≤ hi t))) := by
    intro l
    have h := rk1 l
    rcases hk : rk l with _ | m
    · rw [hk] at h; exact h.elim
    · rw [hk] at h
      rcases h with h | h | ⟨t, i, e, he, h1, h2, h3⟩ | ⟨t, i, e, he, h1, h2, h3⟩
      · have := rk2 l m h; omega
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨t, i, e, he, h1, Nat.lt_succ_of_le (rk2 _ _ h2), h3⟩)
      · exact Or.inr (Or.inr ⟨t, i, e, he, h1, Nat.lt_succ_of_le (rk2 _ _ h2), h3⟩)
  let Sr : τ → ℝ → Prop := fun t y => (0 ≤ y ∧ lo t ≤ -((W + 1) * y)) ∨ (y ≤ 0 ∧ -((W + 1) * y) ≤ hi t)
  -- an external enzyme is explained by its own tier
  have hE : ∀ e t i, Sum.inl e ∈ A.act t i → Sr t (z (.inl e)) ∧ rk (.inr t) < rk (.inl e) := by
    intro e t i he
    rcases why (.inl e) with ⟨t', h, _⟩ | ⟨t', i', e', he', h, _⟩ | ⟨t', i', e', he', h, h1, h2⟩
    · cases h
    · cases h
    · rcases e' with e' | ⟨u, k⟩
      · obtain rfl : e = e' := by simpa [Arch.lw] using h
        obtain rfl := hex e t t' i i' he he'
        exact ⟨h2, h1⟩
      · cases h
  let nz : τ → Prop := fun t => ¬ (lo t = 0 ∧ hi t = 0)
  have nz_of : ∀ t k, z (.inr ⟨t, k⟩) ≠ 0 → nz t := fun t k h h' => h (by have := hlh t k; rw [h'.1, h'.2] at this; exact le_antisymm this.2 this.1)
  -- the next tier
  have next : ∀ t, nz t → ∃ (l : A.Link) (u : τ), A.IsLink l ∧ nz u ∧
      ((lo t ≤ 0 ∧ 0 ≤ hi t ∧ l.2 = t ∧ l.1.1 = u ∧ ¬ Sr t (z (.inr l.1))) ∨
       (¬ (lo t ≤ 0 ∧ 0 ≤ hi t) ∧ rk (.inr u) < rk (.inr t) ∧ ((l.2 = t ∧ l.1.1 = u) ∨ (l.1.1 = t ∧ l.2 = u ∧ Sr u (z (.inr l.1)))))) := by
    intro t ht
    by_cases hm : lo t ≤ 0 ∧ 0 ≤ hi t
    · -- a tier with both signs
      have hd : 0 < hi t - lo t := by
        rcases (hlo t).eq_or_lt with h | h
        · exact absurd ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩ ht
        · linarith
      by_contra hcon
      have hS : ∀ i, ∀ e ∈ A.act t i, Sr t (z e) := by
        rintro i (e | ⟨u, k⟩) he
        · exact (hE e t i he).1
        · by_contra h
          refine hcon ⟨(⟨u, k⟩, t), u, ⟨i, he⟩, nz_of u k (fun h0 => h ?_), Or.inl ⟨hm.1, hm.2, rfl, rfl, h⟩⟩
          simp only [Sr]; rw [h0]; exact Or.inr ⟨le_rfl, by linarith [hm.2]⟩
      have hω : 0 < W + 1 := by linarith
      have hb : ∀ i, ∀ e ∈ A.act t i, -hi t / (W + 1) ≤ z e ∧ z e ≤ -lo t / (W + 1) := by
        intro i e he
        rw [div_le_iff₀ hω, le_div_iff₀ hω]
        rcases hS i e he with ⟨a, b⟩ | ⟨a, b⟩
        · have := mul_nonneg a hω.le; constructor <;> linarith [hm.1, hm.2]
        · have := mul_nonneg (neg_nonneg.2 a) hω.le; constructor <;> linarith [hm.1, hm.2]
      obtain ⟨k, k', e1, e2⟩ := hatt t
      have hw : 0 < (hi t - lo t) / (W + 1) := div_pos hd hω
      let Z : ℕ → ℝ := fun j => if h : j < A.n t + 1 then z (.inr ⟨t, ⟨j, h⟩⟩) else 0
      have eZ : ∀ j : Fin (A.n t + 1), Z j = z (.inr ⟨t, j⟩) := fun j => dite_eq_left j.2
      have := EL.Propag.path_lt Z (A.n t) (A.hn t) ((hi t - lo t) / (W + 1)) hw (fun i hi' => by
        have h3 := hK t ⟨i, hi'⟩ (-hi t / (W + 1)) (-lo t / (W + 1)) (by rw [div_lt_div_iff_of_pos_right hω]; linarith) (hb ⟨i, hi'⟩)
        have e3 := eZ (Fin.succ ⟨i, hi'⟩); have e4 := eZ (Fin.castSucc ⟨i, hi'⟩)
        simp only [Fin.val_succ, Fin.val_castSucc] at e3 e4
        rw [e3, e4, show (hi t - lo t) / (W + 1) = -lo t / (W + 1) - -hi t / (W + 1) by ring]; exact h3) k k' (by have := k.2; omega) (by have := k'.2; omega)
      rw [eZ, eZ, ← e1, ← e2, ← mul_div_assoc, lt_div_iff₀ hω] at this
      have := mul_le_mul_of_nonneg_right (show (A.n t : ℝ) ≤ W + 1 by linarith [hn t]) hd.le
      linarith
    · -- a tier of one sign
      have hsgn : ∀ k, z (.inr ⟨t, k⟩) ≠ 0 := fun k h => hm ⟨(hlh t k).1.trans h.le, h.ge.trans (hlh t k).2⟩
      rcases why (.inr t) with ⟨t', h, h1⟩ | ⟨t', i, e, he, h, h1, h2⟩ | ⟨v, i, e, he, h, h1, h2⟩
      · cases h; exact absurd h1 hm
      · cases h
        rcases e with e | ⟨u, k⟩
        · have := (hE e t i he).2
          have h1 : rk (.inl e) < rk (.inr t) := h1
          omega
        · refine ⟨(⟨u, k⟩, t), u, ⟨i, he⟩, nz_of u k (by rcases h2 with h2 | h2; exacts [h2.2.1.ne', h2.2.1.ne]), Or.inr ⟨hm, h1, Or.inl ⟨rfl, rfl⟩⟩⟩
      · rcases e with e | ⟨u, k⟩
        · cases h
        · obtain rfl : t = u := by simpa [Arch.lw] using h
          refine ⟨(⟨t, k⟩, v), v, ⟨i, he⟩, fun h0 => hsgn k ?_, Or.inr ⟨hm, h1, Or.inr ⟨rfl, rfl, h2⟩⟩⟩
          rw [h0.1, h0.2] at h2
          have hω : 0 < W + 1 := by linarith
          rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
          · exact le_antisymm (by by_contra h'; push Not at h'; linarith [mul_pos hω h']) a
          · exact le_antisymm a (by by_contra h'; push Not at h'; linarith [mul_neg_of_pos_of_neg hω h'])
  -- no nonzero tier
  have hzero : ∀ t, ¬ nz t := by
    intro t0 h0
    haveI : Nonempty A.Link := ⟨(⟨t0, 0⟩, t0)⟩
    haveI : Nonempty τ := ⟨t0⟩
    choose! L f h1 h2 h3 using next
    obtain ⟨R, hRs, hR, him⟩ := exists_onto (univ.filter nz) f ⟨t0, by simpa using h0⟩ (fun a ha => by simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact h2 a ha)
    have hRn : ∀ t ∈ R, nz t := fun t ht => (mem_filter.1 (hRs ht)).2
    have hRf : ∀ t ∈ R, f t ∈ R := fun t ht => by rw [← him]; exact mem_image_of_mem _ ht
    obtain ⟨t, ht, hl⟩ := hF.leaf R hR
    obtain ⟨s, hs, hst⟩ := mem_image.1 (by rw [him]; exact ht : t ∈ R.image f)
    -- the ends of the link of a tier
    have ends : ∀ t ∈ R, (L t).2 = t ∧ (L t).1.1 = f t ∨ (L t).1.1 = t ∧ (L t).2 = f t := fun t ht => by
      rcases h3 t (hRn t ht) with ⟨_, _, a, b, _⟩ | ⟨_, _, a | ⟨a, b, _⟩⟩
      exacts [Or.inl ⟨a, b⟩, Or.inl a, Or.inr ⟨a, b⟩]
    have ins : ∀ t ∈ R, (L t).1.1 ∈ R ∧ (L t).2 ∈ R := fun t ht => by
      rcases ends t ht with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exacts [⟨hRf t ht, ht⟩, ⟨ht, hRf t ht⟩]
    have eq := hl (L s) (L t) (h1 s (hRn s hs)) (h1 t (hRn t ht)) (ins s hs).1 (ins s hs).2 (ins t ht).1 (ins t ht).2
      (by rcases ends s hs with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b, hst] <;> tauto) (by rcases ends t ht with ⟨a, _⟩ | ⟨a, _⟩ <;> tauto)
    have ne : ∀ l, A.IsLink l → l.1.1 ≠ l.2 := by
      rintro ⟨⟨u, k⟩, t⟩ hl' h; simp only at h; subst h; exact hF.self _ _ hl'
    have nl := ne _ (h1 t (hRn t ht))
    have hsl := h1 s (hRn s hs)
    -- both tiers use the same link: impossible
    rcases h3 s (hRn s hs) with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3⟩ <;> rcases h3 t (hRn t ht) with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3⟩ <;> rw [eq] at * <;> rw [hst] at *
    · exact nl (by rw [a4, b3])
    · rcases b3 with ⟨c, _⟩ | ⟨c, d, e⟩
      · exact nl (by rw [a4, c])
      · rw [← d, a3] at e; exact a5 e
    · rcases a3 with ⟨c, d⟩ | ⟨c, d, e⟩
      · exact nl (by rw [d, b3])
      · exact b5 e
    · have hfs : f t = s := by
        rcases a3 with ⟨c, d⟩ | ⟨c, d, _⟩ <;> rcases b3 with ⟨c', d'⟩ | ⟨c', d', _⟩
        · exact absurd (d.trans c'.symm) nl
        · rw [← d', c]
        · rw [← d', c]
        · exact absurd (c'.trans d.symm) nl
      rw [hfs] at b2; omega
  have hz : ∀ t, lo t = 0 ∧ hi t = 0 := fun t => not_not.1 (hzero t)
  rintro (e | ⟨t, k⟩)
  · obtain ⟨t, i, he⟩ := A.hext e
    have h2 := (hE e t i he).1
    simp only [Sr] at h2; rw [(hz t).1, (hz t).2] at h2
    have hω : 0 < W + 1 := by linarith
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact le_antisymm (by by_contra h'; push Not at h'; linarith [mul_pos hω h']) a
    · exact le_antisymm a (by by_contra h'; push Not at h'; linarith [mul_neg_of_pos_of_neg hω h'])
  · have := hlh t k; rw [(hz t).1, (hz t).2] at this; exact le_antisymm this.2 this.1
end EL.Gen
