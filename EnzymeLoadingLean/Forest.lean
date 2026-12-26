/-
  **Theorem 7 of the paper (composition)**: a forest of tiers in which every external enzyme acts on one tier only is safe at loading 1/W,
  W > 0, W ≥ n_t - 1 for every tier.

  Any number of kinases and phosphatases may act on a tier, each on any of its steps; a form may drive several tiers, a tier may be driven by
  forms of several tiers.  `Forest`: every nonempty set S of tiers contains a tier with at most one link inside S (no cycle, directions
  forgotten).

  Proof.  Remove leaves one after the other.  A leaf t has at most one species in common with the rest: the form that makes its link.  (A
  form of a tier that was removed before cannot be common to both: that tier would have had two links.)  So the forest is put together from
  single tiers (`glue`, `tier_cert`).
-/
import EnzymeLoadingLean.Modules

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-- the certificate of a set S of tiers, if no tier outside S has two links into S -/
theorem forest_cert (W : ℝ) (hW : 0 < W) (hn : ∀ t, (A.n t : ℝ) - 1 ≤ W) (hF : A.Forest)
    (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → t = t') (m : ℕ) : ∀ S : Finset τ, S.card = m + 1 →
    (∀ w ∉ S, ∀ k k' t t', t ∈ S → t' ∈ S → A.Drives w k t → A.Drives w k' t' → t = t') → A.Cert W S := by
  have one : ∀ t, A.Cert W {t} := fun t => tier_cert W hW t (fun i k h => hF.self t k ⟨i, h⟩) (hn t)
  induction m with
  | zero => intro S hS _; obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hS; exact one t
  | succ m ih =>
    intro S hS hout
    obtain ⟨t, ht, hl⟩ := hF.leaf S (Finset.card_pos.1 (by omega))
    have hS' : S = S.erase t ∪ {t} := by rw [union_comm, ← insert_eq, insert_erase ht]
    have sub : ∀ u ∈ S.erase t, u ∈ S ∧ u ≠ t := fun u hu => ⟨mem_of_mem_erase hu, ne_of_mem_erase hu⟩
    -- the link of t is the only one between t and the rest
    have H := ih (S.erase t) (by rw [card_erase_of_mem ht]; omega) (fun w hw k k' u u' hu hu' d d' => by
      by_cases hwt : w = t
      · subst hwt
        have := hl (⟨w, k⟩, u) (⟨w, k'⟩, u') d d' ht (sub u hu).1 ht (sub u' hu').1 (Or.inl rfl) (Or.inl rfl)
        exact congrArg Prod.snd this
      · exact hout w (fun h => hw (mem_erase.2 ⟨hwt, h⟩)) k k' u u' (sub u hu).1 (sub u' hu').1 d d')
    -- a common species is a form that makes a link of t inside S
    have com : ∀ g, A.On (S.erase t) g → A.On {t} g → ∃ l : A.Link, A.IsLink l ∧ l.1.1 ∈ S ∧ l.2 ∈ S ∧ (l.1.1 = t ∨ l.2 = t) ∧ g = .inr l.1 := by
      rintro g h1 (⟨t', h2, k, rfl⟩ | ⟨t', h2, i, h3⟩) <;> obtain rfl := mem_singleton.1 h2
      · rcases h1 with ⟨u, hu, k', h⟩ | ⟨u, hu, i, h⟩
        · cases h; exact absurd rfl (sub _ hu).2
        · exact ⟨(⟨t', k⟩, u), ⟨i, h⟩, ht, (sub u hu).1, Or.inl rfl, rfl⟩
      · rcases h1 with ⟨u, hu, k', rfl⟩ | ⟨u, hu, i', h⟩
        · exact ⟨(⟨u, k'⟩, t'), ⟨i, h3⟩, (sub u hu).1, ht, Or.inr rfl, rfl⟩
        · rcases g with e | ⟨w, k⟩
          · exact absurd (hex e u t' i' i h h3) (sub u hu).2
          · by_cases hw : w ∈ S
            · exact ⟨(⟨w, k⟩, t'), ⟨i, h3⟩, hw, ht, Or.inr rfl, rfl⟩
            · exact absurd (hout w hw k k u t' (sub u hu).1 ht ⟨i', h⟩ ⟨i, h3⟩) (sub u hu).2
    have uniq : ∀ g g', A.On (S.erase t) g → A.On {t} g → A.On (S.erase t) g' → A.On {t} g' → g = g' := fun g g' h1 h2 h3 h4 => by
      obtain ⟨l, a1, a2, a3, a4, rfl⟩ := com g h1 h2
      obtain ⟨l', b1, b2, b3, b4, rfl⟩ := com g' h3 h4
      rw [hl l l' a1 b1 a2 a3 b2 b3 a4 b4]
    by_cases hd : ∃ k, A.On (S.erase t) (.inr ⟨t, k⟩)
    · -- t drives the rest
      obtain ⟨k, hk⟩ := hd
      rw [hS', union_comm]
      refine glue W _ _ (.inr ⟨t, k⟩) ⟨on_form _ (mem_singleton_self t) k, fun g h1 h2 => uniq _ _ h2 h1 hk (on_form _ (mem_singleton_self t) k), fun u hu k' h => ?_⟩ (one t) H
      rcases h with ⟨t', h2, _, h⟩ | ⟨t', h2, i, h⟩ <;> obtain rfl := mem_singleton.1 h2
      · cases h; exact (sub _ hu).2 rfl
      · obtain ⟨l, a1, a2, a3, a4, e⟩ := com _ hk (on_form _ (mem_singleton_self t') k)
        have := hl l (⟨u, k'⟩, t') a1 ⟨i, h⟩ a2 a3 (sub u hu).1 ht a4 (Or.inr rfl)
        have e : (⟨t', k⟩ : Σ u : τ, Fin (A.n u + 1)) = l.1 := by injection e
        rw [this] at e; exact (sub u hu).2 (congrArg Sigma.fst e).symm
    · -- the rest drives t, or they have nothing in common
      rw [hS']
      obtain ⟨u, hu⟩ : (S.erase t).Nonempty := Finset.card_pos.1 (by rw [card_erase_of_mem ht]; omega)
      by_cases hc : ∃ g, A.On (S.erase t) g ∧ A.On {t} g
      · obtain ⟨g, h1, h2⟩ := hc
        exact glue W _ _ g ⟨h1, fun g' a b => uniq _ _ a b h1 h2, fun t' h3 k h => by obtain rfl := mem_singleton.1 h3; exact hd ⟨k, h⟩⟩ H (one t)
      · exact glue W _ _ (.inr ⟨u, 0⟩) ⟨on_form _ hu 0, fun g' a b => absurd ⟨g', a, b⟩ hc, fun t' h3 k h => by obtain rfl := mem_singleton.1 h3; exact hd ⟨k, h⟩⟩ H (one t)

/-- **Theorem 7 of the paper** -/
theorem Theorem7 (W : ℝ) (hW : 0 < W) (hn : ∀ t, (A.n t : ℝ) - 1 ≤ W) (hF : A.Forest)
    (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → t = t') : A.Safe (1 / W) := by
  rcases Nat.eq_zero_or_pos (univ : Finset τ).card with h | h
  · refine safe_of_cert W hW fun z lo hi _ _ _ f hf => ?_
    rcases hf with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ <;> rw [Finset.card_eq_zero.1 h] at ht <;> exact absurd ht (notMem_empty _)
  · exact safe_of_cert W hW (forest_cert W hW hn hF hex ((univ : Finset τ).card - 1) univ (by omega) (fun w hw => absurd (mem_univ w) hw))
end EL.Gen
