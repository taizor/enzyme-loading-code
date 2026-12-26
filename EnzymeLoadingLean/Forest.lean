/-
  **Forests of modules** (Theorems 7 and 12 of the paper, Corollary 27).

  β t is the module of tier t.  Remove leaves of the graph of the modules one after the other.  A leaf b has at most one species in common with the rest: the form that makes its link.  (A form of
  a module that was removed before cannot be common to both: that module would have had two links.)  So the network is put together from the modules, each time at one
  species (`glue`).  Theorem 7 is the case of one tier per module (`tier_cert`).
-/
import EnzymeLoadingLean.Modules

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε B : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] [DecidableEq B] {A : Arch τ ε}

/-- the tiers of the modules in S -/
def fib (β : τ → B) (S : Finset B) : Finset τ := univ.filter fun t => β t ∈ S
omit [DecidableEq τ] [Fintype ε] [DecidableEq ε] in
theorem mem_fib {β : τ → B} {S : Finset B} {t : τ} : t ∈ fib β S ↔ β t ∈ S := by simp [fib]

/-- the certificate of a set S of modules, if no module outside S has two links into S -/
theorem forest_cert (β : τ → B) (hs : ∀ b, ∃ t, β t = b) (W : ℝ) (hF : A.ModuleForest β) (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → β t = β t')
    (H1 : ∀ b, A.Cert W (fib β {b})) (m : ℕ) : ∀ S : Finset B, S.card = m + 1 →
    (∀ w, β w ∉ S → ∀ w', β w' = β w → ∀ k k' t t', β t ∈ S → β t' ∈ S → A.Drives w k t → A.Drives w' k' t' → β t = β t') → A.Cert W (fib β S) := by
  induction m with
  | zero => intro S hS _; obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hS; exact H1 b
  | succ m ih =>
    intro S hS hout
    obtain ⟨b, hb, hl⟩ := hF S (Finset.card_pos.1 (by omega))
    have hS' : fib β S = fib β (S.erase b) ∪ fib β {b} := by
      ext t; simp only [mem_union, mem_fib, mem_erase, mem_singleton]
      constructor
      · intro h; by_cases e : β t = b; exacts [Or.inr e, Or.inl ⟨e, h⟩]
      · rintro (h | h); exacts [h.2, h ▸ hb]
    have sub : ∀ u ∈ fib β (S.erase b), β u ∈ S ∧ β u ≠ b := fun u hu => ⟨mem_of_mem_erase (mem_fib.1 hu), ne_of_mem_erase (mem_fib.1 hu)⟩
    have inb : ∀ u ∈ fib β {b}, β u = b := fun u hu => mem_singleton.1 (mem_fib.1 hu)
    have H := ih (S.erase b) (by rw [card_erase_of_mem hb]; omega) (fun w hw w' hw' k k' u u' hu hu' d d' => by
      have a := mem_erase.1 hu; have a' := mem_erase.1 hu'
      by_cases hwt : β w = b
      · exact (hl (⟨w, k⟩, u) (⟨w', k'⟩, u') d d' (hwt ▸ hb) a.2 (hw' ▸ hwt ▸ hb) a'.2 (fun h => a.1 (h.symm.trans hwt)) (fun h => a'.1 (h.symm.trans (hw'.trans hwt))) (Or.inl hwt) (Or.inl (hw'.trans hwt))).2
      · exact hout w (fun h => hw (mem_erase.2 ⟨hwt, h⟩)) w' hw' k k' u u' a.2 a'.2 d d')
    -- a common species is a form that makes a link of b inside S
    have com : ∀ g, A.On (fib β (S.erase b)) g → A.On (fib β {b}) g → ∃ l : A.Link, A.IsLink l ∧ β l.1.1 ∈ S ∧ β l.2 ∈ S ∧ β l.1.1 ≠ β l.2 ∧ (β l.1.1 = b ∨ β l.2 = b) ∧ g = .inr l.1 := by
      rintro g h1 (⟨t', h2, k, rfl⟩ | ⟨t', h2, i, h3⟩) <;> have h2 := inb _ h2
      · rcases h1 with ⟨u, hu, k', h⟩ | ⟨u, hu, i, h⟩
        · cases h; exact absurd h2 (sub _ hu).2
        · exact ⟨(⟨t', k⟩, u), ⟨i, h⟩, h2 ▸ hb, (sub u hu).1, fun h => (sub u hu).2 (h.symm.trans h2), Or.inl h2, rfl⟩
      · rcases h1 with ⟨u, hu, k', rfl⟩ | ⟨u, hu, i', h⟩
        · exact ⟨(⟨u, k'⟩, t'), ⟨i, h3⟩, (sub u hu).1, h2 ▸ hb, fun h => (sub u hu).2 (h.trans h2), Or.inr h2, rfl⟩
        · rcases g with e | ⟨w, k⟩
          · exact absurd ((hex e u t' i' i h h3).trans h2) (sub u hu).2
          · by_cases hw : β w ∈ S
            · by_cases hwb : β w = b
              · exact ⟨(⟨w, k⟩, u), ⟨i', h⟩, hw, (sub u hu).1, fun h => (sub u hu).2 (h.symm.trans hwb), Or.inl hwb, rfl⟩
              · exact ⟨(⟨w, k⟩, t'), ⟨i, h3⟩, hw, h2 ▸ hb, fun h => hwb (h.trans h2), Or.inr h2, rfl⟩
            · exact absurd ((hout w hw w rfl k k u t' (sub u hu).1 (h2 ▸ hb) ⟨i', h⟩ ⟨i, h3⟩).trans h2) (sub u hu).2
    have uniq : ∀ g g', A.On (fib β (S.erase b)) g → A.On (fib β {b}) g → A.On (fib β (S.erase b)) g' → A.On (fib β {b}) g' → g = g' := fun g g' h1 h2 h3 h4 => by
      obtain ⟨l, a1, a2, a3, a4, a5, rfl⟩ := com g h1 h2
      obtain ⟨l', b1, b2, b3, b4, b5, rfl⟩ := com g' h3 h4
      rw [(hl l l' a1 b1 a2 a3 b2 b3 a4 b4 a5 b5).1]
    by_cases hd : ∃ t ∈ fib β {b}, ∃ k, A.On (fib β (S.erase b)) (.inr ⟨t, k⟩)
    · -- a form of b drives the rest
      obtain ⟨t, ht, k, hk⟩ := hd
      rw [hS', union_comm]
      refine glue W _ _ (.inr ⟨t, k⟩) ⟨on_form _ ht k, fun g h1 h2 => uniq _ _ h2 h1 hk (on_form _ ht k), fun u hu k' h => ?_⟩ (H1 b) H
      have e := uniq _ _ (on_form _ hu k') h hk (on_form _ ht k)
      cases e; exact (sub _ hu).2 (inb _ ht)
    · -- the rest drives b, or they have nothing in common
      rw [hS']
      obtain ⟨c, hc⟩ : (S.erase b).Nonempty := Finset.card_pos.1 (by rw [card_erase_of_mem hb]; omega)
      obtain ⟨u, hu⟩ := hs c
      by_cases hc' : ∃ g, A.On (fib β (S.erase b)) g ∧ A.On (fib β {b}) g
      · obtain ⟨g, h1, h2⟩ := hc'
        exact glue W _ _ g ⟨h1, fun g' a b => uniq _ _ a b h1 h2, fun t' h3 k h => hd ⟨t', h3, k, h⟩⟩ H (H1 b)
      · exact glue W _ _ (.inr ⟨u, 0⟩) ⟨on_form _ (mem_fib.2 (hu ▸ hc)) 0, fun g' a b => absurd ⟨g', a, b⟩ hc', fun t' h3 k h => hd ⟨t', h3, k, h⟩⟩ H (H1 b)

/-- a forest of modules with certificates has a certificate -/
theorem moduleForest_cert (β : τ → B) (W : ℝ) (hF : A.ModuleForest β) (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → β t = β t')
    (H1 : ∀ t, A.Cert W (univ.filter fun u => β u = β t)) : A.Cert W univ := by
  -- only the modules with a tier
  let β' : τ → {b // ∃ t, β t = b} := fun t => ⟨β t, t, rfl⟩
  have e : ∀ t t', β' t = β' t' ↔ β t = β t' := fun t t' => Subtype.mk_eq_mk
  have hF' : A.ModuleForest β' := fun S hS => by
    have m : ∀ t, β' t ∈ S ↔ β t ∈ S.map (Function.Embedding.subtype _) := fun t => by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, h, h'⟩ => (Subtype.ext h' : a = β' t) ▸ h⟩
    obtain ⟨b, hb, h⟩ := hF (S.map (Function.Embedding.subtype _)) (hS.map)
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    refine ⟨b, hb', fun l l' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
    have q : ∀ t, β' t = b ↔ β t = b.1 := fun t => ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    rw [q, q] at h9 h10
    obtain ⟨r1, r2⟩ := h l l' h1 h2 ((m _).1 h3) ((m _).1 h4) ((m _).1 h5) ((m _).1 h6) (fun h => h7 ((e _ _).2 h)) (fun h => h8 ((e _ _).2 h)) h9 h10
    exact ⟨r1, (e _ _).2 r2⟩
  rcases Nat.eq_zero_or_pos (univ : Finset τ).card with h | h
  · intro z lo hi _ _ _ f hf
    rcases hf with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ <;> rw [Finset.card_eq_zero.1 h] at ht <;> exact absurd ht (notMem_empty _)
  · obtain ⟨t0, -⟩ := Finset.card_pos.1 h
    have key := forest_cert β' (fun b => by obtain ⟨b, t, rfl⟩ := b; exact ⟨t, rfl⟩) W hF' (fun e t t' i i' h h' => Subtype.ext (hex e t t' i i' h h')) (fun b => by
      obtain ⟨b, t, rfl⟩ := b
      have : fib β' {⟨β t, t, rfl⟩} = univ.filter fun u => β u = β t := by ext u; rw [mem_fib, mem_singleton]; simp [β']
      rw [this]; exact H1 t) ((univ.image β').card - 1) (univ.image β') (by have := Finset.card_pos.2 ⟨_, mem_image_of_mem β' (mem_univ t0)⟩; omega) (fun w hw => absurd (mem_image_of_mem _ (mem_univ w)) hw)
    have u : fib β' (univ.image β') = univ := by ext t; simp only [mem_fib, mem_univ, iff_true]; exact mem_image_of_mem _ (mem_univ t)
    rwa [u] at key

/-- **Theorem 7 of the paper** -/
theorem Theorem7 (W : ℝ) (hW : 0 < W) (hn : ∀ t, (A.n t : ℝ) - 1 ≤ W) (hF : A.Forest)
    (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → t = t') : A.Safe (1 / W) := by
  refine safe_of_cert W hW (moduleForest_cert id W (fun S hS => ?_) hex (fun t => ?_))
  · obtain ⟨t, ht, h⟩ := hF.leaf S hS
    exact ⟨t, ht, fun l l' a1 a2 a3 a4 a5 a6 _ _ a7 a8 => by rw [h l l' a1 a2 a3 a4 a5 a6 a7 a8]; exact ⟨rfl, rfl⟩⟩
  · rw [show (univ.filter fun u => id u = id t) = {t} by ext u; simp]
    exact tier_cert W hW t (fun i k h => hF.self t k ⟨i, h⟩) (hn t)

/-- **Theorem 12 of the paper for forests of modules**, with the exact threshold -/
theorem Theorem12_forest (β : τ → B) (W : ℝ) (hW : 0 < W) (hF : A.ModuleForest β) (hex : ∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → β t = β t')
    (hM : ∀ t, A.Module W (univ.filter fun u => β u = β t)) : A.Safe (1 / W) ∧ (A.Connected → A.Attains W → A.Exact W) :=
  exact_of_cert W hW (moduleForest_cert β W hF hex (fun t => module_cert W hW _ (hM t)))
end EL.Gen
