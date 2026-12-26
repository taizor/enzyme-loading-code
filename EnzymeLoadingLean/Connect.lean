/-
  **The unsafe side passes from a part to every connected network that contains it.**

  `Wit`: numbers z on a set T of tiers and their enzymes that make every law of T forced (`GenUnsafe`); the tiers outside T are constant.
  `extend`: in a connected network the values of T extend to all species.  First all forms in T are moved by one small amount so that no
  value is 0 (every condition is a strict inequality).  Then one law after the other is added:
    * a tier t that is reached from an enzyme e gets the constant value -z_e/2, and e forces it by the rule (E);
    * an enzyme e that is reached from a tier t gets the value -z_t/(2(W+1)), and t forces it by the rule (S).
  A constant tier satisfies the kinematic condition for all values of its enzymes, so nothing has to be checked on the way.
-/
import EnzymeLoadingLean.Compose
import EnzymeLoadingLean.GenUnsafe

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network Filter Topology

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-- closed under the strict rules, between the laws in L -/
structure Strict (A : Arch τ ε) (W : ℝ) (L : ε ⊕ τ → Prop) (z : A.Free → ℝ) (d : τ → A.Free → Prop) (C : ε ⊕ τ → Prop) : Prop where
  m : ∀ t (k k' : Fin (A.n t + 1)), L (.inr t) → z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → C (.inr t)
  e : ∀ t (i : Fin (A.n t)) (k k' : Fin (A.n t + 1)), ∀ e ∈ A.act t i, (k = i.castSucc ∨ k = i.succ) → d t e → L (.inr t) → L (A.lw e) → C (A.lw e) →
    (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → C (.inr t)
  s : ∀ t (i : Fin (A.n t)) (k : Fin (A.n t + 1)), ∀ e ∈ A.act t i, (k = i.castSucc ∨ k = i.succ) → ¬ d t e → L (.inr t) → L (A.lw e) → C (.inr t) →
    (z (.inr ⟨t, k⟩) + (W + 1) * z e) * z e < 0 → C (A.lw e)

/-- the laws of the tiers in T -/
def Laws (A : Arch τ ε) (T : Finset τ) (l : ε ⊕ τ) : Prop := (∃ t ∈ T, l = .inr t) ∨ ∃ t ∈ T, ∃ i, ∃ e ∈ A.act t i, l = A.lw e

/-- a step is smaller than the spread of two of its enzymes, or 0 -/
def Step (A : Arch τ ε) (z : A.Free → ℝ) (t : τ) (i : Fin (A.n t)) : Prop := z (.inr ⟨t, i.succ⟩) = z (.inr ⟨t, i.castSucc⟩) ∨
  ∃ e ∈ A.act t i, ∃ e' ∈ A.act t i, |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < z e - z e'

/-- **a witness on T** -/
structure Wit (A : Arch τ ε) (W : ℝ) (T : Finset τ) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : Prop where
  ne : T.Nonempty
  kin : ∀ t ∈ T, ∀ i, Step A z t i
  out : ∀ t ∉ T, ∀ k k', z (.inr ⟨t, k⟩) = z (.inr ⟨t, k'⟩)
  forced : ∀ C, Strict A W (Laws A T) z d C → ∀ l, Laws A T l → C l

/-- a value outside the forms of T is not 0 -/
theorem Wit.ne0 {W : ℝ} {T : Finset τ} {z d} (H : Wit A W T z d) (f : A.Free) (hf : Laws A T (A.lw f)) (h : ∀ t ∈ T, A.lw f ≠ .inr t) : z f ≠ 0 := by
  intro h0
  have same : ∀ g : A.Free, A.lw g = A.lw f → z g = 0 := by
    rintro (e | ⟨t, k⟩) hg <;> rcases f with e' | ⟨t', k'⟩
    · obtain rfl : e = e' := by simpa [Arch.lw] using hg
      exact h0
    · cases hg
    · cases hg
    · obtain rfl : t = t' := by simpa [Arch.lw] using hg
      rw [H.out t (fun ht => h t ht rfl) k k']; exact h0
  have tl : ∀ t, Laws A T (.inr t) → .inr t = A.lw f → False ∨ t ∉ T := fun t _ e => Or.inr (fun ht => h t ht e.symm)
  -- the laws of T without the one of f are closed
  have r := H.forced (fun l => l ≠ A.lw f) ⟨fun t k k' _ h1 h2 => ?_, fun t i k k' e _ _ _ _ _ _ h1 h2 => ?_, fun t i k e _ _ _ _ _ _ h1 h2 => ?_⟩ _ hf
  · exact r rfl
  · rw [same (.inr ⟨t, k⟩) h2, zero_mul] at h1; exact lt_irrefl _ h1
  · rw [same (.inr ⟨t, k'⟩) h2, mul_zero] at h1; exact lt_irrefl _ h1
  · rw [same e h2, mul_zero] at h1; exact lt_irrefl _ h1

/-- **no value is 0 after a small move** -/
theorem Wit.move {W : ℝ} {T : Finset τ} {z d} (H : Wit A W T z d) : ∃ z', Wit A W T z' d ∧ ∀ f, Laws A T (A.lw f) → z' f ≠ 0 := by
  classical
  let c : A.Free → ℝ := fun f => if ∃ t ∈ T, A.lw f = .inr t then 1 else 0
  let p : ℝ → A.Free → ℝ := fun δ f => z f + δ * c f
  have p0 : ∀ f, p 0 f = z f := fun f => by simp [p]
  have pc : ∀ f, Continuous fun δ => p δ f := fun f => by simp only [p]; fun_prop
  have cf : ∀ t k k', c (.inr ⟨t, k⟩) = c (.inr ⟨t, k'⟩) := fun t k k' => rfl
  have neg : ∀ g : ℝ → ℝ, Continuous g → g 0 < 0 → ∀ᶠ δ in 𝓝 (0 : ℝ), g δ < 0 := fun g hg h => (hg.tendsto 0).eventually (gt_mem_nhds h)
  have E1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k k' : Fin (A.n t + 1)), z (.inr ⟨t, k⟩) * z (.inr ⟨t, k'⟩) < 0 → p δ (.inr ⟨t, k⟩) * p δ (.inr ⟨t, k'⟩) < 0 := by
    simp only [eventually_all]; intro t k k'
    exact fun h => neg (fun δ => p δ (.inr ⟨t, k⟩) * p δ (.inr ⟨t, k'⟩)) ((pc _).mul (pc _)) (by simpa only [p0] using h)
  have E2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k k' : Fin (A.n t + 1)) (e : A.Free), (z (.inr ⟨t, k⟩) + z e) * z (.inr ⟨t, k'⟩) < 0 → (p δ (.inr ⟨t, k⟩) + p δ e) * p δ (.inr ⟨t, k'⟩) < 0 := by
    simp only [eventually_all]; intro t k k' e
    exact fun h => neg (fun δ => (p δ (.inr ⟨t, k⟩) + p δ e) * p δ (.inr ⟨t, k'⟩)) (((pc _).add (pc _)).mul (pc _)) (by simpa only [p0] using h)
  have E3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (k : Fin (A.n t + 1)) (e : A.Free), (z (.inr ⟨t, k⟩) + (W + 1) * z e) * z e < 0 → (p δ (.inr ⟨t, k⟩) + (W + 1) * p δ e) * p δ e < 0 := by
    simp only [eventually_all]; intro t k e
    exact fun h => neg (fun δ => (p δ (.inr ⟨t, k⟩) + (W + 1) * p δ e) * p δ e) (((pc _).add (continuous_const.mul (pc _))).mul (pc _)) (by simpa only [p0] using h)
  have E4 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (t : τ) (i : Fin (A.n t)) (e e' : A.Free), |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < z e - z e' → |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < p δ e - p δ e' := by
    simp only [eventually_all]; intro t i e e'
    exact fun h => (neg (fun δ => |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| - (p δ e - p δ e')) (continuous_const.sub ((pc _).sub (pc _)))
      (by simpa only [p0, sub_neg] using h)).mono (fun _ h' => sub_neg.1 h')
  have E5 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ f, z f ≠ 0 → p δ f ≠ 0 := by
    simp only [eventually_all]; intro f; exact fun hf => ((pc f).tendsto 0).eventually (isOpen_ne.mem_nhds (show p 0 f ≠ 0 by rw [p0]; exact hf))
  obtain ⟨δ, ⟨⟨h1, h2, h3, h4, h5⟩, hδ⟩⟩ := (((E1.and (E2.and (E3.and (E4.and E5)))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi 0)).exists
  have hδ : 0 < δ := hδ
  have st : ∀ t (i : Fin (A.n t)), p δ (.inr ⟨t, i.succ⟩) - p δ (.inr ⟨t, i.castSucc⟩) = z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩) := fun t i => by
    simp only [p, cf t i.succ i.castSucc]; ring
  refine ⟨p δ, ⟨H.ne, fun t ht i => ?_, fun t ht k k' => ?_, fun C hC => H.forced C ⟨fun t k k' a b => hC.m t k k' a (h1 t k k' b), fun t i k k' e a b c d' f g => hC.e t i k k' e a b c d' f g ∘ h2 t k k' e,
    fun t i k e a b c d' f g => hC.s t i k e a b c d' f g ∘ h3 t k e⟩⟩, fun f hf => ?_⟩
  · rcases H.kin t ht i with h | ⟨e, he, e', he', h⟩
    · left; have := st t i; rw [h, sub_self] at this; linarith
    · right; exact ⟨e, he, e', he', by rw [st]; exact h4 t i e e' h⟩
  · simp only [p, cf t k k', H.out t ht k k']
  · by_cases hz : z f = 0
    · have hc : ∃ t ∈ T, A.lw f = .inr t := by
        by_contra h; push Not at h; exact H.ne0 f hf h hz
      simp only [p, hz, c, ite_eq_left hc]; linarith
    · exact h5 f hz

/-- a witness on all tiers -/
theorem Wit.whole {W : ℝ} {T : Finset τ} {z d} (H : Wit A W T z d) (hT : ∀ t, t ∈ T) : A.Kin z ∧ (∀ l, A.Forced W z d l) ∧ ∃ f, z f ≠ 0 := by
  have all : ∀ l, Laws A T l := by
    rintro (e | t)
    · obtain ⟨t, i, h⟩ := A.hext e; exact Or.inr ⟨t, hT t, i, _, h, rfl⟩
    · exact Or.inl ⟨t, hT t, rfl⟩
  refine ⟨fun t i u v huv hE => ?_, fun l => H.forced _ ⟨fun t k k' _ => .m t k k', fun t i k k' e he hk hd _ _ => .e t e i k k' he hk hd, fun t i k e he hk hd _ _ => .s t e i k he hk hd⟩ l (all l), ?_⟩
  · rcases H.kin t (hT t) i with r | ⟨e, he, e', he', r⟩
    · rw [r, sub_self, abs_zero]; linarith
    · linarith [(hE e he).2, (hE e' he').1]
  · obtain ⟨t, _⟩ := H.ne
    by_contra h; push Not at h
    exact H.forced (fun _ => False) ⟨fun _ _ _ _ a => by simp [h] at a, fun _ _ _ _ _ _ _ _ _ _ a _ => a, fun _ _ _ _ _ _ _ _ _ a _ => a⟩ (.inr t) (all _)

/-- the state of the extension: the laws in L have their values -/
structure Ext (A : Arch τ ε) (W : ℝ) (T : Finset τ) (L : ε ⊕ τ → Prop) (z : A.Free → ℝ) (d : τ → A.Free → Prop) : Prop where
  sub : ∀ l, Laws A T l → L l
  kin : ∀ t ∈ T, ∀ i, Step A z t i
  out : ∀ t ∉ T, ∀ k k', z (.inr ⟨t, k⟩) = z (.inr ⟨t, k'⟩)
  forced : ∀ C, Strict A W L z d C → ∀ l, L l → C l
  ne : ∀ f, L (A.lw f) → z f ≠ 0

open Classical in
/-- **one more law** -/
theorem Ext.add {W : ℝ} {T : Finset τ} {L : ε ⊕ τ → Prop} {z d} (H : Ext A W T L z d) (l' : ε ⊕ τ) (hl : ¬ L l') (v : ℝ) (hv : v ≠ 0)
    (h : ∀ C, Strict A W (fun l => L l ∨ l = l') (fun f => if A.lw f = l' then v else z f) (fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e) C → (∀ l, L l → C l) → C l') :
    ∃ z' d', Ext A W T (fun l => L l ∨ l = l') z' d' := by
  have ne : ∀ l, L l → l ≠ l' := fun l h e => hl (by rwa [e] at h)
  have old : ∀ f, L (A.lw f) → (if A.lw f = l' then v else z f) = z f := fun f hf => ite_eq_right (ne _ hf)
  have oldt : ∀ t k, L (.inr t) → (if A.lw (.inr ⟨t, k⟩) = l' then v else z (.inr ⟨t, k⟩)) = z (.inr ⟨t, k⟩) := fun t k hf => ite_eq_right (ne (.inr t) hf)
  have od : ∀ t (e : A.Free), L (.inr t) → L (A.lw e) → (if .inr t = l' then True else if A.lw e = l' then False else d t e) = d t e := fun t e h1 h2 => by
    rw [ite_eq_right (ne _ h1), ite_eq_right (ne _ h2)]
  have key : ∀ C, Strict A W (fun l => L l ∨ l = l') (fun f => if A.lw f = l' then v else z f) (fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e) C → ∀ l, L l → C l := fun C hC =>
    H.forced C ⟨fun t k k' a b => hC.m t k k' (Or.inl a) (by rw [oldt _ _ a, oldt _ _ a]; exact b),
      fun t i k k' e a b c d1 d2 g b' => hC.e t i k k' e a b (by rw [od t e d1 d2]; exact c) (Or.inl d1) (Or.inl d2) g (by rw [oldt _ _ d1, oldt _ _ d1, old _ d2]; exact b'),
      fun t i k e a b c d1 d2 g b' => hC.s t i k e a b (by rw [od t e d1 d2]; exact c) (Or.inl d1) (Or.inl d2) g (by rw [oldt _ _ d1, old _ d2]; exact b')⟩
  refine ⟨fun f => if A.lw f = l' then v else z f, fun t e => if .inr t = l' then True else if A.lw e = l' then False else d t e, ⟨fun l a => Or.inl (H.sub l a), fun t ht i => ?_, fun t ht k k' => ?_, fun C hC l hL => ?_, fun f hf => ?_⟩⟩
  · have a : ∀ k, L (A.lw (.inr ⟨t, k⟩)) := fun k => H.sub _ (Or.inl ⟨t, ht, rfl⟩)
    have b : ∀ e ∈ A.act t i, L (A.lw e) := fun e he => H.sub _ (Or.inr ⟨t, ht, i, e, he, rfl⟩)
    unfold Step; beta_reduce
    rw [old _ (a _), old _ (a _)]
    rcases H.kin t ht i with c | ⟨e, he, e', he', c⟩
    exacts [Or.inl c, Or.inr ⟨e, he, e', he', by rw [old _ (b e he), old _ (b e' he')]; exact c⟩]
  · change (if (.inr t : ε ⊕ τ) = l' then v else _) = if (.inr t : ε ⊕ τ) = l' then v else _
    rw [H.out t ht k k']
  · rcases hL with hL | rfl
    exacts [key C hC l hL, h C hC (key C hC)]
  · by_cases e : A.lw f = l'
    · simp only [ite_eq_left e]; exact hv
    · simp only [ite_eq_right e]; exact H.ne f (hf.resolve_right e)

/-- **the extension to a connected network** -/
theorem extend {W : ℝ} (hW : 0 < W) (hA : A.Connected) {T : Finset τ} {z d} (H : Wit A W T z d) : ∃ z' d', A.Kin z' ∧ (∀ l, A.Forced W z' d' l) ∧ ∃ f, z' f ≠ 0 := by
  classical
  obtain ⟨z0, H0, hne⟩ := H.move
  have grow : ∀ (m : ℕ) (L : ε ⊕ τ → Prop) z d, Ext A W T L z d → (univ.filter fun l => ¬ L l).card ≤ m → ∃ z d, Ext A W T (fun _ => True) z d := by
    intro m
    induction m with
    | zero =>
      intro L z d h hm
      have : ∀ l, L l := fun l => by
        by_contra hc
        have : l ∈ univ.filter fun l => ¬ L l := by simpa using hc
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hm)] at this; exact absurd this (notMem_empty _)
      have e : L = fun _ => True := by funext l; simpa using this l
      exact ⟨z, d, e ▸ h⟩
    | succ m ih =>
      intro L z d h hm
      by_cases hall : ∀ l, L l
      · have e : L = fun _ => True := by funext l; simpa using hall l
        exact ⟨z, d, e ▸ h⟩
      obtain ⟨t0, ht0⟩ := H.ne
      -- a law outside L next to a law in L
      have : ∃ t i, ∃ e ∈ A.act t i, ¬ (L (.inr t) ↔ L (A.lw e)) := by
        by_contra hc; push Not at hc
        exact hall (hA L ⟨_, h.sub _ (Or.inl ⟨t0, ht0, rfl⟩)⟩ hc)
      obtain ⟨t, i, e, he, hnot⟩ := this
      have less : ∀ l', ¬ L l' → (univ.filter fun l => ¬ (L l ∨ l = l')).card ≤ m := fun l' hl' => by
        have : (univ.filter fun l => ¬ (L l ∨ l = l')) ⊂ univ.filter fun l => ¬ L l := by
          refine (Finset.ssubset_iff_of_subset (fun l hl => ?_)).2 ⟨l', by simpa using hl', by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact fun h => hl (Or.inl h)
        have := Finset.card_lt_card this; omega
      have hω : 0 < W + 1 := by linarith
      by_cases ht : L (.inr t)
      · -- the enzyme is new
        have hle : ¬ L (A.lw e) := fun h' => hnot ⟨fun _ => h', fun _ => ht⟩
        have zt := h.ne (.inr ⟨t, i.castSucc⟩) ht
        obtain ⟨z', d', h'⟩ := h.add (A.lw e) hle (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W + 1))) (div_ne_zero (neg_ne_zero.2 zt) (by linarith)) (fun C hC hL => by
          have ne : (.inr t : ε ⊕ τ) ≠ A.lw e := fun e' => hle (e' ▸ ht)
          refine hC.s t i i.castSucc e he (Or.inl rfl) (by simp [ne]) (Or.inl ht) (Or.inr rfl) (hL _ ht) ?_
          rw [ite_eq_right (show A.lw (.inr ⟨t, i.castSucc⟩) ≠ A.lw e from ne), ite_eq_left rfl]
          have e1 : (z (.inr ⟨t, i.castSucc⟩) + (W + 1) * (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W + 1)))) * (-z (.inr ⟨t, i.castSucc⟩) / (2 * (W + 1))) = -(z (.inr ⟨t, i.castSucc⟩) ^ 2 / (4 * (W + 1))) := by field_simp; ring
          rw [e1]; exact neg_neg_of_pos (by positivity))
        exact ih _ _ _ h' (by convert less _ hle)
      · -- the tier is new
        have hle : L (A.lw e) := by by_contra h'; exact hnot ⟨fun h => absurd h ht, fun h => absurd h h'⟩
        have ze := h.ne e hle
        obtain ⟨z', d', h'⟩ := h.add (.inr t) ht (-z e / 2) (div_ne_zero (neg_ne_zero.2 ze) two_ne_zero) (fun C hC hL => by
          have ne : A.lw e ≠ .inr t := fun e' => ht (e' ▸ hle)
          refine hC.e t i i.castSucc i.castSucc e he (Or.inl rfl) (by simp) (Or.inr rfl) (Or.inl hle) (hL _ hle) ?_
          rw [ite_eq_right ne, ite_eq_left (show A.lw (.inr ⟨t, i.castSucc⟩) = .inr t from rfl)]
          nlinarith [mul_self_pos.2 ze])
        exact ih _ _ _ h' (by convert less _ ht)
  obtain ⟨z', d', h⟩ := grow _ (Laws A T) z0 d ⟨fun _ h => h, H0.kin, H0.out, H0.forced, hne⟩ le_rfl
  refine ⟨z', d', fun t i u v huv hE => ?_, fun l => h.forced _ ⟨fun t k k' _ => .m t k k', fun t i k k' e he hk hd _ _ => .e t e i k k' he hk hd, fun t i k e he hk hd _ _ => .s t e i k he hk hd⟩ l trivial, ?_⟩
  · have r : Step A z' t i := if ht : t ∈ T then h.kin t ht i else Or.inl (h.out t ht _ _)
    rcases r with r | ⟨e, he, e', he', r⟩
    · rw [r, sub_self, abs_zero]; linarith
    · linarith [(hE e he).2, (hE e' he').1]
  · obtain ⟨t, _⟩ := H.ne; exact ⟨.inr ⟨t, 0⟩, h.ne _ trivial⟩

end EL.Gen
