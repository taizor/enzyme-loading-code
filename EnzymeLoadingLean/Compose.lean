/-
  **Theorem 12 (composition)** and its consequences for shared enzymes.

  `glue`: two parts of a network that have one free species f in common, a form or an external enzyme, have a certificate together if each has one.
  Proof.  Let z pass the test on both parts.  Let c₂ be the laws that the rules explain inside T₂ alone.
    * If c₂ contains f, all laws of T₂ are explained inside T₂, so z = 0 on T₂ and z_f = 0; then T₂ explains nothing in T₁, and z = 0 on T₁.
    * If not, T₂ does not help to explain f, so the laws of T₁ are explained inside T₁, z = 0 on T₁ and z_f = 0; then f explains nothing in T₂, and z = 0 on T₂.
  No determinant is expanded, and no certificate with a clamped input is needed.
-/
import EnzymeLoadingLean.Gen

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-- the laws explained inside T -/
def Inner (A : Arch τ ε) (W : ℝ) (T : Finset τ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (f : A.Free) : Prop := ∀ C, A.ClosedOn W T lo hi z C → C f

theorem inner_closed (W : ℝ) (T : Finset τ) (lo hi : τ → ℝ) (z : A.Free → ℝ) : A.ClosedOn W T lo hi z (Inner A W T lo hi z) where
  same t ht k k' h C hC := hC.same t ht k k' (h C hC)
  m t ht h1 h2 k C hC := hC.m t ht h1 h2 k
  e t ht i e he h h' k C hC := hC.e t ht i e he (h C hC) h' k
  s t ht i e he h h' C hC := hC.s t ht i e he (fun k => h k C hC) h'

theorem on_form (T : Finset τ) {t : τ} (ht : t ∈ T) (k) : A.On T (.inr ⟨t, k⟩) := Or.inl ⟨t, ht, k, rfl⟩
theorem on_act (T : Finset τ) {t : τ} (ht : t ∈ T) {i} {e : A.Free} (he : e ∈ A.act t i) : A.On T e := Or.inr ⟨t, ht, i, he⟩

theorem on_union (T₁ T₂ : Finset τ) (f : A.Free) : A.On (T₁ ∪ T₂) f ↔ A.On T₁ f ∨ A.On T₂ f := by
  constructor
  · rintro (⟨t, ht, k, h⟩ | ⟨t, ht, i, h⟩) <;> rcases mem_union.1 ht with ht | ht
    exacts [Or.inl (Or.inl ⟨t, ht, k, h⟩), Or.inr (Or.inl ⟨t, ht, k, h⟩), Or.inl (Or.inr ⟨t, ht, i, h⟩), Or.inr (Or.inr ⟨t, ht, i, h⟩)]
  · rintro ((⟨t, ht, k, h⟩ | ⟨t, ht, i, h⟩) | (⟨t, ht, k, h⟩ | ⟨t, ht, i, h⟩))
    exacts [Or.inl ⟨t, mem_union_left _ ht, k, h⟩, Or.inr ⟨t, mem_union_left _ ht, i, h⟩, Or.inl ⟨t, mem_union_right _ ht, k, h⟩, Or.inr ⟨t, mem_union_right _ ht, i, h⟩]

/-- **joining two parts at one free species** -/
theorem glue (W : ℝ) (T₁ T₂ : Finset τ) (f : A.Free) (hJ : A.Joint T₁ T₂ f) (H1 : A.Cert W T₁) (H2 : A.Cert W T₂) : A.Cert W (T₁ ∪ T₂) := by
  obtain ⟨hf, hone, hno⟩ := hJ
  intro z lo hi hK hlh hC
  have K1 := fun t (ht : t ∈ T₁) => hK t (mem_union_left _ ht)
  have K2 := fun t (ht : t ∈ T₂) => hK t (mem_union_right _ ht)
  have L1 := fun t (ht : t ∈ T₁) => hlh t (mem_union_left _ ht)
  have L2 := fun t (ht : t ∈ T₂) => hlh t (mem_union_right _ ht)
  have hle : ∀ t ∈ T₁ ∪ T₂, lo t ≤ hi t := fun t ht => ((hlh t ht).1 0).1.trans ((hlh t ht).1 0).2
  -- an enzyme of T₂ that belongs to T₁ is f
  have ef : ∀ t ∈ T₂, ∀ i, ∀ e ∈ A.act t i, A.On T₁ e → e = f := fun t ht i e he h => hone e h (on_act T₂ ht he)
  -- it is enough to have z = 0 on both parts
  suffices h : (∀ g, A.On T₁ g → z g = 0) ∧ ∀ g, A.On T₂ g → z g = 0 from fun g hg => ((on_union T₁ T₂ g).1 hg).elim (h.1 g) (h.2 g)
  -- if z_f = 0, T₁ alone is enough for T₁ ...
  have only1 : z f = 0 → ∀ g, A.On T₁ g → z g = 0 := fun hz => by
    refine H1 z lo hi K1 L1 (fun C H => ?_)
    have r := hC (fun g => (A.On T₁ g ∧ (C g ∨ g = f)) ∨ (¬ A.On T₁ g)) ⟨fun t ht k k' h => ?_, fun t ht h1 h2 k => ?_, fun t ht i e he h h' k => ?_, fun t ht i e he h h' => ?_⟩
    · -- the tiers of T₁ are in C, or f is one of their forms, then they have both signs
      have hT : ∀ t ∈ T₁, ∀ k, C (.inr ⟨t, k⟩) := fun t ht k => by
        rcases r _ ((on_union _ _ _).2 (Or.inl (on_form T₁ ht k))) with ⟨_, h | h⟩ | h
        · exact h
        · have b := (L1 t ht).1 k; rw [h, hz] at b
          exact H.m t ht b.1 b.2 k
        · exact absurd (on_form T₁ ht k) h
      rintro g (⟨t, ht, k, rfl⟩ | ⟨t, ht, i, he⟩)
      · exact hT t ht k
      · rcases r g ((on_union _ _ _).2 (Or.inl (on_act T₁ ht he))) with ⟨_, h | h⟩ | h
        · exact h
        · refine H.s t ht i g he (hT t ht) ?_
          have := hle t (mem_union_left _ ht)
          rw [h, hz, mul_zero, neg_zero]
          rcases le_total (lo t) 0 with h0 | h0; exacts [Or.inl ⟨le_rfl, h0⟩, Or.inr ⟨le_rfl, h0.trans this⟩]
        · exact absurd (on_act T₁ ht he) h
    · rcases mem_union.1 ht with ht | ht
      · refine Or.inl ⟨on_form T₁ ht k', Or.inl ?_⟩
        rcases h with ⟨_, h | h⟩ | h
        · exact H.same t ht k k' h
        · have b := (L1 t ht).1 k; rw [h, hz] at b
          exact H.m t ht b.1 b.2 k'
        · exact absurd (on_form T₁ ht k) h
      · exact Or.inr (hno t ht k')
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl ⟨on_form T₁ ht k, Or.inl (H.m t ht h1 h2 k)⟩, Or.inr (hno t ht k)]
    · rcases mem_union.1 ht with ht | ht
      · refine Or.inl ⟨on_form T₁ ht k, Or.inl ?_⟩
        rcases h with ⟨_, h | h⟩ | h
        · exact H.e t ht i e he h h' k
        · rw [h, hz] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
        · exact absurd (on_act T₁ ht he) h
      · exact Or.inr (hno t ht k)
    · rcases mem_union.1 ht with ht | ht
      · refine Or.inl ⟨on_act T₁ ht he, Or.inl (H.s t ht i e he (fun k => ?_) h')⟩
        rcases h k with ⟨_, h | h⟩ | h
        · exact h
        · have b := (L1 t ht).1 k; rw [h, hz] at b
          exact H.m t ht b.1 b.2 k
        · exact absurd (on_form T₁ ht k) h
      · by_cases h1 : A.On T₁ e
        · exact Or.inl ⟨h1, Or.inr (ef t ht i e he h1)⟩
        · exact Or.inr h1
  -- ... and T₂ alone for T₂
  have only2 : z f = 0 → ∀ g, A.On T₂ g → z g = 0 := fun hz => by
    refine H2 z lo hi K2 L2 (fun C H => ?_)
    have r := hC (fun g => A.On T₁ g ∨ C g) ⟨fun t ht k k' h => ?_, fun t ht h1 h2 k => ?_, fun t ht i e he h h' k => ?_, fun t ht i e he h h' => ?_⟩
    · have hT : ∀ t ∈ T₂, ∀ k, C (.inr ⟨t, k⟩) := fun t ht k => (r _ ((on_union _ _ _).2 (Or.inr (on_form T₂ ht k)))).resolve_left (hno t ht k)
      rintro g (⟨t, ht, k, rfl⟩ | ⟨t, ht, i, he⟩)
      · exact hT t ht k
      · rcases r g ((on_union _ _ _).2 (Or.inr (on_act T₂ ht he))) with h | h
        · refine H.s t ht i g he (hT t ht) ?_
          have := hle t (mem_union_right _ ht)
          rw [ef t ht i g he h, hz, mul_zero, neg_zero]
          rcases le_total (lo t) 0 with h0 | h0; exacts [Or.inl ⟨le_rfl, h0⟩, Or.inr ⟨le_rfl, h0.trans this⟩]
        · exact h
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_form T₁ ht k'), Or.inr (H.same t ht k k' (h.resolve_left (hno t ht k)))]
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_form T₁ ht k), Or.inr (H.m t ht h1 h2 k)]
    · rcases mem_union.1 ht with ht | ht
      · exact Or.inl (on_form T₁ ht k)
      · rcases h with h | h
        · rw [ef t ht i e he h, hz] at h'; rcases h' with h' | h' <;> linarith [h'.2.1]
        · exact Or.inr (H.e t ht i e he h h' k)
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_act T₁ ht he), Or.inr (H.s t ht i e he (fun k => (h k).resolve_left (hno t ht k)) h')]
  suffices hz : z f = 0 from ⟨only1 hz, only2 hz⟩
  have I2 := inner_closed W T₂ lo hi z
  by_cases hc : Inner A W T₂ lo hi z f
  · -- f is explained inside T₂
    have hf2 : A.On T₂ f := hc _ ⟨fun t ht _ k' _ => on_form T₂ ht k', fun t ht _ _ k => on_form T₂ ht k, fun t ht _ _ _ _ _ k => on_form T₂ ht k, fun t ht i e he _ _ => on_act T₂ ht he⟩
    refine H2 z lo hi K2 L2 (fun C H g hg => ?_) f hf2
    have r := hC (fun g => A.On T₁ g ∨ Inner A W T₂ lo hi z g) ⟨fun t ht k k' h => ?_, fun t ht h1 h2 k => ?_, fun t ht i e he h h' k => ?_, fun t ht i e he h h' => ?_⟩
    · rcases r g ((on_union _ _ _).2 (Or.inr hg)) with h | h
      · rw [hone g h hg]; exact hc C H
      · exact h C H
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_form T₁ ht k'), Or.inr (I2.same t ht k k' (h.resolve_left (hno t ht k)))]
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_form T₁ ht k), Or.inr (I2.m t ht h1 h2 k)]
    · rcases mem_union.1 ht with ht | ht
      · exact Or.inl (on_form T₁ ht k)
      · refine Or.inr (I2.e t ht i e he ?_ h' k)
        rcases h with h | h; exacts [by rw [ef t ht i e he h]; exact hc, h]
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl (on_act T₁ ht he), Or.inr (I2.s t ht i e he (fun k => (h k).resolve_left (hno t ht k)) h')]
  · -- it is not: T₂ does not help T₁
    refine H1 z lo hi K1 L1 (fun C H => ?_) f hf
    have r := hC (fun g => (A.On T₁ g ∧ C g) ∨ (¬ A.On T₁ g ∧ (C f ∨ Inner A W T₂ lo hi z g))) ⟨fun t ht k k' h => ?_, fun t ht h1 h2 k => ?_, fun t ht i e he h h' k => ?_, fun t ht i e he h h' => ?_⟩
    · exact fun g hg => ((r g ((on_union _ _ _).2 (Or.inl hg))).resolve_right (fun h => h.1 hg)).2
    · rcases mem_union.1 ht with ht | ht
      · exact Or.inl ⟨on_form T₁ ht k', H.same t ht k k' (h.resolve_right (fun h => h.1 (on_form T₁ ht k))).2⟩
      · exact Or.inr ⟨hno t ht k', (h.resolve_left (fun h => hno t ht k h.1)).2.imp id (I2.same t ht k k')⟩
    · rcases mem_union.1 ht with ht | ht
      exacts [Or.inl ⟨on_form T₁ ht k, H.m t ht h1 h2 k⟩, Or.inr ⟨hno t ht k, Or.inr (I2.m t ht h1 h2 k)⟩]
    · rcases mem_union.1 ht with ht | ht
      · exact Or.inl ⟨on_form T₁ ht k, H.e t ht i e he (h.resolve_right (fun h => h.1 (on_act T₁ ht he))).2 h' k⟩
      · refine Or.inr ⟨hno t ht k, ?_⟩
        rcases h with ⟨h, h2⟩ | ⟨h, h2⟩
        · rw [ef t ht i e he h] at h2; exact Or.inl h2
        · exact h2.imp id (fun h2 => I2.e t ht i e he h2 h' k)
    · rcases mem_union.1 ht with ht | ht
      · exact Or.inl ⟨on_act T₁ ht he, H.s t ht i e he (fun k => ((h k).resolve_right (fun h => h.1 (on_form T₁ ht k))).2) h'⟩
      · have h2 : C f ∨ Inner A W T₂ lo hi z e := by
          by_cases hcf : C f
          · exact Or.inl hcf
          · exact Or.inr (I2.s t ht i e he (fun k => (((h k).resolve_left (fun h => hno t ht k h.1)).2).resolve_left hcf) h')
        by_cases h1 : A.On T₁ e
        · have := ef t ht i e he h1; subst this
          exact Or.inl ⟨h1, h2.resolve_right hc⟩
        · exact Or.inr ⟨h1, h2⟩

theorem assembled_cert {W : ℝ} {M : Finset τ → Prop} (hM : ∀ T, M T → A.Cert W T) {T : Finset τ} (h : A.Assembled M T) : A.Cert W T := by
  induction h with
  | module h => exact hM _ h
  | join _ _ _ hJ h1 h2 => exact glue W _ _ _ hJ h1 h2

theorem on_all (f : A.Free) [Fintype τ] : A.On univ f := by
  rcases f with e | ⟨t, k⟩
  · obtain ⟨t, i, h⟩ := A.hext e; exact on_act _ (mem_univ t) h
  · exact on_form _ (mem_univ t) k

/-- the rules on all tiers, in the two forms -/
theorem closedOn_all [Fintype τ] (W : ℝ) (z : A.Free → ℝ) (lo hi : τ → ℝ) (hC : ∀ C, A.Closed W lo hi z C → ∀ l, C l) (C : A.Free → Prop) (H : A.ClosedOn W univ lo hi z C) (f : A.Free) : C f := by
  have hw : ∀ e : A.Free, Sum.elim (fun e => C (.inl e)) (fun t => ∀ k, C (.inr ⟨t, k⟩)) (A.lw e) ↔ C e := by
    rintro (e | ⟨t, k⟩); exacts [Iff.rfl, ⟨fun h => h k, fun h k' => H.same t (mem_univ t) k k' h⟩]
  have := hC (Sum.elim (fun e => C (.inl e)) (fun t => ∀ k, C (.inr ⟨t, k⟩))) ⟨fun t => H.m t (mem_univ t), fun t i e he h1 h2 => H.e t (mem_univ t) i e he ((hw e).1 h1) h2,
    fun t i e he h1 h2 => (hw e).2 (H.s t (mem_univ t) i e he h1 h2)⟩
  exact (hw f).1 (this _)

/-- **a certificate for all tiers makes the network safe** -/
theorem safe_of_cert [Fintype τ] [Fintype ε] (W : ℝ) (hW : 0 < W) (h : A.Cert W univ) : A.Safe (1 / W) :=
  safe_of W hW fun z lo hi hK hlh hatt hC f => h z lo hi (fun t _ => hK t) (fun t _ => ⟨hlh t, hatt t⟩) (fun C H f _ => closedOn_all W z lo hi hC C H f) f (on_all f)

/-- **Theorem 12 of the paper** -/
theorem Theorem12 [Fintype τ] [Fintype ε] (W : ℝ) (hW : 0 < W) (h : A.Assembled (A.Cert W) univ) : A.Safe (1 / W) := safe_of_cert W hW (assembled_cert (fun _ h => h) h)
end EL.Gen
