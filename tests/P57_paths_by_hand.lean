-- Positive: the enzymes of the networks of Theorems 20, 22, 23, written by hand.
import EnzymeLoadingLean.Statement
open EL.Gen
abbrev two : ℕ → ℕ := fun _ => 2
-- the enzymes of every step of tier t: the external ones of `extS`, and the top form of tier t - 1
theorem act (T S O E h1 h2 h3 h4) : ∀ t i, (shared T S O E two h1 h2 h3 h4).act t i = pathAct T two (extS T S O E) t := fun _ _ => rfl
-- Theorem 20: the shared phosphatase on every tier, the kinase on tier 0 only; no own phosphatases exist
theorem positive20 (T t : ℕ) : (∀ e, e ∈ extS T (fun _ => True) (fun _ => False) True t ↔ e = .inl () ∨ (t = 0 ∧ e = .inr (.inr ⟨(), trivial⟩))) := by
  rintro (e | ⟨s, hs⟩ | ⟨x, hx⟩)
  · simp [extS]
  · exact hs.elim
  · simp [extS]
-- Theorem 23: the shared kinase on every tier, the phosphatase s on tier s only; no other enzyme exists
theorem positive23 (T t : ℕ) : (∀ e, e ∈ extS T (fun _ => True) (fun _ => True) False t ↔ e = .inl () ∨ ∃ s : Fin T, s.1 = t ∧ e = .inr (.inl ⟨s, trivial⟩)) := by
  rintro (e | ⟨s, hs⟩ | ⟨x, hx⟩)
  · simp [extS]
  · simp only [extS, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq]
    exact ⟨fun h => ⟨s, h, rfl⟩, fun ⟨u, h, h'⟩ => h' ▸ h⟩
  · exact hx.elim
-- Theorem 22, four tiers, K on the tiers 1 and 2: K is not on the tiers 0 and 3; the kinase of tier 0 is on tier 0 only
theorem positive22 (t : ℕ) : (.inl () ∈ extS 4 (fun t => t = 1 ∨ t = 2) (fun _ => True) (0 < 1) t ↔ t = 1 ∨ t = 2) ∧
    (.inr (.inr ⟨(), one_pos⟩) ∈ extS 4 (fun t => t = 1 ∨ t = 2) (fun _ => True) (0 < 1) t ↔ t = 0) := by simp [extS]
