-- Positive: the enzymes of the new networks, written by hand.
import EnzymeLoadingLean.Statement
open EL.Gen Finset
-- siblings: tier 0 has a kinase and a phosphatase; its top form and the shared phosphatase act on the tiers 1 and 2
example (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (i) (j) (k) : (netSib n hn).act 0 i = {.inl 0, .inl 1} ∧ (netSib n hn).act 1 j = {.inr ⟨0, Fin.last _⟩, .inl 2} ∧ (netSib n hn).act 2 k = {.inr ⟨0, Fin.last _⟩, .inl 2} := ⟨rfl, rfl, rfl⟩
-- three tiers, phosphatase shared by the last two: it does not act on tier 0, which has its own one; tiers 1 and 2 have no own one
example : (.inl () : Enz 3 (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True) ∉ extS 3 (fun t => 1 ≤ t ∧ t ≤ 1 + 1) (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True 0 ∧
    (.inl () : Enz 3 (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True) ∈ extS 3 (fun t => 1 ≤ t ∧ t ≤ 1 + 1) (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True 1 ∧
    (.inl () : Enz 3 (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True) ∈ extS 3 (fun t => 1 ≤ t ∧ t ≤ 1 + 1) (fun t => ¬ (1 ≤ t ∧ t ≤ 1 + 1)) True 2 ∧
    ∀ s : {s : Fin 3 // ¬ (1 ≤ s.1 ∧ s.1 ≤ 1 + 1)}, s.1 = 0 := by
  refine ⟨by simp [extS], by simp [extS], by simp [extS], fun ⟨s, h⟩ => ?_⟩
  apply Fin.ext
  have := s.2; simp only [Fin.val_zero]; omega
