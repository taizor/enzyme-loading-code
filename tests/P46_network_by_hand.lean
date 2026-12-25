-- Positive (Phase 44): the network for T = 3, n = 1 read off by hand: 6 forms, 8 complexes, 4 enzymes, and the reactions of
-- the complex of tier 1 with the upstream kinase: F(0,1) + F(1,0) <-> C <-> F(0,1) + F(1,1).
import EnzymeLoadingLean.CascadeNet
open EL.Cascade
abbrev n1 : ℕ → ℕ := fun _ => 1
def c : cset 3 n1 := ⟨⟨1, 0, 0⟩, by decide⟩
def f (t k : ℕ) (h : (⟨t, k⟩ : Σ _ : ℕ, ℕ) ∈ fset 3 n1) : Species 3 n1 := .F ⟨⟨t, k⟩, h⟩
theorem positive1 : (fset 3 n1).card = 6 ∧ (cset 3 n1).card = 8 ∧ (enzymes 3 n1).card = 4 := by decide +kernel
theorem positive2 : lhs (c, 0) = [f 0 1 (by decide), f 1 0 (by decide)] ∧ rhs (c, 0) = [.C c] ∧
    lhs (c, 2) = [.C c] ∧ rhs (c, 2) = [f 0 1 (by decide), f 1 1 (by decide)] := by decide +kernel
theorem positive3 : ∀ r : Reaction 3 n1, lhs (rev r) = rhs r ∧ rhs (rev r) = lhs r := by decide +kernel
