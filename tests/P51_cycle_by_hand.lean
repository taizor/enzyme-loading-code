-- Positive: the 2-site cycle read off by hand: 3 forms, 4 complexes, the enzymes K and P, and the reactions of the P-complex of
-- the first rung: P + S0 <-> C <-> P + S1.
import EnzymeLoadingLean.NSiteNet
open EL.Cascade
abbrev n2 : ℕ → ℕ := fun _ => 2
def c : cset 1 n2 := ⟨⟨0, 0, 2⟩, by decide⟩
def f (k : ℕ) (h : (⟨0, k⟩ : Σ _ : ℕ, ℕ) ∈ fset 1 n2) : Species 1 n2 := .F ⟨⟨0, k⟩, h⟩
theorem positive1 : (fset 1 n2).card = 3 ∧ (cset 1 n2).card = 4 ∧ enzymes 1 n2 = {.K, .P} := by decide +kernel
theorem positive2 : lhs (c, 0) = [.P, f 0 (by decide)] ∧ rhs (c, 0) = [.C c] ∧ lhs (c, 2) = [.C c] ∧ rhs (c, 2) = [.P, f 1 (by decide)] := by
  decide +kernel
