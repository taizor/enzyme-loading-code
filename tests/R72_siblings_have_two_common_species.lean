-- Refutation: the siblings cannot be joined at the phosphatase alone, because their kinase is common, too.
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : ¬ (netSib n hn).Joint {1} {2} (.inl 2) := by
  rintro ⟨_, h, _⟩
  have := h (.inr ⟨0, Fin.last _⟩) (Or.inr ⟨1, by simp, ⟨0, hn 1⟩, Finset.mem_insert_self _ _⟩) (Or.inr ⟨2, by simp, ⟨0, hn 2⟩, Finset.mem_insert_self _ _⟩)
  cases this
