-- Refutation: in Theorem 23 the phosphatase of tier 0 does not act on tier 1.
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute : ¬ (.inr (.inl ⟨0, trivial⟩) ∈ extS 2 (fun _ => True) (fun _ => True) False 1) := by simp [extS]
