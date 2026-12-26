-- Refutation: in Theorems 18 to 20 the kinase of tier 0 does not act on tier 1.
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute : ¬ (.inr (.inr ⟨(), trivial⟩) ∈ extS 2 (fun _ => True) (fun _ => False) True 1) := by simp [extS]
