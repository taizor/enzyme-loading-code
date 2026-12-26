-- Refutation: in Theorem 22 the kinase on the tiers 0 and 2 does not act on tier 1.
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute : ¬ (.inl () ∈ extS 3 (fun t => t = 0 ∨ t = 2) (fun _ => True) (0 < 0) 1) := by simp [extS]
