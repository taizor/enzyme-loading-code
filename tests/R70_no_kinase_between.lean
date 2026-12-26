-- Refutation: in Theorem 22 the kinase on the tiers 0 and 2 does not act on tier 1.
import EnzymeLoadingLean.TwoK
open EL.Gen
theorem refute : ¬ (.inl none ∈ TwoK.ext22 3 0 2 1) := by rw [TwoK.mem_ext22]; simp
