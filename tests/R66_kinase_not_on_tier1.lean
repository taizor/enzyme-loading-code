-- Refutation: in Theorem 18 the external kinase does not act on tier 1.
import EnzymeLoadingLean.TwoThresholds
open EL.Gen
theorem refute : ¬ decide (Sum.inl 1 ∈ pathAct 2 (fun _ => 1) ext18 1) = true := by decide +kernel
