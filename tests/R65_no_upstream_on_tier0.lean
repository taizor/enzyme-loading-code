-- Refutation: tier 0 is not driven by a form.
import EnzymeLoadingLean.TwoThresholds
open EL.Gen
theorem refute : ¬ decide (Sum.inr ⟨0, 1⟩ ∈ pathAct 2 (fun _ => 1) ext18 0) = true := by decide +kernel
