-- Refutation: only the top form drives the next tier (form 1 of a dual cycle does not).
import EnzymeLoadingLean.TwoThresholds
open EL.Gen
theorem refute : ¬ decide (Sum.inr ⟨0, 1⟩ ∈ pathAct 2 (fun _ => 2) ext24 1) = true := by decide +kernel
