-- Refutation: tier 0 is not driven by a form.
import EnzymeLoadingLean.Statement
open EL.Gen
theorem refute : ¬ decide (Sum.inr ⟨0, 1⟩ ∈ pathAct 2 (fun _ => 1) extKP 0) = true := by decide +kernel
