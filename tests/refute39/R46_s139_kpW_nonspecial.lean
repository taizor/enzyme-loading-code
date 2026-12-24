-- Refutation (Phase 39): the margin q₁₈ − |q₁₆| − |q₁₇| ≥ W of the KP part is a property of the special last
-- generators: it fails for the last generator 165 of Step 1.
import EnzymeLoadingLean.S139Special
open EL.S139
theorem refute : ¬ kpWOK 165 = true := by decide +kernel
