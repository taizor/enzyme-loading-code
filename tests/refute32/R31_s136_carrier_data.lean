-- Refutation (Phase 32): the carrier data check of Lemma S136 is not vacuous: a map with ratio n (an X map) fails the
-- carrier test g ≤ n - 1.
import EnzymeLoadingLean.S136
open EL.S92 EL.Letters
theorem refute : ¬ (carOK ⟨0, 1, 1, 0, 0, 0⟩ = true) := by decide
