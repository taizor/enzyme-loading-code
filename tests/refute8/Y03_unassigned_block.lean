-- Refutation (Phase 08, A4): if a block that occurs is not assigned, the substituted key still carries its variable
-- (the key of y₀ is not a key in n, W only), so the used blocks must cover every occurring variable.
import EnzymeLoadingLean.KPolySem
open EL.LGen
theorem refute : ¬ (∀ k : Nat, ∀ k', substKey [] k = some k' → NW k') := by
  intro h
  have := h 256 256 rfl
  have h2 := this.2 2 (by decide) (by decide)
  revert h2; decide
