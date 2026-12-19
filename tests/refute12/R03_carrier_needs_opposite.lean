-- Refutation (Phase 12): the carrier bound (n + 1) h(−u) + n max(−u₁, −u₂) uses opposite signs; for u = (1, 1) the
-- quantity max(−u₁, −u₂) is negative, so negPart is not a modulus there.
import EnzymeLoadingLean.Chain
open EL EL.Chain
theorem refute : ¬ ∀ u : EL.Support.Row, 0 ≤ EL.Chain.negPart u := by
  intro h
  have := h (1, 1)
  simp [EL.Chain.negPart] at this; linarith
