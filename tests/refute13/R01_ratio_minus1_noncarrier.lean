-- Refutation (Phase 13): the C0 letters of ratio −1 are not chain carriers, which is why the dead chain needs the
-- domination of FF-DOM (B_t(−u) ≥ |u₁| + |u₂|).
import EnzymeLoadingLean.FFDead
open EL EL.Chain
theorem refute : ¬ (isCarrier ⟨0, by norm_num⟩ = true) := by decide
