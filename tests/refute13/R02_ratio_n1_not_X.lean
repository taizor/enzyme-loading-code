-- Refutation (Phase 13): the C0 letters of ratio n − 1 (maps 2, 5) are not X / uT letters, which is why they are
-- dominated by the X letters of ratio n with the same offset (maps 29, 32).
import EnzymeLoadingLean.FFDead
open EL EL.FF
theorem refute : ¬ (isX ⟨2, by norm_num⟩ = true ∨ isX ⟨5, by norm_num⟩ = true) := by decide
