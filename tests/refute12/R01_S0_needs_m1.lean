-- Refutation (Phase 12): the extra constraint S₀ ≥ 1 of region U holds only for m ≥ 1 (S₀ = 0 at m = 0), which is why
-- m = 0 has its own region (EL.Vx.VxM0).
import EnzymeLoadingLean.VxSem2
open EL EL.Path
theorem refute : ¬ ∀ (n : ℕ → ℝ), (∀ s, 1 ≤ n s) → 1 ≤ S0r n 0 := by
  intro h
  have := h (fun _ => 1) (fun _ => le_rfl)
  simp [S0r, WSI_empty] at this; linarith
