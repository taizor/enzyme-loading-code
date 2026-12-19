-- Refutation (Phase 12): the slice τ = 1 needs τ < m (E1 ≥ 1); at m = 1 the segment (1, m] is empty and E1 = 0.
import EnzymeLoadingLean.VxSem1
open EL EL.Path EL.Vx
theorem refute : ¬ ∀ (n : ℕ → ℝ), (∀ s, 1 ≤ n s) → 1 ≤ E1 n 1 1 := by
  intro h
  have := h (fun _ => 1) (fun _ => le_rfl)
  simp [E1, WSI_empty] at this; linarith
