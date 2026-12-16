-- Refutation (Phase 11, B3): X − Π ≥ 1 needs t ≥ 1 (`Xq_one`): at t = 0, X₀ − Π₀ = 0.
import EnzymeLoadingLean.ULowDom
open EL EL.Path
theorem refute : ¬ ∀ (n : ℕ → ℝ), (∀ s, 1 ≤ n s) → ∀ t, 1 ≤ XT n t - PiT n t := by
  intro h
  have := h (fun _ => 1) (fun _ => le_rfl) 0
  obtain ⟨hP, hX, -⟩ := XZ_init (fun _ => (1 : ℝ))
  rw [hP, hX] at this; norm_num at this
