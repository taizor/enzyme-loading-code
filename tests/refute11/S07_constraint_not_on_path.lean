-- Refutation (Phase 11, B3): Z ≥ Π is not a valid path constraint (only Π ≤ 2Z is, `Zhalf`): n ≡ 1, t = 0 gives
-- Π₀ = 2, Z₀ = 1.
import EnzymeLoadingLean.ULowDom
open EL EL.Path
theorem refute : ¬ ∀ (n : ℕ → ℝ), (∀ s, 1 ≤ n s) → ∀ t, PiT n t ≤ ZT n t := by
  intro h
  have := h (fun _ => 1) (fun _ => le_rfl) 0
  obtain ⟨hP, -, hZ⟩ := XZ_init (fun _ => (1 : ℝ))
  rw [hP, hZ] at this; norm_num at this
