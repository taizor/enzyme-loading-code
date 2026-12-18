-- Refutation (Phase 11 continued, base4): X − Π ≥ 21 needs the cut t ≥ 5 (`Xq_21`): with all sizes 1, X₄ − Π₄ = 10.
import EnzymeLoadingLean.ULowDom3
open EL EL.Path
theorem refute : ¬ ∀ (n : ℕ → ℝ), (∀ s, 1 ≤ n s) → ∀ t, 21 ≤ XT n t - PiT n t := by
  intro h
  have := h (fun _ => 1) (fun _ => le_rfl) 4
  obtain ⟨hP, hX, -⟩ := XZ_init (fun _ => (1 : ℝ))
  simp only [XT_succ, PiT_succ, hP, hX] at this
  norm_num at this
