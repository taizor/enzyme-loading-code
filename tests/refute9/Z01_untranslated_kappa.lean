-- Refutation (Phase 09, A1): without the translation the realizable positions need not lie in the hull: one step
-- v₀ = (-1, 0) (in the hexagon) puts the top form at (-1, 0) ∉ 1·Δ₁ (slot condition of S55 fails untranslated).
import EnzymeLoadingLean.Hull
open EL.Hull
theorem refute : ¬ ∀ P : TierPos 1, Realizable 1 P → tri 1 P.kappa := by
  intro h
  have hr : Realizable 1 (positions 1 (fun _ => (-1, 0)) (fun _ => 0)) :=
    ⟨_, _, fun _ => by simp [hex], fun _ => by norm_num, rfl⟩
  have := (h _ hr).1
  simp [positions, pos] at this
  linarith
