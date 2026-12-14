-- Refutation (Phase 04): the L-2 cut (lvl2, Π_{L-2}) and the L-3 cut (Π' = Π_{L-3}) are different: Π_{t+1} ≠ Π_t.
import EnzymeLoadingLean.BothParities
open EL.Path
theorem refute : ¬ ∀ (n : ℕ → ℝ) (t : ℕ), (∀ u, 1 ≤ n u) → PiT n (t + 1) = PiT n t := by
  intro h
  have h1 := h (fun _ => 1) 0 (fun _ => le_rfl)
  rw [PiT_succ] at h1
  have h2 := (XZ_bounds (fun _ => (1 : ℝ)) (fun _ => le_rfl) 0).1
  norm_num at h1; linarith
