-- Positive (Phase 45): both sides of the threshold for a cascade of four dual cycles.
import EnzymeLoadingLean.Sharp
open EL.Network EL.Cascade
theorem positive_safe (k : Reaction 4 (fun _ => 2) → ℝ) (x : Species 4 (fun _ => 2) → ℝ) (h : (net 4 (fun _ => 2)).PosSteadyState k x)
    (hl : LoadingLE cascade 4 (fun _ => 2) x (1 / Wst 4 (fun _ => 2))) :
    StableSign ((net 4 (fun _ => 2)).jac k x) (net 4 (fun _ => 2)).rank :=
  Theorem25.1 4 (fun _ => 2) (by norm_num) (fun _ => by norm_num) k x h hl
theorem positive_unsafe (lam : ℝ) (h : 1 / Wst 4 (fun _ => 2) < lam) :
    ∃ k x, (net 4 (fun _ => 2)).PosSteadyState k x ∧ LoadingLE cascade 4 (fun _ => 2) x lam ∧
      ¬ StableSign ((net 4 (fun _ => 2)).jac k x) (net 4 (fun _ => 2)).rank := by
  obtain ⟨k, x, h1, h2, h3⟩ := Theorem25.2 4 (fun _ => 2) (by norm_num) (fun _ => by norm_num) lam h
  exact ⟨k, x, h1, h2, not_lt.2 h3.le⟩
