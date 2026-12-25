-- Positive (Phase 44): Theorem S151 for a cascade of five dual cycles.
import EnzymeLoadingLean.CascadeMain
open EL.Network EL.Cascade
theorem positive (k : Reaction 5 (fun _ => 2) → ℝ) (x : Species 5 (fun _ => 2) → ℝ) (h : (net 5 (fun _ => 2)).PosSteadyState k x)
    (hl : LoadingLE cascade 5 (fun _ => 2) x (1 / Wst 5 (fun _ => 2))) :
    StableSign ((net 5 (fun _ => 2)).jac k x) (net 5 (fun _ => 2)).rank :=
  S151 5 (fun _ => 2) (by norm_num) (fun _ => by norm_num) k x h hl
