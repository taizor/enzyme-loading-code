-- Positive (Phase 44): the hypotheses of Theorem S151 hold for some state (three dual cycles).
import EnzymeLoadingLean.CascadeExists
open EL.Network EL.Cascade
theorem positive (hW : 0 < Wst 3 (fun _ => 2)) : ∃ k x, (net 3 (fun _ => 2)).PosSteadyState k x ∧
    LoadingLE cascade 3 (fun _ => 2) x (1 / Wst 3 (fun _ => 2)) := exists_state 3 (fun _ => 2) _ hW
