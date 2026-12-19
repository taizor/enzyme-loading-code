-- Fail-closed (Phase 13): no first letter of the U-only shape starts at a point of H₀ other than the three dead points.
import EnzymeLoadingLean.FFDead
open EL EL.PrefixKP
example : (List.range 79).any (fun i => (firstHint.getD i (9, 9)).1 == 0 && decide (3 ≤ (firstHint.getD i (9, 9)).2)) = true := by
  decide +kernel
