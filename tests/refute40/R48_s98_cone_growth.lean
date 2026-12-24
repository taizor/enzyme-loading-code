-- Refutation (Phase 40): the level-1 cone must grow with the tier (D = 2 Π - 1 → 2 (n + 1) Π - 1): with the target
-- cone of the same D some stored letter leaves it.
import EnzymeLoadingLean.S98Def
open EL EL.S98
set_option maxRecDepth 100000 in
theorem refute : ¬ ((List.range 12).all (fun i => (L1 Da).all (fun ψ =>
    onL1 Da (pullL 1 (TierDB.midL.getD i []) ψ)))) = true := by decide +kernel
