-- Refutation (Phase 41): D = n₀ + 1 at the start is too small: the first letter 470 fails on that cone.
import EnzymeLoadingLean.S140Def
open EL EL.S98 EL.S140
theorem refute : ¬ onR2G iWe Dm (fun y => .fac 0 (EL.Deriv.entryP (TierDB.midL.getD 470 []) 0 y)) = true := by
  decide +kernel
