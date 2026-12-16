-- Refutation (Phase 11, D): appending an already certified class creates a duplicate (no inflation by repeated IDs).
import EnzymeLoadingLean.ULowMAll
open EL.ULowM
theorem refute : ¬ (idsM ++ [idsM.headD 0]).Nodup := by decide +kernel
