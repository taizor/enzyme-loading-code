-- Refutation (Phase 32): the S137-KP check is not vacuous: for the level-1 last generator 41 the reversed inequality
-- t_c - t_K1 ≥ 0 is rejected.
import EnzymeLoadingLean.S137
open EL.S92 EL.S91 EL.Kron
theorem refute : ¬ chkA (.add (colT 41 4) (negE (colT 41 5))) = true := by decide +kernel
