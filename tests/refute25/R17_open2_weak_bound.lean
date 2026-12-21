-- Refutation (Phase 25; replaces N20 of Phase 23): an open two-tier generator pair needs more than W ≥ 2 n − 1: with
-- W = 2 n_0 − 1 + w the pair (middle 7, last 26) through level 1 fails.
import EnzymeLoadingLean.Short2K
open EL.Short EL.Kron
theorem refute : ¬ kronOK 10 64 (evZ (ptK (WXof [(1, []), (2, [1])])) (tree2 (sL 1 0 7 1) (rL 26 1))) = true := by
  decide +kernel
