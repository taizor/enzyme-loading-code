-- Refutation (Phase 25; replaces N19 of Phase 23): the Kronecker test of a closed two-tier generator pair is not
-- vacuous: with W = 1 + w (instead of the bound of the ambient path) the pair (first 3, last 26) through level 1 fails.
import EnzymeLoadingLean.Short2K
open EL.Short EL.Kron
theorem refute : ¬ kronOK 10 64 (evZ (ptK (WXof [(1, [])])) (tree2 (sL 0 1 3 1) (rL 26 1))) = true := by
  decide +kernel
