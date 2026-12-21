-- Refutation (Phase 23; Kronecker form since Phase 25): the two-tier bound a = n_1 (n_0 + 2) − 1 of Theorem S47
-- alone does not pass every closed generator pair (first 15, last 175, level 2); the bound of the ambient three-tier
-- path is what makes one test enough.
import EnzymeLoadingLean.Short2K
open EL.Short EL.Kron
theorem refute : ¬ kronOK 10 64 (evZ (ptK (WXof [(2, []), (1, [1]), (3, [0, 1]), (1, [1, 1])]))
    (tree2 (sL 0 1 15 2) (rL 175 2))) = true := by
  decide +kernel
