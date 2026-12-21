-- Refutation (Phase 23): the two-tier bound a = n_1 (n_0 + 2) − 1 of Theorem S47 alone does not pass every closed
-- generator pair (first 15, last 175, level 2); the bound of the ambient three-tier path is what makes one test enough.
import EnzymeLoadingLean.Short2O
theorem refute : ¬ EL.allNonneg (EL.Short.val2G [(2, []), (1, [1]), (3, [0, 1]), (1, [1, 1])] 0 1 15 175 2) = true := by
  decide +kernel
