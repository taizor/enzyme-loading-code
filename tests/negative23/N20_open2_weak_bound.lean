-- Fail-closed (Phase 23): an open two-tier generator pair needs more than W ≥ 2 n − 1: with W = 2 n_0 − 1 + w the pair
-- (middle 7, last 26) through level 1 fails.
import EnzymeLoadingLean.Short2O
example : EL.allNonneg (EL.Short.val2G [(1, []), (2, [1])] 1 0 7 26 1) = true := by decide +kernel
