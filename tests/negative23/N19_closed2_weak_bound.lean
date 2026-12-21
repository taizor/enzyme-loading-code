-- Fail-closed (Phase 23): the coefficient test of a closed two-tier generator pair is not vacuous: with W = 1 + w
-- (instead of the bound of the ambient path) the pair (first 3, last 26) through level 1 fails.
import EnzymeLoadingLean.Short2O
example : EL.allNonneg (EL.Short.val2G [(1, [])] 0 1 3 26 1) = true := by decide +kernel
