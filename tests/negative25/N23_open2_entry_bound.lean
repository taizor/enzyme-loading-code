-- Fail-closed (Phase 25): the coefficient bound of the middle-letter entries in the open two-tier test is checked:
-- the bound 1,000 is rejected.
import EnzymeLoadingLean.Short2K
open EL.Short
example : entOK 1 (yB B2O) 1000 = true := by decide +kernel
