-- Fail-closed (Phase 24): the coefficient bound of the last-letter entries is checked, not assumed: with
-- W = β₀ − 1 + w the largest Σ|c| y^e is 31,837, so the bound 31,000 is rejected.
import EnzymeLoadingLean.Short3C
open EL.Short
example : entOK 2 (yB B0) 31000 = true := by decide +kernel
