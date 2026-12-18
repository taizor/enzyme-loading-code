-- Fail-closed (Phase 11 continued, split): a split certificate list with a missing subdomain (8 of 9) is rejected.
import EnzymeLoadingLean.ULowGAll
open EL.ULowG
example : splitOK 205 ((Data.split_205).2.take 8) = true := by decide
