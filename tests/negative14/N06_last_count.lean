-- Fail-closed (Phase 14): there are not 34 last generators into level 1.
import EnzymeLoadingLean.TailCov
open EL EL.TailCov
example : lastL.length = 34 := by decide
