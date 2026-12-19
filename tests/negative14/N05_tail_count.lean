-- Fail-closed (Phase 14): there are not 145 rise generators (the tails are exactly 144 × 33).
import EnzymeLoadingLean.TailCov
open EL EL.TailCov
set_option maxRecDepth 20000 in
example : riseL.length = 145 := by decide
