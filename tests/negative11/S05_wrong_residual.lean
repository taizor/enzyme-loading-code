-- Fail-closed (Phase 11, B2): a certificate whose residual D·p − λ·g has a negative coefficient is rejected
-- (p = g − 1 with g ≥ 0 is not certified by λ = 2).
import EnzymeLoadingLean.ULowM
open EL EL.ULowM EL.KPCov
example : certOK (merge [(1, [1])] (pc_ (-1))) [[(1, [1])]] 1 [([0], pc_ 2)] = true := by decide
