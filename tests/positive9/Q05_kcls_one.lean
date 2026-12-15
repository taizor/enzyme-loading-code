-- Positive (Phase 09): the K row test of the first K class, rechecked in isolation.
import EnzymeLoadingLean.KPCov
open EL.KPCov
example : kclsOK 0 = true := by decide +kernel
