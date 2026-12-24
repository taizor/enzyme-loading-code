-- Positive (Phase 37): the FC letter dOf 18 moved back by (0, 1) is an X map.
import EnzymeLoadingLean.S139DeadInv
open EL.S139 EL.S92 EL.PrefixKP
theorem positive : decide (subB (dOf 18) ∈ xMaps) = true := by decide +kernel
