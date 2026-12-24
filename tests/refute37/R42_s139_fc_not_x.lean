-- Refutation (Phase 37): an FC letter is not itself an X map (its U map is an X map moved by (0, 1)), so the shift
-- of the stop is needed: dOf 18 is not in xMaps.
import EnzymeLoadingLean.S139DeadInv
open EL.S139 EL.S92 EL.PrefixKP
theorem refute : ¬ decide (dOf 18 ∈ xMaps) = true := by decide +kernel
