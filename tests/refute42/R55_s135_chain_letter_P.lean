-- Refutation (Phase 42): the stop condition alone fails for the rise letter 26 (PU block): dead prefixes need the chains.
import EnzymeLoadingLean.S135RiseDef
open EL EL.S135
theorem refute : ¬ stU true blP (TierDB.midL.getD 26 []) = true := by decide +kernel
