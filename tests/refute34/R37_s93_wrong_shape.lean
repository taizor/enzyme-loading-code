-- Refutation (Phase 34): the level-2 block check of Lemma S93 is not vacuous: the middle letter 529 (an FC letter)
-- does not have the level-2 block of shape 1 (C1) of its map.
import EnzymeLoadingLean.S139Lev2
open EL EL.S139 EL.PrefixKP
theorem refute : ¬ blockIs2 (TierDB.midL.getD 529 []) (spec2 (dOf 25) 1) = true := by decide +kernel
