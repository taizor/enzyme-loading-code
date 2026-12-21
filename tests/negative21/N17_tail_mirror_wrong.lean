-- Fail-closed (Phase 21): the mirror check of tails rejects a wrong partner (850 is the mirror of 478, not of 474).
import EnzymeLoadingLean.FFMirror
example : EL.FF.tailMir 474 850 = true := by decide +kernel
