-- Positive (Phase 34): the pair (start 13, last generator 165) passes the Step 1 check of Proposition S139.
import EnzymeLoadingLean.S139Step1
open EL.S139
theorem positive : pairOK 13 165 = true := by decide +kernel
