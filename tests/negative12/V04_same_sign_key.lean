-- Fail-closed (Phase 12): the chain entries are only for keys with opposite signs (entryOK requires s₁ ≠ s₂).
import EnzymeLoadingLean.VxSem4
open EL EL.Vx
example : entryOK [] [] [] (true, true, true, false) [] = true := by decide
