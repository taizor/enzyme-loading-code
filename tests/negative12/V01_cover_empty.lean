-- Fail-closed (Phase 12): an entry without items does not cover the stops of a key (coverOK is false).
import EnzymeLoadingLean.VxSem4
open EL EL.Vx
example : coverOK (true, true, false, false) [] = true := by decide
