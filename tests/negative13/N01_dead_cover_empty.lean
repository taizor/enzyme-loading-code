-- Fail-closed (Phase 13): a dead entry without items does not cover the X / uT letters and the dead first points.
import EnzymeLoadingLean.FFSem
open EL EL.FF
example : coverOKF (true, true, false, false) [] = true := by decide
