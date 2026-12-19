-- Fail-closed (Phase 12): letter 1 (offset (−n, n)) does not dominate letter 3 (offset (n, −n)) on the sign pattern
-- (+, −): the domination test of the stop letters rejects it.
import EnzymeLoadingLean.VxSem3
open EL EL.Vx
example : domBy true false 3 1 = true := by decide
