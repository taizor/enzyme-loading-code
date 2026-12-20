-- Fail-closed (Phase 16): a first letter can reach the final level (state 19) directly (first letter 62), so a closed
-- word can be at level 3 after one tier; S58 treats this cut with the sign of the entries f → final (fin1_ok).
import EnzymeLoadingLean.ConeCert
example : (EL.Cone.letterOf 0 62).all (fun e => e.2.1 != 19) = true := by decide
