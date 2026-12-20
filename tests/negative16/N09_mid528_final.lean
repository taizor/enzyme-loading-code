-- Fail-closed (Phase 16): the middle letter 528 has no entry into the final state (S57 treats it with the empty
-- combination); the claim that it has one is false.
import EnzymeLoadingLean.ConeCert
set_option maxRecDepth 20000 in
example : (EL.Cone.letterOf 1 528).any (fun e => e.2.1 == 19) = true := by decide
