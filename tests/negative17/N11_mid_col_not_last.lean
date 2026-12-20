-- Fail-closed (Phase 17): the simplification of S57 rests on the exact coincidence of final columns; the middle letter
-- 0's final entries are not those of the last letter 0 (they are those of another last letter).
import EnzymeLoadingLean.S57
set_option maxRecDepth 20000 in
example : EL.S57.colR (EL.Cone.letterOf 1 0) = EL.S57.colR (EL.Cone.letterOf 2 0) := by decide
