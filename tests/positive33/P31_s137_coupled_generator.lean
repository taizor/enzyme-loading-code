-- Positive (Phase 33): the coupled level-1 last generator 43 passes the class check of Proposition S137 (four alive
-- vectors in cone triangles and the dead check).
import EnzymeLoadingLean.S137Class
open EL.S92
theorem positive : genOK 43 = true := by decide +kernel
