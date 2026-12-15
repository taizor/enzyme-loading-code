-- Refutation (Phase 08, B1): X twice is not admissible (validMs), and X squared is not a local monomial; the rule is
-- not "any list of kinds".
import EnzymeLoadingLean.LGChunks.Defs
open EL.LGen
theorem refute : ¬ (validMs [0, 0] = true ∨ (monomials 1).contains [(0, 2)] = true) := by
  rintro (h | h) <;> revert h <;> decide +kernel
