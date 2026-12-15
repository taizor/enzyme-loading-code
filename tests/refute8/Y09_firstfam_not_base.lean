-- Refutation (Phase 08, C4/G): the base-domain (C1) route does not cover all 1,716 U classes; the 24 first-family classes
-- (and the split, base4 and vertex classes) carry other labels, so applying the base certificate to them is a misuse.
import EnzymeLoadingLean.TailPart
open EL.TailPart
theorem refute : ¬ (cnt 0 = 1716 ∨ cnt 4 = 0) := by
  rw [cnt_base, cnt_firstfam]; decide
