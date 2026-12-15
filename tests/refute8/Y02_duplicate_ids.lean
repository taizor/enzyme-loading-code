-- Refutation (Phase 08, A4): an assignment with a repeated variable (y₀ := 0 and y₀ := n) is not admissible.
import EnzymeLoadingLean.KPolySem
open EL.LGen
theorem refute : ¬ AsgOK [(2, 1), (2, 0)] := by
  intro h; have := h.1; simp at this
