-- Refutation (Phase 08, B2): the law wedge is not commutative: e₀ ∧ e₁ = −(e₁ ∧ e₀) ≠ e₁ ∧ e₀ (a sign-free wedge would
-- make the two equal).
import EnzymeLoadingLean.LetterGen
open EL.LGen
theorem refute : ¬ ([[(0, (1 : Int))], [(1, 1)]].foldl wedgeLaw unitL = [[(1, (1 : Int))], [(0, 1)]].foldl wedgeLaw unitL) := by
  decide +kernel
