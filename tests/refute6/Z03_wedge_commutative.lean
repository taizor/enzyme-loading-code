-- Refutation (Phase 06): the exterior product is not commutative on vectors: e_0 ∧ e_1 = -(e_1 ∧ e_0).
import EnzymeLoadingLean.Transfer20
open EL.Transfer
theorem refute : ¬ ∀ I J : Finset (Fin 4), wedgeSign I J = wedgeSign J I := by decide
