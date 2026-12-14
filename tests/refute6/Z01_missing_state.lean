-- Refutation (Phase 06): the final state (1,1,1; 1,1,1) cannot be dropped: 19 states do not cover the equal-degree
-- bit vectors.
import EnzymeLoadingLean.Transfer20
open EL.Transfer
theorem refute : ¬ ∀ b : Bool × Bool × Bool × Bool × Bool × Bool,
    bn b.1 + bn b.2.1 + bn b.2.2.1 = bn b.2.2.2.1 + bn b.2.2.2.2.1 + bn b.2.2.2.2.2 → ∃ i : Fin 20, i ≠ 19 ∧ stateBits i = b := by
  decide
