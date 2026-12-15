-- Positive (Phase 08, A2): without carry the key sum evaluates to the product (x₀^7 · x₀^8 = x₀^15).
import EnzymeLoadingLean.KPolySem
open EL.LGen
example (x : Nat → ℝ) : keyEval x (7 + 8) = keyEval x 7 * keyEval x 8 :=
  keyEval_add x 7 8 (by unfold noCarry; decide)
