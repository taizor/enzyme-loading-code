-- Refutation (Phase 08, A2): multiplication is key addition only without carry: the keys 15 (x₀^15) and 1 (x₀) add
-- to 16 = the key of x₁, so the key sum does not evaluate to the product (x₀ = 2, x₁ = 3: 3 ≠ 2^16).
import EnzymeLoadingLean.KPolySem
open EL.LGen
theorem refute : ¬ ∀ (x : Nat → ℝ) (a b : Nat), keyEval x (a + b) = keyEval x a * keyEval x b := by
  intro h
  have := h (fun v => if v = 0 then 2 else 3) 15 1
  have e1 : keyEval (fun v => if v = 0 then (2 : ℝ) else 3) (15 + 1) = 3 := by
    rw [show 15 + 1 = 16 ^ 1 by norm_num, keyEval_pow _ 1 (by decide)]; norm_num
  have e2 : keyEval (fun v => if v = 0 then (2 : ℝ) else 3) 15 = 2 ^ 15 := by
    unfold keyEval NV; simp [Finset.prod_range_succ, dig]
  have e3 : keyEval (fun v => if v = 0 then (2 : ℝ) else 3) 1 = 2 := by
    unfold keyEval NV; simp [Finset.prod_range_succ, dig]
  rw [e1, e2, e3] at this; norm_num at this
