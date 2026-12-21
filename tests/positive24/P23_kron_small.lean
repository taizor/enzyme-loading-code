-- Positive (Phase 24): the Kronecker test on a small polynomial: a_0 a_1 + 2 w + 3 has nonnegative coefficients,
-- which one evaluation at X_v = 2^(64·10^v) and one `land` decide.
import EnzymeLoadingLean.KronCN
open EL EL.Kron
example (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ Poly.eval x [(1, [1, 1]), (2, [0, 0, 0, 1]), (3, [])] :=
  kron_cn 10 64 (by norm_num) (by norm_num) _ (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;>
    exact ⟨by simp, by intro v hv; interval_cases v <;> simp⟩) (by decide) (by decide +kernel) x hx
