/-
  Phase 23 (Phase 25: the coefficient tests moved to Short2K): the bound of an open two-tier piece.  By Proposition
  S60 the piece on tiers a, a + 1 (a ≥ 1) has W ≥ W*(n_{a−1}, n_a, n_{a+1}) ≥ β_0 − 1 ≥
  (n_a + 1)(n_{a+1} + 2) + n_a (n_{a+1} + 1) − 1 (the form at n_{a−1} = 1; `B2O_le`).
-/
import EnzymeLoadingLean.Short2C

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Path

/-- B = 7 + 5 a_0 + 3 a_1 + 2 a_0 a_1 = (n_0 + 1)(n_1 + 2) + n_0 (n_1 + 1) − 1 -/
def B2O : Poly := [(7, []), (5, [1]), (3, [0, 1]), (2, [1, 1])]

/-- the bound of an open two-tier piece from the threshold of the path extended by one tier in front -/
theorem B2O_le (m : ℕ → ℝ) (hm : ∀ u, 1 ≤ m u) (W : ℝ) (hW : WstarT m 3 ≤ W) :
    (m 1 + 1) * (m 2 + 2) + m 1 * (m 2 + 1) - 1 ≤ W := by
  have hb := beta3_le m hm W hW
  rw [beta3_0] at hb
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have : 0 ≤ (m 0 - 1) * ((m 1 + 1) * (m 2 + 2)) := by
    have : 0 ≤ m 0 - 1 := by linarith
    positivity
  nlinarith

end EL.Short
