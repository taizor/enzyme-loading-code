-- Positive: what the later statements say for concrete networks.
import EnzymeLoadingLean.Core
open EL.Gen EL.Statement
-- 3-site -> single, forward fluxes: loading 1/4 is safe (Table 1)
example (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h0 : n 0 = 3) (h1 : n 1 = 1) : Stable (net20 2 two_pos n hn) (1 / 4) ((net20 2 two_pos n hn).NonnegFlux (kin2 n hn)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := EL.main
  have := (h n hn).1; rw [h0, h1] at this; norm_num at this ⊢; exact this
-- siblings of single cycles: the threshold is loading 1 (Proposition 11)
example (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h : ∀ t, n t = 1) : (netSib n hn).Exact 1 := by
  have := (Proposition11 n hn).2; rw [h, h, h] at this; norm_num at this; exact this
-- parallel single cycles that share a phosphatase: every loading is safe
example (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h : ∀ t, n t = 1) (W : ℝ) (hW : 0 < W) : (netPar n hn).Safe (1 / W) :=
  (Proposition11 n hn).1 W hW (by rw [h]; norm_num; exact hW.le) (by rw [h]; norm_num; exact hW.le)
-- the largest root of W² - 3 W - 6
example : Wrev 2 = (3 + √33) / 2 := by unfold Wrev root; norm_num
