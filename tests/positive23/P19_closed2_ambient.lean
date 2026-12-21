-- Positive (Phase 23): Proposition S150 for a closed two-tier piece inside a path of at least three tiers: the
-- threshold of the first three tiers gives the bound, and every connected word is nonnegative.
import EnzymeLoadingLean.Short2K
open EL EL.Path EL.S58 EL.Short
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : WstarT (fun u => (N u : ℝ)) 3 ≤ W) (w : ℕ → ℕ)
    (hv : Valid true 2 w) (hc : Connected true 2 w) : 0 ≤ val true 2 N W w :=
  closed2 N hN W (B2C_le (fun u => (N u : ℝ)) (fun u => by exact_mod_cast hN u) W hW) w hv hc
