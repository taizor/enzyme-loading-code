-- Positive (Phase 24): Proposition S150 for closed paths of three tiers: every connected word is nonnegative above
-- the threshold of the path (Kronecker test of all generator triples).
import EnzymeLoadingLean.Short3CK
open EL EL.Path EL.S58 EL.Short
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (hW : WstarT (fun u => (N u : ℝ)) 3 ≤ W) (w : ℕ → ℕ)
    (hv : Valid true 3 w) (hc : Connected true 3 w) : 0 ≤ val true 3 N W w :=
  closed3 N hN W hW w hv hc
