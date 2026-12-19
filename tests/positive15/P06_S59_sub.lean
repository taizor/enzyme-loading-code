-- Positive (Phase 15): every contiguous sub-path with at least 3 tiers has W* at most that of the path.
import EnzymeLoadingLean.H1S59
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (a T' T : ℕ) (h3 : 3 ≤ T') (hle : a + T' ≤ T) :
    EL.Path.WstarT (fun u => n (u + a)) T' ≤ EL.Path.WstarT n T := EL.H1.S59_sub n hn a T' T h3 hle
