-- Positive (Phase 15): Proposition S59, first end (the path without tier 0), for every T ≥ 4.
import EnzymeLoadingLean.H1S59
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (T : ℕ) (hT : 4 ≤ T) :
    EL.Path.WstarT (fun u => n (u + 1)) (T - 1) ≤ EL.Path.WstarT n T := EL.H1.S59_first n hn T hT
