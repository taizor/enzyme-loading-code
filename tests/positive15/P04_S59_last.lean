-- Positive (Phase 15): Proposition S59, last end, for every T ≥ 4 and real sizes ≥ 1, without hypotheses.
import EnzymeLoadingLean.H1S59
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (T : ℕ) (hT : 4 ≤ T) :
    EL.Path.WstarT n (T - 1) ≤ EL.Path.WstarT n T := EL.H1.S59_last n hn T hT
