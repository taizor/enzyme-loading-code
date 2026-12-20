-- Positive (Phase 16): Lemma S57, every middle letter's column into the final state is a nonnegative combination of
-- last letters' columns into the final state, on n ≥ 1, W ≥ 2n - 1.
import EnzymeLoadingLean.S57
open EL.Deriv EL.Cone
example (g : ℕ) (hg : g < 728) (n W : ℝ) (hn : 1 ≤ n) (hW : 2 * n - 1 ≤ W) :
    ∃ l : List (ℝ × ℕ), (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 < 271) ∧
      ∀ x, ev (letterOf 1 g) n W x 19 = (l.map (fun q => q.1 * ev (letterOf 2 q.2) n W x 19)).sum :=
  EL.S57.S57_col g hg n W hn hW
