-- Positive (Phase 17): Proposition S58 in the ambient form (S60): only W ≥ 2 N_u - 1 on the tiers and the
-- nonnegativity of connected words of the pieces of the ambient path at this W; no threshold, no comparison.
import EnzymeLoadingLean.S58
open EL.S58
example (L : ℕ) (N : ℕ → ℕ) (W : ℝ) (hN : ∀ u, 1 ≤ N u) (hWL : ∀ u < L, 2 * (N u : ℝ) - 1 ≤ W)
    (H2 : ∀ (closed : Bool) (a T : ℕ) (w : ℕ → ℕ), Piece true closed a T L → Valid closed T w →
      Connected closed T w → 0 ≤ val closed T (fun u => N (u + a)) W w)
    (w : ℕ → ℕ) (hv : Valid true L w) : 0 ≤ val true L (fun u => N (u + 0)) W w :=
  reduction true L N W hN hWL H2 true 0 L w ⟨by omega, fun _ => ⟨rfl, rfl⟩, by simp⟩ hv
