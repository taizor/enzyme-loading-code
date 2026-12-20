-- Positive (Phase 16): Proposition S58 with an abstract threshold: (H0), (H1), (H2 on connected words) imply that every
-- word of every closed or open-start path is nonnegative for W ≥ the threshold.
import EnzymeLoadingLean.S58
open EL.S58
example (Wst : (ℕ → ℕ) → ℕ → ℝ)
    (H0 : ∀ (N : ℕ → ℕ) (T : ℕ), (∀ u, 1 ≤ N u) → ∀ u < T, 2 * (N u : ℝ) - 1 ≤ Wst N T)
    (H1 : ∀ (N : ℕ → ℕ) (a T' T : ℕ), (∀ u, 1 ≤ N u) → 1 ≤ T' → a + T' ≤ T → Wst (fun u => N (u + a)) T' ≤ Wst N T)
    (H2 : ∀ closed T N W w, Valid closed T w → (∀ u, 1 ≤ N u) → Wst N T ≤ W → Connected closed T w →
      0 ≤ val closed T N W w)
    (closed : Bool) (T : ℕ) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed T w) (hN : ∀ u, 1 ≤ N u)
    (hW : Wst N T ≤ W) : 0 ≤ val closed T N W w :=
  reduction_threshold Wst H0 H1 H2 closed T N W w hv hN hW
