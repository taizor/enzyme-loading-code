-- Positive (Phase 16): (H0) of S58 for W* on paths of ≥ 4 tiers and (H1) for sub-paths of ≥ 3 tiers.
import EnzymeLoadingLean.S58Inst
open EL.Path
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (T : ℕ) (hT : 4 ≤ T) :
    ∀ u < T, 2 * (N u : ℝ) - 1 ≤ WstarT (fun u => (N u : ℝ)) T := EL.S58.H0_WstarT N hN T hT
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (a T' T : ℕ) (h3 : 3 ≤ T') (hle : a + T' ≤ T) :
    WstarT (fun u => (N (u + a) : ℝ)) T' ≤ WstarT (fun u => (N u : ℝ)) T := EL.S58.H1_WstarT N hN a T' T h3 hle
