-- Positive (Phase 23): an open two-tier piece on tiers a, a + 1 (a ≥ 1) of an L-tier path with W ≥ W*: Proposition
-- S60 (the threshold of the piece extended by one tier in front) and Proposition S150 give every connected word ≥ 0.
import EnzymeLoadingLean.Short2O
open EL EL.Path EL.S58 EL.Short
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (L a : ℕ) (ha : 1 ≤ a) (hle : a + 2 ≤ L) (W : ℝ)
    (hW : WstarT (fun u => (N u : ℝ)) L ≤ W) (w : ℕ → ℕ) (hv : Valid false 2 w) (hc : Connected false 2 w) :
    0 ≤ val false 2 (fun u => N (u + a)) W w := by
  have hn : ∀ u, (1 : ℝ) ≤ N u := fun u => by exact_mod_cast hN u
  have h60 := S60_thr (fun u => (N u : ℝ)) hn L a 2 ha le_rfl hle
  have hB := B2O_le _ (fun u => hn _) W (le_trans h60 hW)
  refine open2 (fun u => N (u + a)) (fun u => hN _) W ?_ w hv hc
  have e1 : 1 + (a - 1) = 0 + a := by omega
  have e2 : 2 + (a - 1) = 1 + a := by omega
  simp only [e1, e2] at hB
  exact_mod_cast hB
