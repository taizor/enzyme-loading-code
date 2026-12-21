-- Positive (Phase 24): an open three-tier piece on tiers a, a + 1, a + 2 (a ≥ 1) of an L-tier path with W ≥ W*:
-- Proposition S60 (the path extended by one tier in front) and Proposition S150 give every connected word ≥ 0.
import EnzymeLoadingLean.Short3OK
open EL EL.Path EL.S58 EL.Short
example (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (L a : ℕ) (ha : 1 ≤ a) (hle : a + 3 ≤ L) (W : ℝ)
    (hW : WstarT (fun u => (N u : ℝ)) L ≤ W) (w : ℕ → ℕ) (hv : Valid false 3 w) (hc : Connected false 3 w) :
    0 ≤ val false 3 (fun u => N (u + a)) W w := by
  have hn : ∀ u, (1 : ℝ) ≤ N u := fun u => by exact_mod_cast hN u
  have h60 := S60_thr (fun u => (N u : ℝ)) hn L a 3 ha (by norm_num) hle
  have hB := B3O_le _ (fun u => hn _) W (le_trans h60 hW)
  refine open3 (fun u => N (u + a)) (fun u => hN _) W ?_ w hv hc
  have e1 : 1 + (a - 1) = 0 + a := by omega
  have e2 : 2 + (a - 1) = 1 + a := by omega
  have e3 : 3 + (a - 1) = 2 + a := by omega
  simp only [e1, e2, e3] at hB
  exact_mod_cast hB
