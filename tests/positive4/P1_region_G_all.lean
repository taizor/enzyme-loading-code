-- regression of the central Phase 04 theorems: region and G, U001 and the 44 entries, for both parities
import EnzymeLoadingLean.Level3a  -- Phase 19: the batch statement batch_all_parities_path moved to Level3a
open EL.Path
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ i, 0 ≤ EL.Path.regionPt n m W i := (region_and_G_all n m hn W hW).1
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :=
  batch_all_parities_path n m hn W hW
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) : 11 ≤ WstarT n (m + 4) := WstarT_pos n m hn
