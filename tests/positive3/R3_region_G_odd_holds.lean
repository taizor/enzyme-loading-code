-- regression of the central Phase 03 theorem: region and G for every odd-T path and W ≥ W*
import EnzymeLoadingLean.GLink
open EL.Path
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    ∀ i, 0 ≤ regionPt n m W i := (region_and_G n m hn hm W hW).1
