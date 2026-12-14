-- Lemma S89 for both parities and the even-T identity
import EnzymeLoadingLean.BothG
open EL.Path
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : 6 * PiT n m ≤ W + 1 :=
  (S89_all n m hn W hW).2.2.2.2
example (n : ℕ → ℝ) (m : ℕ) (hm : Even m) (W : ℝ) := S89_even_identity n m hm W
