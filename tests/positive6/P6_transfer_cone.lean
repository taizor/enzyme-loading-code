-- regression of the central Phase 06 theorems
import EnzymeLoadingLean.Level3a
open EL EL.S64 EL.Deriv EL.Cone EL.Transfer
example : EL.Deriv.firstOK = true := first_ok
example : EL.Deriv.midOK = true := mid_ok
example (n : ℕ → ℝ) (W : ℝ) (t : ℕ) := Horig_eq n W t
example (w : List EL.Transfer.Mat) := full_word w
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) := U001_level3a n hn m W hW
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) := batch44_level3a n hn m W hW
example := certs_ok
example (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) := generator_domain n hn m W hW
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) := WBOUND_L2 n hn m W hW
