-- regression of the central Phase 05 theorems: concrete S64, PREM-SIDED, DIAG, the actual (C1) of U001 and the 44
import EnzymeLoadingLean.ActualC1
open EL.S64 EL.Path
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : EL.Support.Row) := S64_eq n hn t u
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : EL.Support.Row) := prem_sided n hn t u
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) := diag n hn t
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) := U001_actual_C1 n hn m W hW
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) := batch44_actual_C1 n hn m W hW
example : EL.Letters.letterData.all EL.Letters.letterOK = true := EL.Letters.letters_ok
