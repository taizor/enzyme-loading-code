-- Positive (Phase 11, D): C1U for U class 1 (index 0, a multiplier class of v2.31) from the multiplier certificate.
import EnzymeLoadingLean.ULowMAll
open EL EL.ULowM EL.S88Asm
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) : C1U n W m 0 :=
  C1U_idsM n hn m W hW 0 (by decide +kernel)
