-- Positive (Phase 10, C): the actual obligation of U049 (index 942, out of memory in Phase 02) follows from the
-- low-dimensional certificate.
import EnzymeLoadingLean.ULowAll
open EL.ULow EL.S88Asm
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) : C1U n W m 942 :=
  C1U_passList n hn m W hW 942 (by decide +kernel)
