-- Positive (Phase 11 continued): (C1) for the split class 205 on every actual path with positive integer sizes.
import EnzymeLoadingLean.ULowGAll
open EL EL.ULowG EL.S88Asm
example (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    C1U (fun t => (N t : ℝ)) W m 205 :=
  C1U_split N hN m W hW 205 (by norm_num) _ split_ok_205
