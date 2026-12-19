-- Positive (Phase 12): (C1) for the base4 class 186 also at m = 0, ..., 3 (short paths), real sizes.
import EnzymeLoadingLean.VxAll
open EL EL.Vx EL.S88Asm
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (hW : EL.Path.WstarT n (0 + 4) ≤ W) : C1U n W 0 186 :=
  c1u_186 n hn 0 W hW
