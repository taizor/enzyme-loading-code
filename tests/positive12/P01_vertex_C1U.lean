-- Positive (Phase 12): (C1) for the vertex class 172 on every actual path (real sizes ≥ 1, W ≥ W*, every m).
import EnzymeLoadingLean.VxAll
open EL EL.Vx EL.S88Asm
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : EL.Path.WstarT n (m + 4) ≤ W) : C1U n W m 172 :=
  c1u_172 n hn m W hW
