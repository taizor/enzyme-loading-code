/-
  Phase 47: **W ≥ W\* gives the inequalities `Forms`** used in ShortCore: the four families of quadratic forms of Theorem 25,
  written with the coefficients (X, Y).
-/
import EnzymeLoadingLean.ShortCore
import EnzymeLoadingLean.Network
import EnzymeLoadingLean.EvenForms

set_option Elab.async false

namespace EL.Env
open Finset EL.Path EL.Network

/-- W ≥ the root of the form (β, δ) -/
theorem root_of_ge (β δ W : ℝ) (hd : δ ≤ β) (h : Wstar β δ ≤ W) : β ≤ W + 1 ∧ 0 ≤ (W + 1) ^ 2 - β * (W + 1) - (β - δ) := by
  refine ⟨z_ge_beta_of_ge β δ W hd h, ?_⟩
  have := Q_nonneg_of_ge β δ W h
  unfold Q at this; linarith
