-- abstract Bellman lemma and the all-enzyme statements (definitions only)
import EnzymeLoadingLean.Network
import EnzymeLoadingLean.SupportFn
open EL.Support EL.Network
example (H : Finset Row) (maps : Finset Aff) (hH : H.Nonempty) (hm : maps.Nonempty) (u : Row) :=
  bellman H maps hH hm u
example (n0 : ℝ) (h : 1 ≤ n0) := DIAG_base n0 h
example (C : CascadeModel) : Prop := Theorem25Statement C
example (T : ℕ) (n : ℕ → ℕ) (hT : ¬ Odd T) := Wst_even T n hT
