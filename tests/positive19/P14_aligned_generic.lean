-- Positive (Phase 19): the generic connection of a certified U part to the obligation of its U class (no batch).
import EnzymeLoadingLean.UAlign
open EL EL.S88 EL.Path EL.Tails EL.U44
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (d : UData)
    (hC : ∀ (todd : Bool) (k : Nat), k < 8 → ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
      (∀ g ∈ (stmt (uOf d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf d) todd k).1.eval x)
    (t : Nat × Nat) (q : (Nat × Nat) × Nat) (h1 : uMatch t.1 t.2 d = true) (h2 : ok44 (t, q) = true) :
    EL.S88Asm.C1U n W m (q.2 - 1) :=
  C1U_of_aligned n hn m W hW d hC t q h1 h2
