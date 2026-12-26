-- Positive: the enzymes of the network of Theorem 24 for a dual cycle that drives a dual cycle.
import EnzymeLoadingLean.Statement
open EL.Gen
abbrev two : ℕ → ℕ := fun _ => 2
theorem act24 (h) : ∀ t i, (netKP 2 two_pos two h).act t i = pathAct 2 two extKP t := fun _ _ => rfl
theorem positive24 : pathAct 2 two extKP 0 = {.inl 0, .inl 1} ∧ pathAct 2 two extKP 1 = {.inl 0, .inl 1, .inr ⟨0, 2⟩} := by decide +kernel
theorem positive_card : Fintype.card (netKP 2 two_pos two (fun _ => by norm_num)).Sp = 18 := by decide +kernel
