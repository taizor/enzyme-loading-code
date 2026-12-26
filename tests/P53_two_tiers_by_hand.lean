-- Positive: the enzymes of the networks of Theorems 18, 21, 24 for a dual cycle that drives a dual cycle.
import EnzymeLoadingLean.TwoThresholds
open EL.Gen
abbrev two : ℕ → ℕ := fun _ => 2
theorem act18 (h) : ∀ t i, (net18 two h).act t i = pathAct 2 two ext18 t := fun _ _ => rfl
theorem act21 (h) : ∀ t i, (net21 two h).act t i = pathAct 2 two ext21 t := fun _ _ => rfl
theorem act24 (h) : ∀ t i, (net24 two h).act t i = pathAct 2 two ext24 t := fun _ _ => rfl
-- P = 0 and E1 = 1 on tier 0; P and the top form A₂ on tier 1
theorem positive18 : pathAct 2 two ext18 0 = {.inl 0, .inl 1} ∧ pathAct 2 two ext18 1 = {.inl 0, .inr ⟨0, 2⟩} := by decide +kernel
theorem positive21 : pathAct 2 two ext21 0 = {.inl 0, .inl 1} ∧ pathAct 2 two ext21 1 = {.inl 0, .inl 2, .inr ⟨0, 2⟩} := by decide +kernel
theorem positive24 : pathAct 2 two ext24 0 = {.inl 0, .inl 1} ∧ pathAct 2 two ext24 1 = {.inl 0, .inl 1, .inr ⟨0, 2⟩} := by decide +kernel
theorem positive_card : Fintype.card (net18 two (fun _ => by norm_num)).Sp = 16 := by decide +kernel
