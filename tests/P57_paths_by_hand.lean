-- Positive: the enzymes of the networks of Theorems 20, 22, 23, written by hand.
import EnzymeLoadingLean.Core
open EL.Gen
abbrev two : ℕ → ℕ := fun _ => 2
-- Theorem 20, three tiers: P = 0 on all tiers, E1 = 1 on tier 0, top forms on the tiers 1 and 2
theorem act20 (h) : ∀ t i, (netP 3 (by norm_num) two h).act t i = pathAct 3 two ext18 t := fun _ _ => rfl
theorem positive20 : pathAct 3 two ext18 0 = {.inl 0, .inl 1} ∧ pathAct 3 two ext18 1 = {.inl 0, .inr ⟨0, 2⟩} ∧ pathAct 3 two ext18 2 = {.inl 0, .inr ⟨1, 2⟩} := by decide +kernel
-- Theorem 23, two tiers: K = none on both, the phosphatase some t on tier t
theorem act23 (h) : ∀ t i, (AllK.net23 1 two h).act t i = pathAct 2 two (AllK.ext23 1) t := fun _ _ => rfl
theorem positive23 : AllK.ext23 1 0 = {none, some 0} ∧ AllK.ext23 1 1 = {none, some 1} := by decide +kernel
-- Theorem 22, four tiers, K on the tiers 1 and 2: tier 0 has its kinase and its phosphatase, tier 1 has K and its phosphatase
theorem act22 (h) : ∀ t i, (TwoK.net22 4 1 2 (by norm_num) (by norm_num) two h).act t i = pathAct 4 two (TwoK.ext22 4 1 2) t := fun _ _ => rfl
theorem positive22 : (∀ e, e ∈ TwoK.ext22 4 1 2 0 ↔ e = .inl (some 0) ∨ e = .inr ⟨(), one_pos⟩) ∧ ∀ e, e ∈ TwoK.ext22 4 1 2 1 ↔ e = .inl none ∨ e = .inl (some 1) := by
  constructor <;> intro e <;> rw [TwoK.mem_ext22] <;> rcases e with (_ | s) | ⟨x, hx⟩
  · simp
  · fin_cases s <;> simp
  · simp
  · simp
  · fin_cases s <;> simp
  · simp
