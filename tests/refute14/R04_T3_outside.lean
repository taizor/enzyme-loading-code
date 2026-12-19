-- Refutation (Phase 14): the statement of Theorem S88 is for T ≥ 4 tiers; with T = 3 the prefix length T − 3 = 0
-- would not be a word on tiers 0..L − 2 = 0..0 of length m + 1 for any m (the Lean form needs ws.length = m + 1).
theorem refute : ¬ ∃ m : Nat, 3 - 3 = m + 1 := by
  rintro ⟨m, h⟩; omega
