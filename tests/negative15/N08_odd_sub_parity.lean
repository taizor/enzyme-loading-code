-- Fail-closed (Phase 15): for odd T the path without an end tier has an even number of tiers, so its last forms are
-- the main and the additional form (comparisons (C)/(D) for the main form and (E) for the additional one).
example : ∀ T < 20, 5 ≤ T → T % 2 = 1 → (T - 1) % 2 = 1 := by decide
