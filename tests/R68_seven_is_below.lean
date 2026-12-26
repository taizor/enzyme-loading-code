-- Refutation: W = 7 is not safe for three single-site cycles with K and P on every tier: Q₀(7) = 8² - 8·9 + 5 < 0.
import EnzymeLoadingLean.Statement
theorem refute : ¬ decide ((0 : ℚ) ≤ (7 + 1) ^ 2 - 8 * (7 + 2) + 5) = true := by decide +kernel
