-- Refutation (Phase 45): W = 7 is not safe for three single-site cycles: Q₀(7) = 8² - 8·9 + 5 < 0 (W* = 3 + √19 = 7.36).
import EnzymeLoadingLean.Sharp
theorem refute : ¬ decide ((0 : ℚ) ≤ (7 + 1) ^ 2 - 8 * (7 + 2) + 5) = true := by decide +kernel
