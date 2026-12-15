-- Refutation (Phase 08, A3): a term quadratic in a block (y₀², key 2·16²) fails the degree check of the slots, and
-- such a term is not affine: (½·0 + ½·1)² ≠ ½·0² + ½·1².
import EnzymeLoadingLean.LGChunks.Defs
open EL.LGen
theorem refute : ¬ (degIn [2, 3] 512 ≤ 1 ∨ ((1 / 2 : ℝ) * 0 + 1 / 2 * 1) ^ 2 = 1 / 2 * 0 ^ 2 + 1 / 2 * 1 ^ 2) := by
  rintro (h | h)
  · revert h; decide
  · norm_num at h
