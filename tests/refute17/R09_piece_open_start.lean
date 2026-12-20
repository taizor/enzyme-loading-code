-- Refutation (Phase 17): in a closed ambient path an open-start piece never starts at tier 0 (S60); the piece
-- condition excludes it.
import EnzymeLoadingLean.S58
theorem refute : ¬ EL.S58.Piece true false 0 2 5 := by
  intro h; exact absurd (h.2.2 rfl rfl) (by norm_num)
