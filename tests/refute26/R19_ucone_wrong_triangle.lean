-- Refutation (Phase 26): an entry is accepted only with its own triangle: class 0 is not certified by the first
-- triangle (its entry uses triangle 6).
import EnzymeLoadingLean.UConeK
open EL.UCone
theorem refute : ¬ entK (0, 0) = true := by decide +kernel
