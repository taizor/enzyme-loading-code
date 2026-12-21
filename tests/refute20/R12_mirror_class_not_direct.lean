-- Refutation (Phase 20): the class 84 is neither a base class nor an entry; it is covered only through its mirror 65.
import EnzymeLoadingLean.UCone
theorem refute : ¬ EL.UCone.direct 84 = true := by decide +kernel
