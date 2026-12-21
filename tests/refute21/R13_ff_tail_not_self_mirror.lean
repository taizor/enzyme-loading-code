-- Refutation (Phase 21): a first-family tail is not its own mirror; its certificate does not serve for itself by the
-- mirror (474 ↔ 856).
import EnzymeLoadingLean.FFMirror
theorem refute : ¬ EL.FF.tailMir 474 474 = true := by decide +kernel
