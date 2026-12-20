-- Refutation (Phase 18): no first-family class (mode 4) is reduced to the cone; they keep their own obligation (hFF).
import EnzymeLoadingLean.UCone
theorem refute : ¬ ∃ e ∈ EL.UConeData.allEntries, EL.TailCov.gd EL.TailPart.uModeC e.1 9 = 4 := by decide +kernel
