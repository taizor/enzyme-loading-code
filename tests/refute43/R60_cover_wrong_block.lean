-- Refutation (Phase 43): the rise list covers the blocks 1 -> 2, not the blocks 2 -> 2.
import EnzymeLoadingLean.ClosedAll
open EL.Cone EL.S98
theorem refute : ¬ (gensOf 1).all (fun g => EL.TailCov.riseL.contains g || blkZ 2 2 (letterOf 1 g)) = true := by decide +kernel
