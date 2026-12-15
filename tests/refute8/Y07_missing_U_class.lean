-- Refutation (Phase 08, C4): with one U class removed from the class map (U class 1 renamed 0), not all 1,716 U
-- classes are used: the coverage of the U partition fails.
import EnzymeLoadingLean.TailCov
open EL.TailCov
theorem refute : ¬ (List.range 1716).all (fun u => gd ((EL.TailData.uOfC.map (·.map (fun v => if v == 1 then 0 else v))))
    (gd EL.TailData.uRepC u 0) 0 == u + 1) = true := by decide +kernel
