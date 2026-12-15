-- Refutation (Phase 07, B5): reverse coverage fails when one stored letter (mid-006) is not generated: the hints with
-- its index removed no longer cover all 728 middle letters.
import EnzymeLoadingLean.LGChunks.Defs
open EL.LGen
theorem refute : ¬ (List.range 728).all (fun i => ((EL.LGenData.hints1).map (·.map (fun x => if x == 7 then 0 else x))).any
    (fun h => h.contains (i + 1))) = true := by decide +kernel
