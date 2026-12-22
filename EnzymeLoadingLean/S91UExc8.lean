/-
  Phase 28: the exceptional tails of the rise 99 (728 tails, in chunks of 250).
-/
import EnzymeLoadingLean.S91UDef
import EnzymeLoadingLean.S91Chunk

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_99_0 : (((S91UData.excH.getD 99 []).drop (250 * 0)).take 250).all (fun q => excOK 99 q.1 q.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_99_1 : (((S91UData.excH.getD 99 []).drop (250 * 1)).take 250).all (fun q => excOK 99 q.1 q.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_99_2 : (((S91UData.excH.getD 99 []).drop (250 * 2)).take 250).all (fun q => excOK 99 q.1 q.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem exc_99 : excAllR 99 = true := by
  refine all_chunks _ 250 3 _ (fun i hi => ?_) (by decide +kernel)
  interval_cases i
  · exact exc_99_0
  · exact exc_99_1
  · exact exc_99_2

end EL.S91
