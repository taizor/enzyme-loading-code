/-
  Phase 28: the exceptional tails of the rise 89 (775 tails, in chunks of 250).
-/
import EnzymeLoadingLean.S91UDef
import EnzymeLoadingLean.S91Chunk

set_option Elab.async false

namespace EL.S91

set_option maxRecDepth 100000 in
theorem exc_89_0 : (((S91UData.excH.getD 89 []).drop (250 * 0)).take 250).all (fun q => excOK 89 q.1 q.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_89_1 : (((S91UData.excH.getD 89 []).drop (250 * 1)).take 250).all (fun q => excOK 89 q.1 q.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_89_2 : (((S91UData.excH.getD 89 []).drop (250 * 2)).take 250).all (fun q => excOK 89 q.1 q.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem exc_89_3 : (((S91UData.excH.getD 89 []).drop (250 * 3)).take 250).all (fun q => excOK 89 q.1 q.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem exc_89 : excAllR 89 = true := by
  refine all_chunks _ 250 4 _ (fun i hi => ?_) (by decide +kernel)
  interval_cases i
  · exact exc_89_0
  · exact exc_89_1
  · exact exc_89_2
  · exact exc_89_3

end EL.S91
