/-
  Phase 28: the base vectors are the certified U parts and their mirrors; all checks of the U cone reduction.
-/
import EnzymeLoadingLean.S91UCert
import EnzymeLoadingLean.S91UPieces

set_option Elab.async false

namespace EL.S91
open EL EL.S88 EL.S91U EL.Deriv

/-- the base vectors are the certified parts (0..20) and their mirrors (21..41) -/
def baseOK : Bool := S91UData.baseV.length == 42 && S91U.bUs.length == 21 && (List.range 21).all (fun i =>
  same (bvP i 0) (bUd i).sf && same (bvP i 1) (bUd i).s1 && same (bvP i 2) (bUd i).s2 &&
  same (bvP (21 + i) 0) (bUd i).sf && same (bvP (21 + i) 1) (bUd i).s2 && same (bvP (21 + i) 2) (bUd i).s1)

set_option maxRecDepth 100000 in
theorem base_ok : baseOK = true := by decide +kernel

end EL.S91
