-- Positive (Phase 08, C3): every one of the 1,716 nonzero U classes has a representative class whose U index is itself
-- (the unmodified counterpart of refute8/Y07).
import EnzymeLoadingLean.TailCov
open EL.TailCov
theorem ok : (List.range 1716).all (fun u => gd EL.TailData.uOfC (gd EL.TailData.uRepC u 0) 0 == u + 1) = true := by
  decide +kernel
