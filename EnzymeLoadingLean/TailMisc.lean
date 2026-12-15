/- Phase 08 (C): kernel checks of the tail set (TailMisc) -/
import EnzymeLoadingLean.TailClasses
import EnzymeLoadingLean.TailData2

namespace EL.TailCov
open EL.Tails EL.LGen

theorem riseL_eq : riseL = (List.range 728).filter isRise := by decide +kernel
theorem lastL_eq : lastL = (List.range 271).filter isLastCol := by decide +kernel

theorem lens : riseL.length = 144 ∧ lastL.length = 33 ∧ TailData.pairCls.length = 144 ∧
    TailData.pairCls.all (·.length == 33) = true ∧ TailData.repPair.length = 2907 ∧ TailData.clsFP.length = 2907 ∧
    TailData.uOf.length = 2907 ∧ TailData.uRep.length = 1716 ∧ TailData.uFP.length = 1716 ∧
    TailData.kOf.length = 2907 ∧ TailData.pOf.length = 2907 ∧ TailData.kRep.length = 1178 ∧
    TailData.kFP.length = 1178 := by decide +kernel

theorem sorted_cls : sortedOK TailData.clsFPC 2907 TailData.clsSort = true := by decide +kernel
theorem sorted_u : sortedOK TailData.uFPC 1716 TailData.uSort = true := by decide +kernel
theorem sorted_k : sortedOK TailData.kFPC 1178 TailData.kSort = true := by decide +kernel

/-- 3,792 nonzero pairs -/
theorem nonzero_count : (TailData.pairCls.flatten.filter (· != 0)).length = 3792 := by decide +kernel

/-- the classes, U classes and K classes are all used -/
theorem uses_u : (List.range 1716).all (fun u => gd TailData.uOfC (gd TailData.uRepC u 0) 0 == u + 1) = true := by
  decide +kernel
theorem uses_k : (List.range 1178).all (fun j => gd TailData.kOfC (gd TailData.kRepC j 0) 0 == j + 1) = true := by
  decide +kernel
theorem uses_p : (List.range 1178).all (fun j => gd TailData.pOfC (gd TailData.pUseC j 0) 0 == j + 1) = true := by
  decide +kernel



theorem rp_bounds : (List.range 2907).all (fun k => (rp k).1 < 144 && (rp k).2 < 33) = true := by decide +kernel

end EL.TailCov
