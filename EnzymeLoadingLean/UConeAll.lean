/-
  Phase 18 (Phase 20: mirror pairs, cover; Phase 26: triangles and entries moved to UConeK): assembly of the kernel
  checks of UConeChecks: the 767 mirror pairs and the cover.
-/
import EnzymeLoadingLean.UConeChecks

namespace EL.UCone


theorem mir_all : UConeData.mirPairs.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by
  simp only [UConeData.mirPairs, List.all_append, mirC0, mirC1, mirC2, mirC3, mirC4, mirC5, mirC6, mirC7, mirC8, mirC9, mirC10, mirC11, mirC12, mirC13, mirC14, mirC15, mirC16, mirC17, mirC18, mirC19, Bool.and_self]

theorem cov_all (u : Nat) (hu : u < 1716) : covP u = true := by
  have h : (List.range' 0 100 ++ List.range' 100 100 ++ List.range' 200 100 ++ List.range' 300 100 ++ List.range' 400 100 ++ List.range' 500 100 ++ List.range' 600 100 ++ List.range' 700 100 ++ List.range' 800 100 ++ List.range' 900 100 ++ List.range' 1000 100 ++ List.range' 1100 100 ++ List.range' 1200 100 ++ List.range' 1300 100 ++ List.range' 1400 100 ++ List.range' 1500 100 ++ List.range' 1600 100 ++ List.range' 1700 16).all covP = true := by
    simp only [List.all_append, covC0, covC1, covC2, covC3, covC4, covC5, covC6, covC7, covC8, covC9, covC10, covC11, covC12, covC13, covC14, covC15, covC16, covC17, Bool.and_self]
  exact List.all_eq_true.1 h u (by simp only [List.mem_append, List.mem_range'_1]; omega)

end EL.UCone
