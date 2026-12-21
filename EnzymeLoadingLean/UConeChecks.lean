/-
  Phase 18 (Phase 26: the triangles and entries are checked by the Kronecker test in UConeK): the mirror pairs of the
  S88 U parts in groups of 40 and the cover in groups of 100;
  elaboration is sequential so that one check at a time is in memory).
-/
import EnzymeLoadingLean.UCone
import EnzymeLoadingLean.UMirror

set_option Elab.async false
set_option maxRecDepth 100000

namespace EL.UCone

theorem mirC0 : UConeData.mir0.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC1 : UConeData.mir1.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC2 : UConeData.mir2.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC3 : UConeData.mir3.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC4 : UConeData.mir4.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC5 : UConeData.mir5.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC6 : UConeData.mir6.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC7 : UConeData.mir7.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC8 : UConeData.mir8.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC9 : UConeData.mir9.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC10 : UConeData.mir10.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC11 : UConeData.mir11.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC12 : UConeData.mir12.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC13 : UConeData.mir13.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC14 : UConeData.mir14.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC15 : UConeData.mir15.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC16 : UConeData.mir16.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC17 : UConeData.mir17.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC18 : UConeData.mir18.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem mirC19 : UConeData.mir19.all (fun q => EL.UMirror.mirOK q.2 q.1) = true := by decide +kernel
theorem covC0 : (List.range' 0 100).all covP = true := by decide +kernel
theorem covC1 : (List.range' 100 100).all covP = true := by decide +kernel
theorem covC2 : (List.range' 200 100).all covP = true := by decide +kernel
theorem covC3 : (List.range' 300 100).all covP = true := by decide +kernel
theorem covC4 : (List.range' 400 100).all covP = true := by decide +kernel
theorem covC5 : (List.range' 500 100).all covP = true := by decide +kernel
theorem covC6 : (List.range' 600 100).all covP = true := by decide +kernel
theorem covC7 : (List.range' 700 100).all covP = true := by decide +kernel
theorem covC8 : (List.range' 800 100).all covP = true := by decide +kernel
theorem covC9 : (List.range' 900 100).all covP = true := by decide +kernel
theorem covC10 : (List.range' 1000 100).all covP = true := by decide +kernel
theorem covC11 : (List.range' 1100 100).all covP = true := by decide +kernel
theorem covC12 : (List.range' 1200 100).all covP = true := by decide +kernel
theorem covC13 : (List.range' 1300 100).all covP = true := by decide +kernel
theorem covC14 : (List.range' 1400 100).all covP = true := by decide +kernel
theorem covC15 : (List.range' 1500 100).all covP = true := by decide +kernel
theorem covC16 : (List.range' 1600 100).all covP = true := by decide +kernel
theorem covC17 : (List.range' 1700 16).all covP = true := by decide +kernel

end EL.UCone
