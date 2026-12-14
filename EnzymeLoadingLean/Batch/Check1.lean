-- generated: kernel checks of block 1
import EnzymeLoadingLean.Batch.SfProof1

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

theorem p_U001_0 : (certOf U001 0).checkStrict 7 = true := by decide +kernel
theorem p_U001_1 : (certOf U001 1).checkStrict 7 = true := by decide +kernel
theorem p_U001_2 : (certOf U001 2).checkStrict 7 = true := by decide +kernel
theorem p_U001_3 : (certOf U001 3).checkStrict 7 = true := by decide +kernel
theorem p_U001_4 : (certOf U001 4).checkStrict 7 = true := by decide +kernel
theorem p_U001_5 : (certOf U001 5).checkStrict 7 = true := by decide +kernel
theorem p_U001_6 : (certOf U001 6).checkStrict 7 = true := by decide +kernel
theorem p_U001_7 : (certOf U001 7).checkStrict 7 = true := by decide +kernel
theorem p_U001_8 : (certOf U001 8).checkStrict 7 = true := by decide +kernel
theorem p_U001_9 : (certOf U001 9).checkStrict 7 = true := by decide +kernel
theorem p_U001_10 : (certOf U001 10).checkStrict 7 = true := by decide +kernel
theorem p_U001_11 : (certOf U001 11).checkStrict 7 = true := by decide +kernel
theorem p_U001_12 : (certOf U001 12).checkStrict 7 = true := by decide +kernel
theorem p_U001_13 : (certOf U001 13).checkStrict 7 = true := by decide +kernel
theorem p_U001_14 : (certOf U001 14).checkStrict 7 = true := by decide +kernel
theorem p_U001_15 : (certOf U001 15).checkStrict 7 = true := by decide +kernel
theorem ok_U001 : entryOK U001 = true := entryOK_of U001 (by decide +kernel) (fun i hi => by
  interval_cases i
  exacts [p_U001_0, p_U001_1, p_U001_2, p_U001_3, p_U001_4, p_U001_5, p_U001_6, p_U001_7, p_U001_8, p_U001_9, p_U001_10, p_U001_11, p_U001_12, p_U001_13, p_U001_14, p_U001_15])

theorem block1_ok : ∀ e ∈ block1, entryOK e = true := by
  intro e he; simp only [block1, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  exact ok_U001

end EL.S88.Batch
