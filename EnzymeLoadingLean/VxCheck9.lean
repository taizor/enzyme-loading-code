/- Phase 12: kernel checks of the vertex classes of VxData9 (one declaration per key or item). -/
import EnzymeLoadingLean.VxData9
namespace EL.Vx.Data9
open EL EL.Vx EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_256_0 : keyOK 256 mp_256 vx_256 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_1 : keyOK 256 mp_256 vx_256 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_2 : keyOK 256 mp_256 vx_256 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_3 : keyOK 256 mp_256 vx_256 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_4 : keyOK 256 mp_256 vx_256 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_5 : keyOK 256 mp_256 vx_256 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_6 : keyOK 256 mp_256 vx_256 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_7 : keyOK 256 mp_256 vx_256 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_8 : keyOK 256 mp_256 vx_256 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_9 : keyOK 256 mp_256 vx_256 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_10 : keyOK 256 mp_256 vx_256 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_11 : keyOK 256 mp_256 vx_256 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_14 : keyOK 256 mp_256 vx_256 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_256_15 : keyOK 256 mp_256 vx_256 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_0 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_0.1 it_256_12_0.2.1 it_256_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_1 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_1.1 it_256_12_1.2.1 it_256_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_2 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_2.1 it_256_12_2.2.1 it_256_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_3 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_3.1 it_256_12_3.2.1 it_256_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_4 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_4.1 it_256_12_4.2.1 it_256_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_5 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_5.1 it_256_12_5.2.1 it_256_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_6 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_6.1 it_256_12_6.2.1 it_256_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_7 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_7.1 it_256_12_7.2.1 it_256_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_8 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_8.1 it_256_12_8.2.1 it_256_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_9 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_9.1 it_256_12_9.2.1 it_256_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_10 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_10.1 it_256_12_10.2.1 it_256_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_11 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_11.1 it_256_12_11.2.1 it_256_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_12 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_12.1 it_256_12_12.2.1 it_256_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_13 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_13.1 it_256_12_13.2.1 it_256_12_13.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_14 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_14.1 it_256_12_14.2.1 it_256_12_14.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_15 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_15.1 it_256_12_15.2.1 it_256_12_15.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_16 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_16.1 it_256_12_16.2.1 it_256_12_16.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_17 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_17.1 it_256_12_17.2.1 it_256_12_17.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_18 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_18.1 it_256_12_18.2.1 it_256_12_18.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_19 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_19.1 it_256_12_19.2.1 it_256_12_19.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_12_20 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_12 it_256_12_20.1 it_256_12_20.2.1 it_256_12_20.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_256_12 : coverOK key_256_12 es_256_12 = true := by decide +kernel
theorem ok_256_12 : keyOK 256 mp_256 vx_256 (caseList.getD 12 (false, false, false, false)) = true :=
  keyOK_of_vx 256 mp_256 vx_256 (key_256_12, es_256_12) List.mem_cons_self (by decide) cov_256_12
    (by simp only [es_256_12, List.all_cons, List.all_nil, iok_256_12_0, iok_256_12_1, iok_256_12_2, iok_256_12_3, iok_256_12_4, iok_256_12_5, iok_256_12_6, iok_256_12_7, iok_256_12_8, iok_256_12_9, iok_256_12_10, iok_256_12_11, iok_256_12_12, iok_256_12_13, iok_256_12_14, iok_256_12_15, iok_256_12_16, iok_256_12_17, iok_256_12_18, iok_256_12_19, iok_256_12_20, Bool.and_true])
set_option maxRecDepth 100000 in
theorem iok_256_13_0 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_0.1 it_256_13_0.2.1 it_256_13_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_1 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_1.1 it_256_13_1.2.1 it_256_13_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_2 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_2.1 it_256_13_2.2.1 it_256_13_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_3 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_3.1 it_256_13_3.2.1 it_256_13_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_4 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_4.1 it_256_13_4.2.1 it_256_13_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_5 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_5.1 it_256_13_5.2.1 it_256_13_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_6 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_6.1 it_256_13_6.2.1 it_256_13_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_7 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_7.1 it_256_13_7.2.1 it_256_13_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_8 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_8.1 it_256_13_8.2.1 it_256_13_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_9 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_9.1 it_256_13_9.2.1 it_256_13_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_10 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_10.1 it_256_13_10.2.1 it_256_13_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_11 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_11.1 it_256_13_11.2.1 it_256_13_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_12 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_12.1 it_256_13_12.2.1 it_256_13_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_13 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_13.1 it_256_13_13.2.1 it_256_13_13.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_14 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_14.1 it_256_13_14.2.1 it_256_13_14.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_15 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_15.1 it_256_13_15.2.1 it_256_13_15.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_16 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_16.1 it_256_13_16.2.1 it_256_13_16.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_17 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_17.1 it_256_13_17.2.1 it_256_13_17.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_18 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_18.1 it_256_13_18.2.1 it_256_13_18.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_19 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_19.1 it_256_13_19.2.1 it_256_13_19.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_256_13_20 : itemOK (upOf 256).1 (upOf 256).2.1 (upOf 256).2.2 key_256_13 it_256_13_20.1 it_256_13_20.2.1 it_256_13_20.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_256_13 : coverOK key_256_13 es_256_13 = true := by decide +kernel
theorem ok_256_13 : keyOK 256 mp_256 vx_256 (caseList.getD 13 (false, false, false, false)) = true :=
  keyOK_of_vx 256 mp_256 vx_256 (key_256_13, es_256_13) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) cov_256_13
    (by simp only [es_256_13, List.all_cons, List.all_nil, iok_256_13_0, iok_256_13_1, iok_256_13_2, iok_256_13_3, iok_256_13_4, iok_256_13_5, iok_256_13_6, iok_256_13_7, iok_256_13_8, iok_256_13_9, iok_256_13_10, iok_256_13_11, iok_256_13_12, iok_256_13_13, iok_256_13_14, iok_256_13_15, iok_256_13_16, iok_256_13_17, iok_256_13_18, iok_256_13_19, iok_256_13_20, Bool.and_true])
theorem ok_256 : vclsOK 256 mp_256 vx_256 = true := vclsOK_of _ _ _ (fun k hk => by
  interval_cases k
  · exact ok_256_0
  · exact ok_256_1
  · exact ok_256_2
  · exact ok_256_3
  · exact ok_256_4
  · exact ok_256_5
  · exact ok_256_6
  · exact ok_256_7
  · exact ok_256_8
  · exact ok_256_9
  · exact ok_256_10
  · exact ok_256_11
  · exact ok_256_12
  · exact ok_256_13
  · exact ok_256_14
  · exact ok_256_15)

set_option maxRecDepth 100000 in
theorem ok_260_0 : keyOK 260 mp_260 vx_260 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_1 : keyOK 260 mp_260 vx_260 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_2 : keyOK 260 mp_260 vx_260 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_3 : keyOK 260 mp_260 vx_260 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_5 : keyOK 260 mp_260 vx_260 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_6 : keyOK 260 mp_260 vx_260 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_7 : keyOK 260 mp_260 vx_260 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_8 : keyOK 260 mp_260 vx_260 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_9 : keyOK 260 mp_260 vx_260 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_10 : keyOK 260 mp_260 vx_260 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_11 : keyOK 260 mp_260 vx_260 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_13 : keyOK 260 mp_260 vx_260 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_14 : keyOK 260 mp_260 vx_260 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_260_15 : keyOK 260 mp_260 vx_260 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_0 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_0.1 it_260_4_0.2.1 it_260_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_1 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_1.1 it_260_4_1.2.1 it_260_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_2 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_2.1 it_260_4_2.2.1 it_260_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_3 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_3.1 it_260_4_3.2.1 it_260_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_4 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_4.1 it_260_4_4.2.1 it_260_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_5 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_5.1 it_260_4_5.2.1 it_260_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_6 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_6.1 it_260_4_6.2.1 it_260_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_7 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_7.1 it_260_4_7.2.1 it_260_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_8 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_8.1 it_260_4_8.2.1 it_260_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_9 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_9.1 it_260_4_9.2.1 it_260_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_10 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_10.1 it_260_4_10.2.1 it_260_4_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_11 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_11.1 it_260_4_11.2.1 it_260_4_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_12 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_12.1 it_260_4_12.2.1 it_260_4_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_13 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_13.1 it_260_4_13.2.1 it_260_4_13.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_14 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_14.1 it_260_4_14.2.1 it_260_4_14.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_4_15 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_4 it_260_4_15.1 it_260_4_15.2.1 it_260_4_15.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_260_4 : coverOK key_260_4 es_260_4 = true := by decide +kernel
theorem ok_260_4 : keyOK 260 mp_260 vx_260 (caseList.getD 4 (false, false, false, false)) = true :=
  keyOK_of_vx 260 mp_260 vx_260 (key_260_4, es_260_4) List.mem_cons_self (by decide) cov_260_4
    (by simp only [es_260_4, List.all_cons, List.all_nil, iok_260_4_0, iok_260_4_1, iok_260_4_2, iok_260_4_3, iok_260_4_4, iok_260_4_5, iok_260_4_6, iok_260_4_7, iok_260_4_8, iok_260_4_9, iok_260_4_10, iok_260_4_11, iok_260_4_12, iok_260_4_13, iok_260_4_14, iok_260_4_15, Bool.and_true])
set_option maxRecDepth 100000 in
theorem iok_260_12_0 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_0.1 it_260_12_0.2.1 it_260_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_1 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_1.1 it_260_12_1.2.1 it_260_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_2 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_2.1 it_260_12_2.2.1 it_260_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_3 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_3.1 it_260_12_3.2.1 it_260_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_4 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_4.1 it_260_12_4.2.1 it_260_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_5 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_5.1 it_260_12_5.2.1 it_260_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_6 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_6.1 it_260_12_6.2.1 it_260_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_7 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_7.1 it_260_12_7.2.1 it_260_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_8 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_8.1 it_260_12_8.2.1 it_260_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_9 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_9.1 it_260_12_9.2.1 it_260_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_10 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_10.1 it_260_12_10.2.1 it_260_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_11 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_11.1 it_260_12_11.2.1 it_260_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_12 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_12.1 it_260_12_12.2.1 it_260_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_13 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_13.1 it_260_12_13.2.1 it_260_12_13.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_14 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_14.1 it_260_12_14.2.1 it_260_12_14.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_15 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_15.1 it_260_12_15.2.1 it_260_12_15.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_16 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_16.1 it_260_12_16.2.1 it_260_12_16.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_17 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_17.1 it_260_12_17.2.1 it_260_12_17.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_18 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_18.1 it_260_12_18.2.1 it_260_12_18.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_19 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_19.1 it_260_12_19.2.1 it_260_12_19.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_260_12_20 : itemOK (upOf 260).1 (upOf 260).2.1 (upOf 260).2.2 key_260_12 it_260_12_20.1 it_260_12_20.2.1 it_260_12_20.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_260_12 : coverOK key_260_12 es_260_12 = true := by decide +kernel
theorem ok_260_12 : keyOK 260 mp_260 vx_260 (caseList.getD 12 (false, false, false, false)) = true :=
  keyOK_of_vx 260 mp_260 vx_260 (key_260_12, es_260_12) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) cov_260_12
    (by simp only [es_260_12, List.all_cons, List.all_nil, iok_260_12_0, iok_260_12_1, iok_260_12_2, iok_260_12_3, iok_260_12_4, iok_260_12_5, iok_260_12_6, iok_260_12_7, iok_260_12_8, iok_260_12_9, iok_260_12_10, iok_260_12_11, iok_260_12_12, iok_260_12_13, iok_260_12_14, iok_260_12_15, iok_260_12_16, iok_260_12_17, iok_260_12_18, iok_260_12_19, iok_260_12_20, Bool.and_true])
theorem ok_260 : vclsOK 260 mp_260 vx_260 = true := vclsOK_of _ _ _ (fun k hk => by
  interval_cases k
  · exact ok_260_0
  · exact ok_260_1
  · exact ok_260_2
  · exact ok_260_3
  · exact ok_260_4
  · exact ok_260_5
  · exact ok_260_6
  · exact ok_260_7
  · exact ok_260_8
  · exact ok_260_9
  · exact ok_260_10
  · exact ok_260_11
  · exact ok_260_12
  · exact ok_260_13
  · exact ok_260_14
  · exact ok_260_15)

end EL.Vx.Data9
