/- Phase 13: kernel checks of the first-family tails of FFData1 (one declaration per key, item or cover). -/
import EnzymeLoadingLean.FFData1
namespace EL.FF.Data1
open EL EL.Vx EL.FF EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_559_0 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_1 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_2 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_4 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_5 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_6 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_7 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_8 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_9 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_10 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_12 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_13 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_14 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_559_15 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_559_3 : alOK 559 ak_559 3 4 5 key_559_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_559_3 : alOK 559 ap_559 6 8 7 key_559_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_0 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_0.1 it_559_3_0.2.1 it_559_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_1 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_1.1 it_559_3_1.2.1 it_559_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_2 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_2.1 it_559_3_2.2.1 it_559_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_3 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_3.1 it_559_3_3.2.1 it_559_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_4 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_4.1 it_559_3_4.2.1 it_559_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_5 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_5.1 it_559_3_5.2.1 it_559_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_6 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_6.1 it_559_3_6.2.1 it_559_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_7 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_7.1 it_559_3_7.2.1 it_559_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_8 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_8.1 it_559_3_8.2.1 it_559_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_3_9 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 it_559_3_9.1 it_559_3_9.2.1 it_559_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_559_3 : coverOKF key_559_3 es_559_3 = true := by decide +kernel
theorem ent_559_3 : entryOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_3 es_559_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_559_3
    (by simp only [es_559_3, List.all_cons, List.all_nil, iok_559_3_0, iok_559_3_1, iok_559_3_2, iok_559_3_3, iok_559_3_4, iok_559_3_5, iok_559_3_6, iok_559_3_7, iok_559_3_8, iok_559_3_9, Bool.and_true])
theorem ok_559_3 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_559_3 ak_ok_559_3 ap_ok_559_3 (key_559_3, es_559_3) List.mem_cons_self rfl ent_559_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_559_11 : alOK 559 ak_559 3 4 5 key_559_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_559_11 : alOK 559 ap_559 6 8 7 key_559_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_0 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_0.1 it_559_11_0.2.1 it_559_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_1 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_1.1 it_559_11_1.2.1 it_559_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_2 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_2.1 it_559_11_2.2.1 it_559_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_3 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_3.1 it_559_11_3.2.1 it_559_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_4 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_4.1 it_559_11_4.2.1 it_559_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_5 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_5.1 it_559_11_5.2.1 it_559_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_6 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_6.1 it_559_11_6.2.1 it_559_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_7 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_7.1 it_559_11_7.2.1 it_559_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_8 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_8.1 it_559_11_8.2.1 it_559_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_9 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_9.1 it_559_11_9.2.1 it_559_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_10 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_10.1 it_559_11_10.2.1 it_559_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_11 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_11.1 it_559_11_11.2.1 it_559_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_559_11_12 : itemOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 it_559_11_12.1 it_559_11_12.2.1 it_559_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_559_11 : coverOKF key_559_11 es_559_11 = true := by decide +kernel
theorem ent_559_11 : entryOKF (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 es_559_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_559_11
    (by simp only [es_559_11, List.all_cons, List.all_nil, iok_559_11_0, iok_559_11_1, iok_559_11_2, iok_559_11_3, iok_559_11_4, iok_559_11_5, iok_559_11_6, iok_559_11_7, iok_559_11_8, iok_559_11_9, iok_559_11_10, iok_559_11_11, iok_559_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_559_11_0 : itemOK0F (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 jt_559_11_0.1 jt_559_11_0.2.1 jt_559_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_559_11_1 : itemOK0F (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 jt_559_11_1.1 jt_559_11_1.2.1 jt_559_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_559_11_2 : itemOK0F (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 jt_559_11_2.1 jt_559_11_2.2.1 jt_559_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_559_11_3 : itemOK0F (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 jt_559_11_3.1 jt_559_11_3.2.1 jt_559_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_559_11 : coverOK0F key_559_11 fs_559_11 = true := by decide +kernel
theorem ent0_559_11 : entryOK0F (tailP 559 0) (tailP 559 1) (tailP 559 2) key_559_11 fs_559_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_559_11
    (by simp only [fs_559_11, List.all_cons, List.all_nil, jok_559_11_0, jok_559_11_1, jok_559_11_2, jok_559_11_3, Bool.and_true])
theorem ok_559_11 : ffKeyOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_559_11 ak_ok_559_11 ap_ok_559_11 (key_559_11, es_559_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_559_11
    (Or.inr ⟨(key_559_11, fs_559_11), List.mem_cons_self, rfl, ent0_559_11⟩)
set_option maxRecDepth 100000 in
theorem kn_559 : allNonneg (toM (tailP 559 4)) = true ∧ allNonneg (toM (tailP 559 8)) = true := by
  constructor <;> decide +kernel
theorem ok_559 : ffOK 559 mp_559 ak_559 ap_559 dv_559 dv0_559 = true := ffOK_of _ _ _ _ _ _ kn_559.1 kn_559.2 (fun k hk => by
  interval_cases k
  · exact ok_559_0
  · exact ok_559_1
  · exact ok_559_2
  · exact ok_559_3
  · exact ok_559_4
  · exact ok_559_5
  · exact ok_559_6
  · exact ok_559_7
  · exact ok_559_8
  · exact ok_559_9
  · exact ok_559_10
  · exact ok_559_11
  · exact ok_559_12
  · exact ok_559_13
  · exact ok_559_14
  · exact ok_559_15)

set_option maxRecDepth 100000 in
theorem ok_563_0 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_1 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_2 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_4 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_5 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_6 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_7 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_8 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_9 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_10 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_12 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_13 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_14 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_563_15 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_563_3 : alOK 563 ak_563 3 4 5 key_563_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_563_3 : alOK 563 ap_563 6 8 7 key_563_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_0 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_0.1 it_563_3_0.2.1 it_563_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_1 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_1.1 it_563_3_1.2.1 it_563_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_2 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_2.1 it_563_3_2.2.1 it_563_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_3 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_3.1 it_563_3_3.2.1 it_563_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_4 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_4.1 it_563_3_4.2.1 it_563_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_5 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_5.1 it_563_3_5.2.1 it_563_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_6 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_6.1 it_563_3_6.2.1 it_563_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_7 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_7.1 it_563_3_7.2.1 it_563_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_8 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_8.1 it_563_3_8.2.1 it_563_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_3_9 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 it_563_3_9.1 it_563_3_9.2.1 it_563_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_563_3 : coverOKF key_563_3 es_563_3 = true := by decide +kernel
theorem ent_563_3 : entryOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_3 es_563_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_563_3
    (by simp only [es_563_3, List.all_cons, List.all_nil, iok_563_3_0, iok_563_3_1, iok_563_3_2, iok_563_3_3, iok_563_3_4, iok_563_3_5, iok_563_3_6, iok_563_3_7, iok_563_3_8, iok_563_3_9, Bool.and_true])
theorem ok_563_3 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_563_3 ak_ok_563_3 ap_ok_563_3 (key_563_3, es_563_3) List.mem_cons_self rfl ent_563_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_563_11 : alOK 563 ak_563 3 4 5 key_563_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_563_11 : alOK 563 ap_563 6 8 7 key_563_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_0 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_0.1 it_563_11_0.2.1 it_563_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_1 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_1.1 it_563_11_1.2.1 it_563_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_2 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_2.1 it_563_11_2.2.1 it_563_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_3 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_3.1 it_563_11_3.2.1 it_563_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_4 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_4.1 it_563_11_4.2.1 it_563_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_5 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_5.1 it_563_11_5.2.1 it_563_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_6 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_6.1 it_563_11_6.2.1 it_563_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_7 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_7.1 it_563_11_7.2.1 it_563_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_8 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_8.1 it_563_11_8.2.1 it_563_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_9 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_9.1 it_563_11_9.2.1 it_563_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_10 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_10.1 it_563_11_10.2.1 it_563_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_11 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_11.1 it_563_11_11.2.1 it_563_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_563_11_12 : itemOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 it_563_11_12.1 it_563_11_12.2.1 it_563_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_563_11 : coverOKF key_563_11 es_563_11 = true := by decide +kernel
theorem ent_563_11 : entryOKF (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 es_563_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_563_11
    (by simp only [es_563_11, List.all_cons, List.all_nil, iok_563_11_0, iok_563_11_1, iok_563_11_2, iok_563_11_3, iok_563_11_4, iok_563_11_5, iok_563_11_6, iok_563_11_7, iok_563_11_8, iok_563_11_9, iok_563_11_10, iok_563_11_11, iok_563_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_563_11_0 : itemOK0F (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 jt_563_11_0.1 jt_563_11_0.2.1 jt_563_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_563_11_1 : itemOK0F (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 jt_563_11_1.1 jt_563_11_1.2.1 jt_563_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_563_11_2 : itemOK0F (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 jt_563_11_2.1 jt_563_11_2.2.1 jt_563_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_563_11_3 : itemOK0F (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 jt_563_11_3.1 jt_563_11_3.2.1 jt_563_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_563_11 : coverOK0F key_563_11 fs_563_11 = true := by decide +kernel
theorem ent0_563_11 : entryOK0F (tailP 563 0) (tailP 563 1) (tailP 563 2) key_563_11 fs_563_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_563_11
    (by simp only [fs_563_11, List.all_cons, List.all_nil, jok_563_11_0, jok_563_11_1, jok_563_11_2, jok_563_11_3, Bool.and_true])
theorem ok_563_11 : ffKeyOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_563_11 ak_ok_563_11 ap_ok_563_11 (key_563_11, es_563_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_563_11
    (Or.inr ⟨(key_563_11, fs_563_11), List.mem_cons_self, rfl, ent0_563_11⟩)
set_option maxRecDepth 100000 in
theorem kn_563 : allNonneg (toM (tailP 563 4)) = true ∧ allNonneg (toM (tailP 563 8)) = true := by
  constructor <;> decide +kernel
theorem ok_563 : ffOK 563 mp_563 ak_563 ap_563 dv_563 dv0_563 = true := ffOK_of _ _ _ _ _ _ kn_563.1 kn_563.2 (fun k hk => by
  interval_cases k
  · exact ok_563_0
  · exact ok_563_1
  · exact ok_563_2
  · exact ok_563_3
  · exact ok_563_4
  · exact ok_563_5
  · exact ok_563_6
  · exact ok_563_7
  · exact ok_563_8
  · exact ok_563_9
  · exact ok_563_10
  · exact ok_563_11
  · exact ok_563_12
  · exact ok_563_13
  · exact ok_563_14
  · exact ok_563_15)

set_option maxRecDepth 100000 in
theorem ok_587_0 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_1 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_2 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_4 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_5 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_6 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_7 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_8 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_9 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_10 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_12 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_13 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_14 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_587_15 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_587_3 : alOK 587 ak_587 3 4 5 key_587_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_587_3 : alOK 587 ap_587 6 8 7 key_587_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_0 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_0.1 it_587_3_0.2.1 it_587_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_1 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_1.1 it_587_3_1.2.1 it_587_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_2 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_2.1 it_587_3_2.2.1 it_587_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_3 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_3.1 it_587_3_3.2.1 it_587_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_4 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_4.1 it_587_3_4.2.1 it_587_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_5 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_5.1 it_587_3_5.2.1 it_587_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_6 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_6.1 it_587_3_6.2.1 it_587_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_7 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_7.1 it_587_3_7.2.1 it_587_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_8 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_8.1 it_587_3_8.2.1 it_587_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_3_9 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 it_587_3_9.1 it_587_3_9.2.1 it_587_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_587_3 : coverOKF key_587_3 es_587_3 = true := by decide +kernel
theorem ent_587_3 : entryOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_3 es_587_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_587_3
    (by simp only [es_587_3, List.all_cons, List.all_nil, iok_587_3_0, iok_587_3_1, iok_587_3_2, iok_587_3_3, iok_587_3_4, iok_587_3_5, iok_587_3_6, iok_587_3_7, iok_587_3_8, iok_587_3_9, Bool.and_true])
theorem ok_587_3 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_587_3 ak_ok_587_3 ap_ok_587_3 (key_587_3, es_587_3) List.mem_cons_self rfl ent_587_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_587_11 : alOK 587 ak_587 3 4 5 key_587_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_587_11 : alOK 587 ap_587 6 8 7 key_587_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_0 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_0.1 it_587_11_0.2.1 it_587_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_1 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_1.1 it_587_11_1.2.1 it_587_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_2 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_2.1 it_587_11_2.2.1 it_587_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_3 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_3.1 it_587_11_3.2.1 it_587_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_4 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_4.1 it_587_11_4.2.1 it_587_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_5 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_5.1 it_587_11_5.2.1 it_587_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_6 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_6.1 it_587_11_6.2.1 it_587_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_7 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_7.1 it_587_11_7.2.1 it_587_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_8 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_8.1 it_587_11_8.2.1 it_587_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_9 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_9.1 it_587_11_9.2.1 it_587_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_10 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_10.1 it_587_11_10.2.1 it_587_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_11 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_11.1 it_587_11_11.2.1 it_587_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_587_11_12 : itemOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 it_587_11_12.1 it_587_11_12.2.1 it_587_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_587_11 : coverOKF key_587_11 es_587_11 = true := by decide +kernel
theorem ent_587_11 : entryOKF (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 es_587_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_587_11
    (by simp only [es_587_11, List.all_cons, List.all_nil, iok_587_11_0, iok_587_11_1, iok_587_11_2, iok_587_11_3, iok_587_11_4, iok_587_11_5, iok_587_11_6, iok_587_11_7, iok_587_11_8, iok_587_11_9, iok_587_11_10, iok_587_11_11, iok_587_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_587_11_0 : itemOK0F (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 jt_587_11_0.1 jt_587_11_0.2.1 jt_587_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_587_11_1 : itemOK0F (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 jt_587_11_1.1 jt_587_11_1.2.1 jt_587_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_587_11_2 : itemOK0F (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 jt_587_11_2.1 jt_587_11_2.2.1 jt_587_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_587_11_3 : itemOK0F (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 jt_587_11_3.1 jt_587_11_3.2.1 jt_587_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_587_11 : coverOK0F key_587_11 fs_587_11 = true := by decide +kernel
theorem ent0_587_11 : entryOK0F (tailP 587 0) (tailP 587 1) (tailP 587 2) key_587_11 fs_587_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_587_11
    (by simp only [fs_587_11, List.all_cons, List.all_nil, jok_587_11_0, jok_587_11_1, jok_587_11_2, jok_587_11_3, Bool.and_true])
theorem ok_587_11 : ffKeyOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_587_11 ak_ok_587_11 ap_ok_587_11 (key_587_11, es_587_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_587_11
    (Or.inr ⟨(key_587_11, fs_587_11), List.mem_cons_self, rfl, ent0_587_11⟩)
set_option maxRecDepth 100000 in
theorem kn_587 : allNonneg (toM (tailP 587 4)) = true ∧ allNonneg (toM (tailP 587 8)) = true := by
  constructor <;> decide +kernel
theorem ok_587 : ffOK 587 mp_587 ak_587 ap_587 dv_587 dv0_587 = true := ffOK_of _ _ _ _ _ _ kn_587.1 kn_587.2 (fun k hk => by
  interval_cases k
  · exact ok_587_0
  · exact ok_587_1
  · exact ok_587_2
  · exact ok_587_3
  · exact ok_587_4
  · exact ok_587_5
  · exact ok_587_6
  · exact ok_587_7
  · exact ok_587_8
  · exact ok_587_9
  · exact ok_587_10
  · exact ok_587_11
  · exact ok_587_12
  · exact ok_587_13
  · exact ok_587_14
  · exact ok_587_15)

set_option maxRecDepth 100000 in
theorem ok_591_0 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_1 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_2 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_4 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_5 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_6 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_7 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_8 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_9 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_10 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_12 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_13 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_14 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_591_15 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_591_3 : alOK 591 ak_591 3 4 5 key_591_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_591_3 : alOK 591 ap_591 6 8 7 key_591_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_0 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_0.1 it_591_3_0.2.1 it_591_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_1 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_1.1 it_591_3_1.2.1 it_591_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_2 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_2.1 it_591_3_2.2.1 it_591_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_3 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_3.1 it_591_3_3.2.1 it_591_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_4 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_4.1 it_591_3_4.2.1 it_591_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_5 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_5.1 it_591_3_5.2.1 it_591_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_6 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_6.1 it_591_3_6.2.1 it_591_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_7 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_7.1 it_591_3_7.2.1 it_591_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_8 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_8.1 it_591_3_8.2.1 it_591_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_3_9 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 it_591_3_9.1 it_591_3_9.2.1 it_591_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_591_3 : coverOKF key_591_3 es_591_3 = true := by decide +kernel
theorem ent_591_3 : entryOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_3 es_591_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_591_3
    (by simp only [es_591_3, List.all_cons, List.all_nil, iok_591_3_0, iok_591_3_1, iok_591_3_2, iok_591_3_3, iok_591_3_4, iok_591_3_5, iok_591_3_6, iok_591_3_7, iok_591_3_8, iok_591_3_9, Bool.and_true])
theorem ok_591_3 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_591_3 ak_ok_591_3 ap_ok_591_3 (key_591_3, es_591_3) List.mem_cons_self rfl ent_591_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_591_11 : alOK 591 ak_591 3 4 5 key_591_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_591_11 : alOK 591 ap_591 6 8 7 key_591_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_0 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_0.1 it_591_11_0.2.1 it_591_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_1 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_1.1 it_591_11_1.2.1 it_591_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_2 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_2.1 it_591_11_2.2.1 it_591_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_3 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_3.1 it_591_11_3.2.1 it_591_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_4 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_4.1 it_591_11_4.2.1 it_591_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_5 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_5.1 it_591_11_5.2.1 it_591_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_6 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_6.1 it_591_11_6.2.1 it_591_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_7 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_7.1 it_591_11_7.2.1 it_591_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_8 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_8.1 it_591_11_8.2.1 it_591_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_9 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_9.1 it_591_11_9.2.1 it_591_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_10 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_10.1 it_591_11_10.2.1 it_591_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_11 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_11.1 it_591_11_11.2.1 it_591_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_591_11_12 : itemOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 it_591_11_12.1 it_591_11_12.2.1 it_591_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_591_11 : coverOKF key_591_11 es_591_11 = true := by decide +kernel
theorem ent_591_11 : entryOKF (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 es_591_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_591_11
    (by simp only [es_591_11, List.all_cons, List.all_nil, iok_591_11_0, iok_591_11_1, iok_591_11_2, iok_591_11_3, iok_591_11_4, iok_591_11_5, iok_591_11_6, iok_591_11_7, iok_591_11_8, iok_591_11_9, iok_591_11_10, iok_591_11_11, iok_591_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_591_11_0 : itemOK0F (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 jt_591_11_0.1 jt_591_11_0.2.1 jt_591_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_591_11_1 : itemOK0F (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 jt_591_11_1.1 jt_591_11_1.2.1 jt_591_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_591_11_2 : itemOK0F (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 jt_591_11_2.1 jt_591_11_2.2.1 jt_591_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_591_11_3 : itemOK0F (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 jt_591_11_3.1 jt_591_11_3.2.1 jt_591_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_591_11 : coverOK0F key_591_11 fs_591_11 = true := by decide +kernel
theorem ent0_591_11 : entryOK0F (tailP 591 0) (tailP 591 1) (tailP 591 2) key_591_11 fs_591_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_591_11
    (by simp only [fs_591_11, List.all_cons, List.all_nil, jok_591_11_0, jok_591_11_1, jok_591_11_2, jok_591_11_3, Bool.and_true])
theorem ok_591_11 : ffKeyOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_591_11 ak_ok_591_11 ap_ok_591_11 (key_591_11, es_591_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_591_11
    (Or.inr ⟨(key_591_11, fs_591_11), List.mem_cons_self, rfl, ent0_591_11⟩)
set_option maxRecDepth 100000 in
theorem kn_591 : allNonneg (toM (tailP 591 4)) = true ∧ allNonneg (toM (tailP 591 8)) = true := by
  constructor <;> decide +kernel
theorem ok_591 : ffOK 591 mp_591 ak_591 ap_591 dv_591 dv0_591 = true := ffOK_of _ _ _ _ _ _ kn_591.1 kn_591.2 (fun k hk => by
  interval_cases k
  · exact ok_591_0
  · exact ok_591_1
  · exact ok_591_2
  · exact ok_591_3
  · exact ok_591_4
  · exact ok_591_5
  · exact ok_591_6
  · exact ok_591_7
  · exact ok_591_8
  · exact ok_591_9
  · exact ok_591_10
  · exact ok_591_11
  · exact ok_591_12
  · exact ok_591_13
  · exact ok_591_14
  · exact ok_591_15)

end EL.FF.Data1
