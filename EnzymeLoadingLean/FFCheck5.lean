/- Phase 13: kernel checks of the first-family tails of FFData5 (one declaration per key, item or cover). -/
import EnzymeLoadingLean.FFData5
namespace EL.FF.Data5
open EL EL.Vx EL.FF EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_1283_0 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_1 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_2 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_3 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_5 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_6 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_7 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_8 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_9 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_10 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_11 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_13 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_14 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1283_15 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1283_4 : alOK 1283 ak_1283 3 4 5 key_1283_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1283_4 : alOK 1283 ap_1283 6 8 7 key_1283_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_0 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_0.1 it_1283_4_0.2.1 it_1283_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_1 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_1.1 it_1283_4_1.2.1 it_1283_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_2 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_2.1 it_1283_4_2.2.1 it_1283_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_3 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_3.1 it_1283_4_3.2.1 it_1283_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_4 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_4.1 it_1283_4_4.2.1 it_1283_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_5 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_5.1 it_1283_4_5.2.1 it_1283_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_6 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_6.1 it_1283_4_6.2.1 it_1283_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_7 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_7.1 it_1283_4_7.2.1 it_1283_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_8 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_8.1 it_1283_4_8.2.1 it_1283_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_4_9 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 it_1283_4_9.1 it_1283_4_9.2.1 it_1283_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1283_4 : coverOKF key_1283_4 es_1283_4 = true := by decide +kernel
theorem ent_1283_4 : entryOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_4 es_1283_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1283_4
    (by simp only [es_1283_4, List.all_cons, List.all_nil, iok_1283_4_0, iok_1283_4_1, iok_1283_4_2, iok_1283_4_3, iok_1283_4_4, iok_1283_4_5, iok_1283_4_6, iok_1283_4_7, iok_1283_4_8, iok_1283_4_9, Bool.and_true])
theorem ok_1283_4 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1283_4 ak_ok_1283_4 ap_ok_1283_4 (key_1283_4, es_1283_4) List.mem_cons_self rfl ent_1283_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1283_12 : alOK 1283 ak_1283 3 4 5 key_1283_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1283_12 : alOK 1283 ap_1283 6 8 7 key_1283_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_0 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_0.1 it_1283_12_0.2.1 it_1283_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_1 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_1.1 it_1283_12_1.2.1 it_1283_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_2 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_2.1 it_1283_12_2.2.1 it_1283_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_3 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_3.1 it_1283_12_3.2.1 it_1283_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_4 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_4.1 it_1283_12_4.2.1 it_1283_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_5 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_5.1 it_1283_12_5.2.1 it_1283_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_6 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_6.1 it_1283_12_6.2.1 it_1283_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_7 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_7.1 it_1283_12_7.2.1 it_1283_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_8 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_8.1 it_1283_12_8.2.1 it_1283_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_9 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_9.1 it_1283_12_9.2.1 it_1283_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_10 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_10.1 it_1283_12_10.2.1 it_1283_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_11 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_11.1 it_1283_12_11.2.1 it_1283_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1283_12_12 : itemOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 it_1283_12_12.1 it_1283_12_12.2.1 it_1283_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1283_12 : coverOKF key_1283_12 es_1283_12 = true := by decide +kernel
theorem ent_1283_12 : entryOKF (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 es_1283_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1283_12
    (by simp only [es_1283_12, List.all_cons, List.all_nil, iok_1283_12_0, iok_1283_12_1, iok_1283_12_2, iok_1283_12_3, iok_1283_12_4, iok_1283_12_5, iok_1283_12_6, iok_1283_12_7, iok_1283_12_8, iok_1283_12_9, iok_1283_12_10, iok_1283_12_11, iok_1283_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1283_12_0 : itemOK0F (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 jt_1283_12_0.1 jt_1283_12_0.2.1 jt_1283_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1283_12_1 : itemOK0F (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 jt_1283_12_1.1 jt_1283_12_1.2.1 jt_1283_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1283_12_2 : itemOK0F (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 jt_1283_12_2.1 jt_1283_12_2.2.1 jt_1283_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1283_12_3 : itemOK0F (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 jt_1283_12_3.1 jt_1283_12_3.2.1 jt_1283_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1283_12 : coverOK0F key_1283_12 fs_1283_12 = true := by decide +kernel
theorem ent0_1283_12 : entryOK0F (tailP 1283 0) (tailP 1283 1) (tailP 1283 2) key_1283_12 fs_1283_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1283_12
    (by simp only [fs_1283_12, List.all_cons, List.all_nil, jok_1283_12_0, jok_1283_12_1, jok_1283_12_2, jok_1283_12_3, Bool.and_true])
theorem ok_1283_12 : ffKeyOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1283_12 ak_ok_1283_12 ap_ok_1283_12 (key_1283_12, es_1283_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1283_12
    (Or.inr ⟨(key_1283_12, fs_1283_12), List.mem_cons_self, rfl, ent0_1283_12⟩)
set_option maxRecDepth 100000 in
theorem kn_1283 : allNonneg (toM (tailP 1283 4)) = true ∧ allNonneg (toM (tailP 1283 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1283 : ffOK 1283 mp_1283 ak_1283 ap_1283 dv_1283 dv0_1283 = true := ffOK_of _ _ _ _ _ _ kn_1283.1 kn_1283.2 (fun k hk => by
  interval_cases k
  · exact ok_1283_0
  · exact ok_1283_1
  · exact ok_1283_2
  · exact ok_1283_3
  · exact ok_1283_4
  · exact ok_1283_5
  · exact ok_1283_6
  · exact ok_1283_7
  · exact ok_1283_8
  · exact ok_1283_9
  · exact ok_1283_10
  · exact ok_1283_11
  · exact ok_1283_12
  · exact ok_1283_13
  · exact ok_1283_14
  · exact ok_1283_15)

set_option maxRecDepth 100000 in
theorem ok_1290_0 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_1 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_2 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_3 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_5 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_6 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_7 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_8 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_9 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_10 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_11 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_13 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_14 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1290_15 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1290_4 : alOK 1290 ak_1290 3 4 5 key_1290_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1290_4 : alOK 1290 ap_1290 6 8 7 key_1290_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_0 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_0.1 it_1290_4_0.2.1 it_1290_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_1 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_1.1 it_1290_4_1.2.1 it_1290_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_2 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_2.1 it_1290_4_2.2.1 it_1290_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_3 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_3.1 it_1290_4_3.2.1 it_1290_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_4 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_4.1 it_1290_4_4.2.1 it_1290_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_5 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_5.1 it_1290_4_5.2.1 it_1290_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_6 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_6.1 it_1290_4_6.2.1 it_1290_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_7 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_7.1 it_1290_4_7.2.1 it_1290_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_8 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_8.1 it_1290_4_8.2.1 it_1290_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_4_9 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 it_1290_4_9.1 it_1290_4_9.2.1 it_1290_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1290_4 : coverOKF key_1290_4 es_1290_4 = true := by decide +kernel
theorem ent_1290_4 : entryOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_4 es_1290_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1290_4
    (by simp only [es_1290_4, List.all_cons, List.all_nil, iok_1290_4_0, iok_1290_4_1, iok_1290_4_2, iok_1290_4_3, iok_1290_4_4, iok_1290_4_5, iok_1290_4_6, iok_1290_4_7, iok_1290_4_8, iok_1290_4_9, Bool.and_true])
theorem ok_1290_4 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1290_4 ak_ok_1290_4 ap_ok_1290_4 (key_1290_4, es_1290_4) List.mem_cons_self rfl ent_1290_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1290_12 : alOK 1290 ak_1290 3 4 5 key_1290_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1290_12 : alOK 1290 ap_1290 6 8 7 key_1290_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_0 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_0.1 it_1290_12_0.2.1 it_1290_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_1 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_1.1 it_1290_12_1.2.1 it_1290_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_2 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_2.1 it_1290_12_2.2.1 it_1290_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_3 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_3.1 it_1290_12_3.2.1 it_1290_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_4 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_4.1 it_1290_12_4.2.1 it_1290_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_5 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_5.1 it_1290_12_5.2.1 it_1290_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_6 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_6.1 it_1290_12_6.2.1 it_1290_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_7 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_7.1 it_1290_12_7.2.1 it_1290_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_8 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_8.1 it_1290_12_8.2.1 it_1290_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_9 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_9.1 it_1290_12_9.2.1 it_1290_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_10 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_10.1 it_1290_12_10.2.1 it_1290_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_11 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_11.1 it_1290_12_11.2.1 it_1290_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1290_12_12 : itemOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 it_1290_12_12.1 it_1290_12_12.2.1 it_1290_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1290_12 : coverOKF key_1290_12 es_1290_12 = true := by decide +kernel
theorem ent_1290_12 : entryOKF (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 es_1290_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1290_12
    (by simp only [es_1290_12, List.all_cons, List.all_nil, iok_1290_12_0, iok_1290_12_1, iok_1290_12_2, iok_1290_12_3, iok_1290_12_4, iok_1290_12_5, iok_1290_12_6, iok_1290_12_7, iok_1290_12_8, iok_1290_12_9, iok_1290_12_10, iok_1290_12_11, iok_1290_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1290_12_0 : itemOK0F (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 jt_1290_12_0.1 jt_1290_12_0.2.1 jt_1290_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1290_12_1 : itemOK0F (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 jt_1290_12_1.1 jt_1290_12_1.2.1 jt_1290_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1290_12_2 : itemOK0F (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 jt_1290_12_2.1 jt_1290_12_2.2.1 jt_1290_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1290_12_3 : itemOK0F (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 jt_1290_12_3.1 jt_1290_12_3.2.1 jt_1290_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1290_12 : coverOK0F key_1290_12 fs_1290_12 = true := by decide +kernel
theorem ent0_1290_12 : entryOK0F (tailP 1290 0) (tailP 1290 1) (tailP 1290 2) key_1290_12 fs_1290_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1290_12
    (by simp only [fs_1290_12, List.all_cons, List.all_nil, jok_1290_12_0, jok_1290_12_1, jok_1290_12_2, jok_1290_12_3, Bool.and_true])
theorem ok_1290_12 : ffKeyOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1290_12 ak_ok_1290_12 ap_ok_1290_12 (key_1290_12, es_1290_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1290_12
    (Or.inr ⟨(key_1290_12, fs_1290_12), List.mem_cons_self, rfl, ent0_1290_12⟩)
set_option maxRecDepth 100000 in
theorem kn_1290 : allNonneg (toM (tailP 1290 4)) = true ∧ allNonneg (toM (tailP 1290 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1290 : ffOK 1290 mp_1290 ak_1290 ap_1290 dv_1290 dv0_1290 = true := ffOK_of _ _ _ _ _ _ kn_1290.1 kn_1290.2 (fun k hk => by
  interval_cases k
  · exact ok_1290_0
  · exact ok_1290_1
  · exact ok_1290_2
  · exact ok_1290_3
  · exact ok_1290_4
  · exact ok_1290_5
  · exact ok_1290_6
  · exact ok_1290_7
  · exact ok_1290_8
  · exact ok_1290_9
  · exact ok_1290_10
  · exact ok_1290_11
  · exact ok_1290_12
  · exact ok_1290_13
  · exact ok_1290_14
  · exact ok_1290_15)

set_option maxRecDepth 100000 in
theorem ok_1753_0 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_1 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_2 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_3 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_5 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_6 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_7 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_8 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_9 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_10 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_11 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_13 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_14 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1753_15 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1753_4 : alOK 1753 ak_1753 3 4 5 key_1753_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1753_4 : alOK 1753 ap_1753 6 8 7 key_1753_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_0 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_0.1 it_1753_4_0.2.1 it_1753_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_1 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_1.1 it_1753_4_1.2.1 it_1753_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_2 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_2.1 it_1753_4_2.2.1 it_1753_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_3 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_3.1 it_1753_4_3.2.1 it_1753_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_4 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_4.1 it_1753_4_4.2.1 it_1753_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_5 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_5.1 it_1753_4_5.2.1 it_1753_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_6 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_6.1 it_1753_4_6.2.1 it_1753_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_7 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_7.1 it_1753_4_7.2.1 it_1753_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_8 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_8.1 it_1753_4_8.2.1 it_1753_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_4_9 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 it_1753_4_9.1 it_1753_4_9.2.1 it_1753_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1753_4 : coverOKF key_1753_4 es_1753_4 = true := by decide +kernel
theorem ent_1753_4 : entryOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_4 es_1753_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1753_4
    (by simp only [es_1753_4, List.all_cons, List.all_nil, iok_1753_4_0, iok_1753_4_1, iok_1753_4_2, iok_1753_4_3, iok_1753_4_4, iok_1753_4_5, iok_1753_4_6, iok_1753_4_7, iok_1753_4_8, iok_1753_4_9, Bool.and_true])
theorem ok_1753_4 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1753_4 ak_ok_1753_4 ap_ok_1753_4 (key_1753_4, es_1753_4) List.mem_cons_self rfl ent_1753_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1753_12 : alOK 1753 ak_1753 3 4 5 key_1753_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1753_12 : alOK 1753 ap_1753 6 8 7 key_1753_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_0 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_0.1 it_1753_12_0.2.1 it_1753_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_1 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_1.1 it_1753_12_1.2.1 it_1753_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_2 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_2.1 it_1753_12_2.2.1 it_1753_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_3 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_3.1 it_1753_12_3.2.1 it_1753_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_4 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_4.1 it_1753_12_4.2.1 it_1753_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_5 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_5.1 it_1753_12_5.2.1 it_1753_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_6 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_6.1 it_1753_12_6.2.1 it_1753_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_7 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_7.1 it_1753_12_7.2.1 it_1753_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_8 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_8.1 it_1753_12_8.2.1 it_1753_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_9 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_9.1 it_1753_12_9.2.1 it_1753_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_10 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_10.1 it_1753_12_10.2.1 it_1753_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_11 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_11.1 it_1753_12_11.2.1 it_1753_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1753_12_12 : itemOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 it_1753_12_12.1 it_1753_12_12.2.1 it_1753_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1753_12 : coverOKF key_1753_12 es_1753_12 = true := by decide +kernel
theorem ent_1753_12 : entryOKF (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 es_1753_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1753_12
    (by simp only [es_1753_12, List.all_cons, List.all_nil, iok_1753_12_0, iok_1753_12_1, iok_1753_12_2, iok_1753_12_3, iok_1753_12_4, iok_1753_12_5, iok_1753_12_6, iok_1753_12_7, iok_1753_12_8, iok_1753_12_9, iok_1753_12_10, iok_1753_12_11, iok_1753_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1753_12_0 : itemOK0F (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 jt_1753_12_0.1 jt_1753_12_0.2.1 jt_1753_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1753_12_1 : itemOK0F (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 jt_1753_12_1.1 jt_1753_12_1.2.1 jt_1753_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1753_12_2 : itemOK0F (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 jt_1753_12_2.1 jt_1753_12_2.2.1 jt_1753_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1753_12_3 : itemOK0F (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 jt_1753_12_3.1 jt_1753_12_3.2.1 jt_1753_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1753_12 : coverOK0F key_1753_12 fs_1753_12 = true := by decide +kernel
theorem ent0_1753_12 : entryOK0F (tailP 1753 0) (tailP 1753 1) (tailP 1753 2) key_1753_12 fs_1753_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1753_12
    (by simp only [fs_1753_12, List.all_cons, List.all_nil, jok_1753_12_0, jok_1753_12_1, jok_1753_12_2, jok_1753_12_3, Bool.and_true])
theorem ok_1753_12 : ffKeyOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1753_12 ak_ok_1753_12 ap_ok_1753_12 (key_1753_12, es_1753_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1753_12
    (Or.inr ⟨(key_1753_12, fs_1753_12), List.mem_cons_self, rfl, ent0_1753_12⟩)
set_option maxRecDepth 100000 in
theorem kn_1753 : allNonneg (toM (tailP 1753 4)) = true ∧ allNonneg (toM (tailP 1753 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1753 : ffOK 1753 mp_1753 ak_1753 ap_1753 dv_1753 dv0_1753 = true := ffOK_of _ _ _ _ _ _ kn_1753.1 kn_1753.2 (fun k hk => by
  interval_cases k
  · exact ok_1753_0
  · exact ok_1753_1
  · exact ok_1753_2
  · exact ok_1753_3
  · exact ok_1753_4
  · exact ok_1753_5
  · exact ok_1753_6
  · exact ok_1753_7
  · exact ok_1753_8
  · exact ok_1753_9
  · exact ok_1753_10
  · exact ok_1753_11
  · exact ok_1753_12
  · exact ok_1753_13
  · exact ok_1753_14
  · exact ok_1753_15)

set_option maxRecDepth 100000 in
theorem ok_1759_0 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_1 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_2 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_3 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_5 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_6 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_7 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_8 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_9 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_10 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_11 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_13 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_14 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1759_15 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1759_4 : alOK 1759 ak_1759 3 4 5 key_1759_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1759_4 : alOK 1759 ap_1759 6 8 7 key_1759_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_0 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_0.1 it_1759_4_0.2.1 it_1759_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_1 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_1.1 it_1759_4_1.2.1 it_1759_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_2 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_2.1 it_1759_4_2.2.1 it_1759_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_3 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_3.1 it_1759_4_3.2.1 it_1759_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_4 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_4.1 it_1759_4_4.2.1 it_1759_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_5 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_5.1 it_1759_4_5.2.1 it_1759_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_6 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_6.1 it_1759_4_6.2.1 it_1759_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_7 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_7.1 it_1759_4_7.2.1 it_1759_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_8 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_8.1 it_1759_4_8.2.1 it_1759_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_4_9 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 it_1759_4_9.1 it_1759_4_9.2.1 it_1759_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1759_4 : coverOKF key_1759_4 es_1759_4 = true := by decide +kernel
theorem ent_1759_4 : entryOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_4 es_1759_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1759_4
    (by simp only [es_1759_4, List.all_cons, List.all_nil, iok_1759_4_0, iok_1759_4_1, iok_1759_4_2, iok_1759_4_3, iok_1759_4_4, iok_1759_4_5, iok_1759_4_6, iok_1759_4_7, iok_1759_4_8, iok_1759_4_9, Bool.and_true])
theorem ok_1759_4 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1759_4 ak_ok_1759_4 ap_ok_1759_4 (key_1759_4, es_1759_4) List.mem_cons_self rfl ent_1759_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1759_12 : alOK 1759 ak_1759 3 4 5 key_1759_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1759_12 : alOK 1759 ap_1759 6 8 7 key_1759_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_0 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_0.1 it_1759_12_0.2.1 it_1759_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_1 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_1.1 it_1759_12_1.2.1 it_1759_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_2 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_2.1 it_1759_12_2.2.1 it_1759_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_3 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_3.1 it_1759_12_3.2.1 it_1759_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_4 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_4.1 it_1759_12_4.2.1 it_1759_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_5 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_5.1 it_1759_12_5.2.1 it_1759_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_6 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_6.1 it_1759_12_6.2.1 it_1759_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_7 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_7.1 it_1759_12_7.2.1 it_1759_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_8 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_8.1 it_1759_12_8.2.1 it_1759_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_9 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_9.1 it_1759_12_9.2.1 it_1759_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_10 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_10.1 it_1759_12_10.2.1 it_1759_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_11 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_11.1 it_1759_12_11.2.1 it_1759_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1759_12_12 : itemOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 it_1759_12_12.1 it_1759_12_12.2.1 it_1759_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1759_12 : coverOKF key_1759_12 es_1759_12 = true := by decide +kernel
theorem ent_1759_12 : entryOKF (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 es_1759_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1759_12
    (by simp only [es_1759_12, List.all_cons, List.all_nil, iok_1759_12_0, iok_1759_12_1, iok_1759_12_2, iok_1759_12_3, iok_1759_12_4, iok_1759_12_5, iok_1759_12_6, iok_1759_12_7, iok_1759_12_8, iok_1759_12_9, iok_1759_12_10, iok_1759_12_11, iok_1759_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1759_12_0 : itemOK0F (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 jt_1759_12_0.1 jt_1759_12_0.2.1 jt_1759_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1759_12_1 : itemOK0F (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 jt_1759_12_1.1 jt_1759_12_1.2.1 jt_1759_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1759_12_2 : itemOK0F (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 jt_1759_12_2.1 jt_1759_12_2.2.1 jt_1759_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1759_12_3 : itemOK0F (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 jt_1759_12_3.1 jt_1759_12_3.2.1 jt_1759_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1759_12 : coverOK0F key_1759_12 fs_1759_12 = true := by decide +kernel
theorem ent0_1759_12 : entryOK0F (tailP 1759 0) (tailP 1759 1) (tailP 1759 2) key_1759_12 fs_1759_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1759_12
    (by simp only [fs_1759_12, List.all_cons, List.all_nil, jok_1759_12_0, jok_1759_12_1, jok_1759_12_2, jok_1759_12_3, Bool.and_true])
theorem ok_1759_12 : ffKeyOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1759_12 ak_ok_1759_12 ap_ok_1759_12 (key_1759_12, es_1759_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1759_12
    (Or.inr ⟨(key_1759_12, fs_1759_12), List.mem_cons_self, rfl, ent0_1759_12⟩)
set_option maxRecDepth 100000 in
theorem kn_1759 : allNonneg (toM (tailP 1759 4)) = true ∧ allNonneg (toM (tailP 1759 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1759 : ffOK 1759 mp_1759 ak_1759 ap_1759 dv_1759 dv0_1759 = true := ffOK_of _ _ _ _ _ _ kn_1759.1 kn_1759.2 (fun k hk => by
  interval_cases k
  · exact ok_1759_0
  · exact ok_1759_1
  · exact ok_1759_2
  · exact ok_1759_3
  · exact ok_1759_4
  · exact ok_1759_5
  · exact ok_1759_6
  · exact ok_1759_7
  · exact ok_1759_8
  · exact ok_1759_9
  · exact ok_1759_10
  · exact ok_1759_11
  · exact ok_1759_12
  · exact ok_1759_13
  · exact ok_1759_14
  · exact ok_1759_15)

end EL.FF.Data5
