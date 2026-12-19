/- Phase 13: kernel checks of the first-family tails of FFData4 (one declaration per key, item or cover). -/
import EnzymeLoadingLean.FFData4
namespace EL.FF.Data4
open EL EL.Vx EL.FF EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_1053_0 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_1 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_2 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_4 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_5 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_6 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_7 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_8 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_9 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_10 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_12 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_13 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_14 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1053_15 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1053_3 : alOK 1053 ak_1053 3 4 5 key_1053_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1053_3 : alOK 1053 ap_1053 6 8 7 key_1053_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_0 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_0.1 it_1053_3_0.2.1 it_1053_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_1 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_1.1 it_1053_3_1.2.1 it_1053_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_2 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_2.1 it_1053_3_2.2.1 it_1053_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_3 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_3.1 it_1053_3_3.2.1 it_1053_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_4 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_4.1 it_1053_3_4.2.1 it_1053_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_5 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_5.1 it_1053_3_5.2.1 it_1053_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_6 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_6.1 it_1053_3_6.2.1 it_1053_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_7 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_7.1 it_1053_3_7.2.1 it_1053_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_8 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_8.1 it_1053_3_8.2.1 it_1053_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_3_9 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 it_1053_3_9.1 it_1053_3_9.2.1 it_1053_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1053_3 : coverOKF key_1053_3 es_1053_3 = true := by decide +kernel
theorem ent_1053_3 : entryOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_3 es_1053_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1053_3
    (by simp only [es_1053_3, List.all_cons, List.all_nil, iok_1053_3_0, iok_1053_3_1, iok_1053_3_2, iok_1053_3_3, iok_1053_3_4, iok_1053_3_5, iok_1053_3_6, iok_1053_3_7, iok_1053_3_8, iok_1053_3_9, Bool.and_true])
theorem ok_1053_3 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1053_3 ak_ok_1053_3 ap_ok_1053_3 (key_1053_3, es_1053_3) List.mem_cons_self rfl ent_1053_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1053_11 : alOK 1053 ak_1053 3 4 5 key_1053_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1053_11 : alOK 1053 ap_1053 6 8 7 key_1053_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_0 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_0.1 it_1053_11_0.2.1 it_1053_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_1 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_1.1 it_1053_11_1.2.1 it_1053_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_2 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_2.1 it_1053_11_2.2.1 it_1053_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_3 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_3.1 it_1053_11_3.2.1 it_1053_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_4 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_4.1 it_1053_11_4.2.1 it_1053_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_5 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_5.1 it_1053_11_5.2.1 it_1053_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_6 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_6.1 it_1053_11_6.2.1 it_1053_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_7 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_7.1 it_1053_11_7.2.1 it_1053_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_8 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_8.1 it_1053_11_8.2.1 it_1053_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_9 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_9.1 it_1053_11_9.2.1 it_1053_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_10 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_10.1 it_1053_11_10.2.1 it_1053_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_11 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_11.1 it_1053_11_11.2.1 it_1053_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1053_11_12 : itemOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 it_1053_11_12.1 it_1053_11_12.2.1 it_1053_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1053_11 : coverOKF key_1053_11 es_1053_11 = true := by decide +kernel
theorem ent_1053_11 : entryOKF (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 es_1053_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1053_11
    (by simp only [es_1053_11, List.all_cons, List.all_nil, iok_1053_11_0, iok_1053_11_1, iok_1053_11_2, iok_1053_11_3, iok_1053_11_4, iok_1053_11_5, iok_1053_11_6, iok_1053_11_7, iok_1053_11_8, iok_1053_11_9, iok_1053_11_10, iok_1053_11_11, iok_1053_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1053_11_0 : itemOK0F (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 jt_1053_11_0.1 jt_1053_11_0.2.1 jt_1053_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1053_11_1 : itemOK0F (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 jt_1053_11_1.1 jt_1053_11_1.2.1 jt_1053_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1053_11_2 : itemOK0F (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 jt_1053_11_2.1 jt_1053_11_2.2.1 jt_1053_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1053_11_3 : itemOK0F (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 jt_1053_11_3.1 jt_1053_11_3.2.1 jt_1053_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1053_11 : coverOK0F key_1053_11 fs_1053_11 = true := by decide +kernel
theorem ent0_1053_11 : entryOK0F (tailP 1053 0) (tailP 1053 1) (tailP 1053 2) key_1053_11 fs_1053_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1053_11
    (by simp only [fs_1053_11, List.all_cons, List.all_nil, jok_1053_11_0, jok_1053_11_1, jok_1053_11_2, jok_1053_11_3, Bool.and_true])
theorem ok_1053_11 : ffKeyOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1053_11 ak_ok_1053_11 ap_ok_1053_11 (key_1053_11, es_1053_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1053_11
    (Or.inr ⟨(key_1053_11, fs_1053_11), List.mem_cons_self, rfl, ent0_1053_11⟩)
set_option maxRecDepth 100000 in
theorem kn_1053 : allNonneg (toM (tailP 1053 4)) = true ∧ allNonneg (toM (tailP 1053 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1053 : ffOK 1053 mp_1053 ak_1053 ap_1053 dv_1053 dv0_1053 = true := ffOK_of _ _ _ _ _ _ kn_1053.1 kn_1053.2 (fun k hk => by
  interval_cases k
  · exact ok_1053_0
  · exact ok_1053_1
  · exact ok_1053_2
  · exact ok_1053_3
  · exact ok_1053_4
  · exact ok_1053_5
  · exact ok_1053_6
  · exact ok_1053_7
  · exact ok_1053_8
  · exact ok_1053_9
  · exact ok_1053_10
  · exact ok_1053_11
  · exact ok_1053_12
  · exact ok_1053_13
  · exact ok_1053_14
  · exact ok_1053_15)

set_option maxRecDepth 100000 in
theorem ok_1057_0 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_1 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_2 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_4 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_5 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_6 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_7 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_8 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_9 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_10 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_12 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_13 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_14 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1057_15 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1057_3 : alOK 1057 ak_1057 3 4 5 key_1057_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1057_3 : alOK 1057 ap_1057 6 8 7 key_1057_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_0 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_0.1 it_1057_3_0.2.1 it_1057_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_1 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_1.1 it_1057_3_1.2.1 it_1057_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_2 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_2.1 it_1057_3_2.2.1 it_1057_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_3 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_3.1 it_1057_3_3.2.1 it_1057_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_4 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_4.1 it_1057_3_4.2.1 it_1057_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_5 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_5.1 it_1057_3_5.2.1 it_1057_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_6 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_6.1 it_1057_3_6.2.1 it_1057_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_7 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_7.1 it_1057_3_7.2.1 it_1057_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_8 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_8.1 it_1057_3_8.2.1 it_1057_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_3_9 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 it_1057_3_9.1 it_1057_3_9.2.1 it_1057_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1057_3 : coverOKF key_1057_3 es_1057_3 = true := by decide +kernel
theorem ent_1057_3 : entryOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_3 es_1057_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1057_3
    (by simp only [es_1057_3, List.all_cons, List.all_nil, iok_1057_3_0, iok_1057_3_1, iok_1057_3_2, iok_1057_3_3, iok_1057_3_4, iok_1057_3_5, iok_1057_3_6, iok_1057_3_7, iok_1057_3_8, iok_1057_3_9, Bool.and_true])
theorem ok_1057_3 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1057_3 ak_ok_1057_3 ap_ok_1057_3 (key_1057_3, es_1057_3) List.mem_cons_self rfl ent_1057_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1057_11 : alOK 1057 ak_1057 3 4 5 key_1057_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1057_11 : alOK 1057 ap_1057 6 8 7 key_1057_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_0 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_0.1 it_1057_11_0.2.1 it_1057_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_1 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_1.1 it_1057_11_1.2.1 it_1057_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_2 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_2.1 it_1057_11_2.2.1 it_1057_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_3 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_3.1 it_1057_11_3.2.1 it_1057_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_4 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_4.1 it_1057_11_4.2.1 it_1057_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_5 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_5.1 it_1057_11_5.2.1 it_1057_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_6 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_6.1 it_1057_11_6.2.1 it_1057_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_7 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_7.1 it_1057_11_7.2.1 it_1057_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_8 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_8.1 it_1057_11_8.2.1 it_1057_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_9 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_9.1 it_1057_11_9.2.1 it_1057_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_10 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_10.1 it_1057_11_10.2.1 it_1057_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_11 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_11.1 it_1057_11_11.2.1 it_1057_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1057_11_12 : itemOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 it_1057_11_12.1 it_1057_11_12.2.1 it_1057_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1057_11 : coverOKF key_1057_11 es_1057_11 = true := by decide +kernel
theorem ent_1057_11 : entryOKF (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 es_1057_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1057_11
    (by simp only [es_1057_11, List.all_cons, List.all_nil, iok_1057_11_0, iok_1057_11_1, iok_1057_11_2, iok_1057_11_3, iok_1057_11_4, iok_1057_11_5, iok_1057_11_6, iok_1057_11_7, iok_1057_11_8, iok_1057_11_9, iok_1057_11_10, iok_1057_11_11, iok_1057_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1057_11_0 : itemOK0F (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 jt_1057_11_0.1 jt_1057_11_0.2.1 jt_1057_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1057_11_1 : itemOK0F (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 jt_1057_11_1.1 jt_1057_11_1.2.1 jt_1057_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1057_11_2 : itemOK0F (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 jt_1057_11_2.1 jt_1057_11_2.2.1 jt_1057_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1057_11_3 : itemOK0F (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 jt_1057_11_3.1 jt_1057_11_3.2.1 jt_1057_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1057_11 : coverOK0F key_1057_11 fs_1057_11 = true := by decide +kernel
theorem ent0_1057_11 : entryOK0F (tailP 1057 0) (tailP 1057 1) (tailP 1057 2) key_1057_11 fs_1057_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1057_11
    (by simp only [fs_1057_11, List.all_cons, List.all_nil, jok_1057_11_0, jok_1057_11_1, jok_1057_11_2, jok_1057_11_3, Bool.and_true])
theorem ok_1057_11 : ffKeyOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1057_11 ak_ok_1057_11 ap_ok_1057_11 (key_1057_11, es_1057_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1057_11
    (Or.inr ⟨(key_1057_11, fs_1057_11), List.mem_cons_self, rfl, ent0_1057_11⟩)
set_option maxRecDepth 100000 in
theorem kn_1057 : allNonneg (toM (tailP 1057 4)) = true ∧ allNonneg (toM (tailP 1057 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1057 : ffOK 1057 mp_1057 ak_1057 ap_1057 dv_1057 dv0_1057 = true := ffOK_of _ _ _ _ _ _ kn_1057.1 kn_1057.2 (fun k hk => by
  interval_cases k
  · exact ok_1057_0
  · exact ok_1057_1
  · exact ok_1057_2
  · exact ok_1057_3
  · exact ok_1057_4
  · exact ok_1057_5
  · exact ok_1057_6
  · exact ok_1057_7
  · exact ok_1057_8
  · exact ok_1057_9
  · exact ok_1057_10
  · exact ok_1057_11
  · exact ok_1057_12
  · exact ok_1057_13
  · exact ok_1057_14
  · exact ok_1057_15)

set_option maxRecDepth 100000 in
theorem ok_1220_0 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_1 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_2 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_4 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_5 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_6 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_7 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_8 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_9 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_10 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_12 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_13 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_14 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1220_15 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1220_3 : alOK 1220 ak_1220 3 4 5 key_1220_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1220_3 : alOK 1220 ap_1220 6 8 7 key_1220_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_0 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_0.1 it_1220_3_0.2.1 it_1220_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_1 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_1.1 it_1220_3_1.2.1 it_1220_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_2 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_2.1 it_1220_3_2.2.1 it_1220_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_3 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_3.1 it_1220_3_3.2.1 it_1220_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_4 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_4.1 it_1220_3_4.2.1 it_1220_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_5 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_5.1 it_1220_3_5.2.1 it_1220_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_6 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_6.1 it_1220_3_6.2.1 it_1220_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_7 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_7.1 it_1220_3_7.2.1 it_1220_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_8 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_8.1 it_1220_3_8.2.1 it_1220_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_3_9 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 it_1220_3_9.1 it_1220_3_9.2.1 it_1220_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1220_3 : coverOKF key_1220_3 es_1220_3 = true := by decide +kernel
theorem ent_1220_3 : entryOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_3 es_1220_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1220_3
    (by simp only [es_1220_3, List.all_cons, List.all_nil, iok_1220_3_0, iok_1220_3_1, iok_1220_3_2, iok_1220_3_3, iok_1220_3_4, iok_1220_3_5, iok_1220_3_6, iok_1220_3_7, iok_1220_3_8, iok_1220_3_9, Bool.and_true])
theorem ok_1220_3 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1220_3 ak_ok_1220_3 ap_ok_1220_3 (key_1220_3, es_1220_3) List.mem_cons_self rfl ent_1220_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1220_11 : alOK 1220 ak_1220 3 4 5 key_1220_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1220_11 : alOK 1220 ap_1220 6 8 7 key_1220_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_0 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_0.1 it_1220_11_0.2.1 it_1220_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_1 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_1.1 it_1220_11_1.2.1 it_1220_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_2 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_2.1 it_1220_11_2.2.1 it_1220_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_3 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_3.1 it_1220_11_3.2.1 it_1220_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_4 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_4.1 it_1220_11_4.2.1 it_1220_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_5 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_5.1 it_1220_11_5.2.1 it_1220_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_6 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_6.1 it_1220_11_6.2.1 it_1220_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_7 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_7.1 it_1220_11_7.2.1 it_1220_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_8 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_8.1 it_1220_11_8.2.1 it_1220_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_9 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_9.1 it_1220_11_9.2.1 it_1220_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_10 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_10.1 it_1220_11_10.2.1 it_1220_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_11 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_11.1 it_1220_11_11.2.1 it_1220_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1220_11_12 : itemOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 it_1220_11_12.1 it_1220_11_12.2.1 it_1220_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1220_11 : coverOKF key_1220_11 es_1220_11 = true := by decide +kernel
theorem ent_1220_11 : entryOKF (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 es_1220_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1220_11
    (by simp only [es_1220_11, List.all_cons, List.all_nil, iok_1220_11_0, iok_1220_11_1, iok_1220_11_2, iok_1220_11_3, iok_1220_11_4, iok_1220_11_5, iok_1220_11_6, iok_1220_11_7, iok_1220_11_8, iok_1220_11_9, iok_1220_11_10, iok_1220_11_11, iok_1220_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1220_11_0 : itemOK0F (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 jt_1220_11_0.1 jt_1220_11_0.2.1 jt_1220_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1220_11_1 : itemOK0F (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 jt_1220_11_1.1 jt_1220_11_1.2.1 jt_1220_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1220_11_2 : itemOK0F (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 jt_1220_11_2.1 jt_1220_11_2.2.1 jt_1220_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1220_11_3 : itemOK0F (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 jt_1220_11_3.1 jt_1220_11_3.2.1 jt_1220_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1220_11 : coverOK0F key_1220_11 fs_1220_11 = true := by decide +kernel
theorem ent0_1220_11 : entryOK0F (tailP 1220 0) (tailP 1220 1) (tailP 1220 2) key_1220_11 fs_1220_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1220_11
    (by simp only [fs_1220_11, List.all_cons, List.all_nil, jok_1220_11_0, jok_1220_11_1, jok_1220_11_2, jok_1220_11_3, Bool.and_true])
theorem ok_1220_11 : ffKeyOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1220_11 ak_ok_1220_11 ap_ok_1220_11 (key_1220_11, es_1220_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1220_11
    (Or.inr ⟨(key_1220_11, fs_1220_11), List.mem_cons_self, rfl, ent0_1220_11⟩)
set_option maxRecDepth 100000 in
theorem kn_1220 : allNonneg (toM (tailP 1220 4)) = true ∧ allNonneg (toM (tailP 1220 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1220 : ffOK 1220 mp_1220 ak_1220 ap_1220 dv_1220 dv0_1220 = true := ffOK_of _ _ _ _ _ _ kn_1220.1 kn_1220.2 (fun k hk => by
  interval_cases k
  · exact ok_1220_0
  · exact ok_1220_1
  · exact ok_1220_2
  · exact ok_1220_3
  · exact ok_1220_4
  · exact ok_1220_5
  · exact ok_1220_6
  · exact ok_1220_7
  · exact ok_1220_8
  · exact ok_1220_9
  · exact ok_1220_10
  · exact ok_1220_11
  · exact ok_1220_12
  · exact ok_1220_13
  · exact ok_1220_14
  · exact ok_1220_15)

set_option maxRecDepth 100000 in
theorem ok_1224_0 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_1 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_2 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_4 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 4 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_5 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_6 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_7 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_8 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_9 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_10 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_12 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 12 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_13 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_14 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_1224_15 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_1224_3 : alOK 1224 ak_1224 3 4 5 key_1224_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1224_3 : alOK 1224 ap_1224 6 8 7 key_1224_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_0 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_0.1 it_1224_3_0.2.1 it_1224_3_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_1 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_1.1 it_1224_3_1.2.1 it_1224_3_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_2 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_2.1 it_1224_3_2.2.1 it_1224_3_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_3 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_3.1 it_1224_3_3.2.1 it_1224_3_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_4 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_4.1 it_1224_3_4.2.1 it_1224_3_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_5 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_5.1 it_1224_3_5.2.1 it_1224_3_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_6 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_6.1 it_1224_3_6.2.1 it_1224_3_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_7 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_7.1 it_1224_3_7.2.1 it_1224_3_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_8 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_8.1 it_1224_3_8.2.1 it_1224_3_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_3_9 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 it_1224_3_9.1 it_1224_3_9.2.1 it_1224_3_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1224_3 : coverOKF key_1224_3 es_1224_3 = true := by decide +kernel
theorem ent_1224_3 : entryOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_3 es_1224_3 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1224_3
    (by simp only [es_1224_3, List.all_cons, List.all_nil, iok_1224_3_0, iok_1224_3_1, iok_1224_3_2, iok_1224_3_3, iok_1224_3_4, iok_1224_3_5, iok_1224_3_6, iok_1224_3_7, iok_1224_3_8, iok_1224_3_9, Bool.and_true])
theorem ok_1224_3 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 3 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1224_3 ak_ok_1224_3 ap_ok_1224_3 (key_1224_3, es_1224_3) List.mem_cons_self rfl ent_1224_3
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_1224_11 : alOK 1224 ak_1224 3 4 5 key_1224_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_1224_11 : alOK 1224 ap_1224 6 8 7 key_1224_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_0 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_0.1 it_1224_11_0.2.1 it_1224_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_1 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_1.1 it_1224_11_1.2.1 it_1224_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_2 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_2.1 it_1224_11_2.2.1 it_1224_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_3 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_3.1 it_1224_11_3.2.1 it_1224_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_4 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_4.1 it_1224_11_4.2.1 it_1224_11_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_5 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_5.1 it_1224_11_5.2.1 it_1224_11_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_6 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_6.1 it_1224_11_6.2.1 it_1224_11_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_7 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_7.1 it_1224_11_7.2.1 it_1224_11_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_8 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_8.1 it_1224_11_8.2.1 it_1224_11_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_9 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_9.1 it_1224_11_9.2.1 it_1224_11_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_10 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_10.1 it_1224_11_10.2.1 it_1224_11_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_11 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_11.1 it_1224_11_11.2.1 it_1224_11_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_1224_11_12 : itemOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 it_1224_11_12.1 it_1224_11_12.2.1 it_1224_11_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_1224_11 : coverOKF key_1224_11 es_1224_11 = true := by decide +kernel
theorem ent_1224_11 : entryOKF (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 es_1224_11 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_1224_11
    (by simp only [es_1224_11, List.all_cons, List.all_nil, iok_1224_11_0, iok_1224_11_1, iok_1224_11_2, iok_1224_11_3, iok_1224_11_4, iok_1224_11_5, iok_1224_11_6, iok_1224_11_7, iok_1224_11_8, iok_1224_11_9, iok_1224_11_10, iok_1224_11_11, iok_1224_11_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_1224_11_0 : itemOK0F (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 jt_1224_11_0.1 jt_1224_11_0.2.1 jt_1224_11_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1224_11_1 : itemOK0F (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 jt_1224_11_1.1 jt_1224_11_1.2.1 jt_1224_11_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1224_11_2 : itemOK0F (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 jt_1224_11_2.1 jt_1224_11_2.2.1 jt_1224_11_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_1224_11_3 : itemOK0F (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 jt_1224_11_3.1 jt_1224_11_3.2.1 jt_1224_11_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_1224_11 : coverOK0F key_1224_11 fs_1224_11 = true := by decide +kernel
theorem ent0_1224_11 : entryOK0F (tailP 1224 0) (tailP 1224 1) (tailP 1224 2) key_1224_11 fs_1224_11 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_1224_11
    (by simp only [fs_1224_11, List.all_cons, List.all_nil, jok_1224_11_0, jok_1224_11_1, jok_1224_11_2, jok_1224_11_3, Bool.and_true])
theorem ok_1224_11 : ffKeyOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 (caseList.getD 11 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_1224_11 ak_ok_1224_11 ap_ok_1224_11 (key_1224_11, es_1224_11) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_1224_11
    (Or.inr ⟨(key_1224_11, fs_1224_11), List.mem_cons_self, rfl, ent0_1224_11⟩)
set_option maxRecDepth 100000 in
theorem kn_1224 : allNonneg (toM (tailP 1224 4)) = true ∧ allNonneg (toM (tailP 1224 8)) = true := by
  constructor <;> decide +kernel
theorem ok_1224 : ffOK 1224 mp_1224 ak_1224 ap_1224 dv_1224 dv0_1224 = true := ffOK_of _ _ _ _ _ _ kn_1224.1 kn_1224.2 (fun k hk => by
  interval_cases k
  · exact ok_1224_0
  · exact ok_1224_1
  · exact ok_1224_2
  · exact ok_1224_3
  · exact ok_1224_4
  · exact ok_1224_5
  · exact ok_1224_6
  · exact ok_1224_7
  · exact ok_1224_8
  · exact ok_1224_9
  · exact ok_1224_10
  · exact ok_1224_11
  · exact ok_1224_12
  · exact ok_1224_13
  · exact ok_1224_14
  · exact ok_1224_15)

end EL.FF.Data4
