/- Phase 13: kernel checks of the first-family tails of FFData2 (one declaration per key, item or cover). -/
import EnzymeLoadingLean.FFData2
namespace EL.FF.Data2
open EL EL.Vx EL.FF EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_656_0 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_1 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_2 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_3 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_5 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_6 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_7 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_8 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_9 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_10 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_11 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_13 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_14 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_656_15 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_656_4 : alOK 656 ak_656 3 4 5 key_656_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_656_4 : alOK 656 ap_656 6 8 7 key_656_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_0 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_0.1 it_656_4_0.2.1 it_656_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_1 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_1.1 it_656_4_1.2.1 it_656_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_2 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_2.1 it_656_4_2.2.1 it_656_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_3 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_3.1 it_656_4_3.2.1 it_656_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_4 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_4.1 it_656_4_4.2.1 it_656_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_5 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_5.1 it_656_4_5.2.1 it_656_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_6 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_6.1 it_656_4_6.2.1 it_656_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_7 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_7.1 it_656_4_7.2.1 it_656_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_8 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_8.1 it_656_4_8.2.1 it_656_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_4_9 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 it_656_4_9.1 it_656_4_9.2.1 it_656_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_656_4 : coverOKF key_656_4 es_656_4 = true := by decide +kernel
theorem ent_656_4 : entryOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_4 es_656_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_656_4
    (by simp only [es_656_4, List.all_cons, List.all_nil, iok_656_4_0, iok_656_4_1, iok_656_4_2, iok_656_4_3, iok_656_4_4, iok_656_4_5, iok_656_4_6, iok_656_4_7, iok_656_4_8, iok_656_4_9, Bool.and_true])
theorem ok_656_4 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_656_4 ak_ok_656_4 ap_ok_656_4 (key_656_4, es_656_4) List.mem_cons_self rfl ent_656_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_656_12 : alOK 656 ak_656 3 4 5 key_656_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_656_12 : alOK 656 ap_656 6 8 7 key_656_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_0 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_0.1 it_656_12_0.2.1 it_656_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_1 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_1.1 it_656_12_1.2.1 it_656_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_2 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_2.1 it_656_12_2.2.1 it_656_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_3 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_3.1 it_656_12_3.2.1 it_656_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_4 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_4.1 it_656_12_4.2.1 it_656_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_5 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_5.1 it_656_12_5.2.1 it_656_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_6 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_6.1 it_656_12_6.2.1 it_656_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_7 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_7.1 it_656_12_7.2.1 it_656_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_8 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_8.1 it_656_12_8.2.1 it_656_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_9 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_9.1 it_656_12_9.2.1 it_656_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_10 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_10.1 it_656_12_10.2.1 it_656_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_11 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_11.1 it_656_12_11.2.1 it_656_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_656_12_12 : itemOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 it_656_12_12.1 it_656_12_12.2.1 it_656_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_656_12 : coverOKF key_656_12 es_656_12 = true := by decide +kernel
theorem ent_656_12 : entryOKF (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 es_656_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_656_12
    (by simp only [es_656_12, List.all_cons, List.all_nil, iok_656_12_0, iok_656_12_1, iok_656_12_2, iok_656_12_3, iok_656_12_4, iok_656_12_5, iok_656_12_6, iok_656_12_7, iok_656_12_8, iok_656_12_9, iok_656_12_10, iok_656_12_11, iok_656_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_656_12_0 : itemOK0F (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 jt_656_12_0.1 jt_656_12_0.2.1 jt_656_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_656_12_1 : itemOK0F (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 jt_656_12_1.1 jt_656_12_1.2.1 jt_656_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_656_12_2 : itemOK0F (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 jt_656_12_2.1 jt_656_12_2.2.1 jt_656_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_656_12_3 : itemOK0F (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 jt_656_12_3.1 jt_656_12_3.2.1 jt_656_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_656_12 : coverOK0F key_656_12 fs_656_12 = true := by decide +kernel
theorem ent0_656_12 : entryOK0F (tailP 656 0) (tailP 656 1) (tailP 656 2) key_656_12 fs_656_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_656_12
    (by simp only [fs_656_12, List.all_cons, List.all_nil, jok_656_12_0, jok_656_12_1, jok_656_12_2, jok_656_12_3, Bool.and_true])
theorem ok_656_12 : ffKeyOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_656_12 ak_ok_656_12 ap_ok_656_12 (key_656_12, es_656_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_656_12
    (Or.inr ⟨(key_656_12, fs_656_12), List.mem_cons_self, rfl, ent0_656_12⟩)
set_option maxRecDepth 100000 in
theorem kn_656 : allNonneg (toM (tailP 656 4)) = true ∧ allNonneg (toM (tailP 656 8)) = true := by
  constructor <;> decide +kernel
theorem ok_656 : ffOK 656 mp_656 ak_656 ap_656 dv_656 dv0_656 = true := ffOK_of _ _ _ _ _ _ kn_656.1 kn_656.2 (fun k hk => by
  interval_cases k
  · exact ok_656_0
  · exact ok_656_1
  · exact ok_656_2
  · exact ok_656_3
  · exact ok_656_4
  · exact ok_656_5
  · exact ok_656_6
  · exact ok_656_7
  · exact ok_656_8
  · exact ok_656_9
  · exact ok_656_10
  · exact ok_656_11
  · exact ok_656_12
  · exact ok_656_13
  · exact ok_656_14
  · exact ok_656_15)

set_option maxRecDepth 100000 in
theorem ok_663_0 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_1 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_2 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_3 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_5 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_6 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_7 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_8 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_9 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_10 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_11 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_13 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_14 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_663_15 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_663_4 : alOK 663 ak_663 3 4 5 key_663_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_663_4 : alOK 663 ap_663 6 8 7 key_663_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_0 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_0.1 it_663_4_0.2.1 it_663_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_1 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_1.1 it_663_4_1.2.1 it_663_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_2 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_2.1 it_663_4_2.2.1 it_663_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_3 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_3.1 it_663_4_3.2.1 it_663_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_4 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_4.1 it_663_4_4.2.1 it_663_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_5 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_5.1 it_663_4_5.2.1 it_663_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_6 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_6.1 it_663_4_6.2.1 it_663_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_7 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_7.1 it_663_4_7.2.1 it_663_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_8 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_8.1 it_663_4_8.2.1 it_663_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_4_9 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 it_663_4_9.1 it_663_4_9.2.1 it_663_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_663_4 : coverOKF key_663_4 es_663_4 = true := by decide +kernel
theorem ent_663_4 : entryOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_4 es_663_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_663_4
    (by simp only [es_663_4, List.all_cons, List.all_nil, iok_663_4_0, iok_663_4_1, iok_663_4_2, iok_663_4_3, iok_663_4_4, iok_663_4_5, iok_663_4_6, iok_663_4_7, iok_663_4_8, iok_663_4_9, Bool.and_true])
theorem ok_663_4 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_663_4 ak_ok_663_4 ap_ok_663_4 (key_663_4, es_663_4) List.mem_cons_self rfl ent_663_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_663_12 : alOK 663 ak_663 3 4 5 key_663_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_663_12 : alOK 663 ap_663 6 8 7 key_663_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_0 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_0.1 it_663_12_0.2.1 it_663_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_1 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_1.1 it_663_12_1.2.1 it_663_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_2 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_2.1 it_663_12_2.2.1 it_663_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_3 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_3.1 it_663_12_3.2.1 it_663_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_4 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_4.1 it_663_12_4.2.1 it_663_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_5 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_5.1 it_663_12_5.2.1 it_663_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_6 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_6.1 it_663_12_6.2.1 it_663_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_7 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_7.1 it_663_12_7.2.1 it_663_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_8 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_8.1 it_663_12_8.2.1 it_663_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_9 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_9.1 it_663_12_9.2.1 it_663_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_10 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_10.1 it_663_12_10.2.1 it_663_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_11 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_11.1 it_663_12_11.2.1 it_663_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_663_12_12 : itemOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 it_663_12_12.1 it_663_12_12.2.1 it_663_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_663_12 : coverOKF key_663_12 es_663_12 = true := by decide +kernel
theorem ent_663_12 : entryOKF (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 es_663_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_663_12
    (by simp only [es_663_12, List.all_cons, List.all_nil, iok_663_12_0, iok_663_12_1, iok_663_12_2, iok_663_12_3, iok_663_12_4, iok_663_12_5, iok_663_12_6, iok_663_12_7, iok_663_12_8, iok_663_12_9, iok_663_12_10, iok_663_12_11, iok_663_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_663_12_0 : itemOK0F (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 jt_663_12_0.1 jt_663_12_0.2.1 jt_663_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_663_12_1 : itemOK0F (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 jt_663_12_1.1 jt_663_12_1.2.1 jt_663_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_663_12_2 : itemOK0F (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 jt_663_12_2.1 jt_663_12_2.2.1 jt_663_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_663_12_3 : itemOK0F (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 jt_663_12_3.1 jt_663_12_3.2.1 jt_663_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_663_12 : coverOK0F key_663_12 fs_663_12 = true := by decide +kernel
theorem ent0_663_12 : entryOK0F (tailP 663 0) (tailP 663 1) (tailP 663 2) key_663_12 fs_663_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_663_12
    (by simp only [fs_663_12, List.all_cons, List.all_nil, jok_663_12_0, jok_663_12_1, jok_663_12_2, jok_663_12_3, Bool.and_true])
theorem ok_663_12 : ffKeyOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_663_12 ak_ok_663_12 ap_ok_663_12 (key_663_12, es_663_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_663_12
    (Or.inr ⟨(key_663_12, fs_663_12), List.mem_cons_self, rfl, ent0_663_12⟩)
set_option maxRecDepth 100000 in
theorem kn_663 : allNonneg (toM (tailP 663 4)) = true ∧ allNonneg (toM (tailP 663 8)) = true := by
  constructor <;> decide +kernel
theorem ok_663 : ffOK 663 mp_663 ak_663 ap_663 dv_663 dv0_663 = true := ffOK_of _ _ _ _ _ _ kn_663.1 kn_663.2 (fun k hk => by
  interval_cases k
  · exact ok_663_0
  · exact ok_663_1
  · exact ok_663_2
  · exact ok_663_3
  · exact ok_663_4
  · exact ok_663_5
  · exact ok_663_6
  · exact ok_663_7
  · exact ok_663_8
  · exact ok_663_9
  · exact ok_663_10
  · exact ok_663_11
  · exact ok_663_12
  · exact ok_663_13
  · exact ok_663_14
  · exact ok_663_15)

set_option maxRecDepth 100000 in
theorem ok_716_0 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_1 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_2 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_3 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_5 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_6 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_7 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_8 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_9 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_10 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_11 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_13 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_14 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_716_15 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_716_4 : alOK 716 ak_716 3 4 5 key_716_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_716_4 : alOK 716 ap_716 6 8 7 key_716_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_0 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_0.1 it_716_4_0.2.1 it_716_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_1 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_1.1 it_716_4_1.2.1 it_716_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_2 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_2.1 it_716_4_2.2.1 it_716_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_3 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_3.1 it_716_4_3.2.1 it_716_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_4 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_4.1 it_716_4_4.2.1 it_716_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_5 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_5.1 it_716_4_5.2.1 it_716_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_6 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_6.1 it_716_4_6.2.1 it_716_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_7 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_7.1 it_716_4_7.2.1 it_716_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_8 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_8.1 it_716_4_8.2.1 it_716_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_4_9 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 it_716_4_9.1 it_716_4_9.2.1 it_716_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_716_4 : coverOKF key_716_4 es_716_4 = true := by decide +kernel
theorem ent_716_4 : entryOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_4 es_716_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_716_4
    (by simp only [es_716_4, List.all_cons, List.all_nil, iok_716_4_0, iok_716_4_1, iok_716_4_2, iok_716_4_3, iok_716_4_4, iok_716_4_5, iok_716_4_6, iok_716_4_7, iok_716_4_8, iok_716_4_9, Bool.and_true])
theorem ok_716_4 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_716_4 ak_ok_716_4 ap_ok_716_4 (key_716_4, es_716_4) List.mem_cons_self rfl ent_716_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_716_12 : alOK 716 ak_716 3 4 5 key_716_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_716_12 : alOK 716 ap_716 6 8 7 key_716_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_0 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_0.1 it_716_12_0.2.1 it_716_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_1 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_1.1 it_716_12_1.2.1 it_716_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_2 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_2.1 it_716_12_2.2.1 it_716_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_3 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_3.1 it_716_12_3.2.1 it_716_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_4 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_4.1 it_716_12_4.2.1 it_716_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_5 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_5.1 it_716_12_5.2.1 it_716_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_6 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_6.1 it_716_12_6.2.1 it_716_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_7 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_7.1 it_716_12_7.2.1 it_716_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_8 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_8.1 it_716_12_8.2.1 it_716_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_9 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_9.1 it_716_12_9.2.1 it_716_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_10 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_10.1 it_716_12_10.2.1 it_716_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_11 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_11.1 it_716_12_11.2.1 it_716_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_716_12_12 : itemOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 it_716_12_12.1 it_716_12_12.2.1 it_716_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_716_12 : coverOKF key_716_12 es_716_12 = true := by decide +kernel
theorem ent_716_12 : entryOKF (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 es_716_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_716_12
    (by simp only [es_716_12, List.all_cons, List.all_nil, iok_716_12_0, iok_716_12_1, iok_716_12_2, iok_716_12_3, iok_716_12_4, iok_716_12_5, iok_716_12_6, iok_716_12_7, iok_716_12_8, iok_716_12_9, iok_716_12_10, iok_716_12_11, iok_716_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_716_12_0 : itemOK0F (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 jt_716_12_0.1 jt_716_12_0.2.1 jt_716_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_716_12_1 : itemOK0F (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 jt_716_12_1.1 jt_716_12_1.2.1 jt_716_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_716_12_2 : itemOK0F (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 jt_716_12_2.1 jt_716_12_2.2.1 jt_716_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_716_12_3 : itemOK0F (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 jt_716_12_3.1 jt_716_12_3.2.1 jt_716_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_716_12 : coverOK0F key_716_12 fs_716_12 = true := by decide +kernel
theorem ent0_716_12 : entryOK0F (tailP 716 0) (tailP 716 1) (tailP 716 2) key_716_12 fs_716_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_716_12
    (by simp only [fs_716_12, List.all_cons, List.all_nil, jok_716_12_0, jok_716_12_1, jok_716_12_2, jok_716_12_3, Bool.and_true])
theorem ok_716_12 : ffKeyOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_716_12 ak_ok_716_12 ap_ok_716_12 (key_716_12, es_716_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_716_12
    (Or.inr ⟨(key_716_12, fs_716_12), List.mem_cons_self, rfl, ent0_716_12⟩)
set_option maxRecDepth 100000 in
theorem kn_716 : allNonneg (toM (tailP 716 4)) = true ∧ allNonneg (toM (tailP 716 8)) = true := by
  constructor <;> decide +kernel
theorem ok_716 : ffOK 716 mp_716 ak_716 ap_716 dv_716 dv0_716 = true := ffOK_of _ _ _ _ _ _ kn_716.1 kn_716.2 (fun k hk => by
  interval_cases k
  · exact ok_716_0
  · exact ok_716_1
  · exact ok_716_2
  · exact ok_716_3
  · exact ok_716_4
  · exact ok_716_5
  · exact ok_716_6
  · exact ok_716_7
  · exact ok_716_8
  · exact ok_716_9
  · exact ok_716_10
  · exact ok_716_11
  · exact ok_716_12
  · exact ok_716_13
  · exact ok_716_14
  · exact ok_716_15)

set_option maxRecDepth 100000 in
theorem ok_723_0 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_1 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_2 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_3 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_5 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_6 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_7 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_8 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_9 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_10 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_11 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_13 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_14 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_723_15 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_723_4 : alOK 723 ak_723 3 4 5 key_723_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_723_4 : alOK 723 ap_723 6 8 7 key_723_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_0 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_0.1 it_723_4_0.2.1 it_723_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_1 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_1.1 it_723_4_1.2.1 it_723_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_2 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_2.1 it_723_4_2.2.1 it_723_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_3 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_3.1 it_723_4_3.2.1 it_723_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_4 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_4.1 it_723_4_4.2.1 it_723_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_5 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_5.1 it_723_4_5.2.1 it_723_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_6 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_6.1 it_723_4_6.2.1 it_723_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_7 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_7.1 it_723_4_7.2.1 it_723_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_8 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_8.1 it_723_4_8.2.1 it_723_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_4_9 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 it_723_4_9.1 it_723_4_9.2.1 it_723_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_723_4 : coverOKF key_723_4 es_723_4 = true := by decide +kernel
theorem ent_723_4 : entryOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_4 es_723_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_723_4
    (by simp only [es_723_4, List.all_cons, List.all_nil, iok_723_4_0, iok_723_4_1, iok_723_4_2, iok_723_4_3, iok_723_4_4, iok_723_4_5, iok_723_4_6, iok_723_4_7, iok_723_4_8, iok_723_4_9, Bool.and_true])
theorem ok_723_4 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_723_4 ak_ok_723_4 ap_ok_723_4 (key_723_4, es_723_4) List.mem_cons_self rfl ent_723_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_723_12 : alOK 723 ak_723 3 4 5 key_723_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_723_12 : alOK 723 ap_723 6 8 7 key_723_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_0 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_0.1 it_723_12_0.2.1 it_723_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_1 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_1.1 it_723_12_1.2.1 it_723_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_2 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_2.1 it_723_12_2.2.1 it_723_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_3 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_3.1 it_723_12_3.2.1 it_723_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_4 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_4.1 it_723_12_4.2.1 it_723_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_5 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_5.1 it_723_12_5.2.1 it_723_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_6 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_6.1 it_723_12_6.2.1 it_723_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_7 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_7.1 it_723_12_7.2.1 it_723_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_8 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_8.1 it_723_12_8.2.1 it_723_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_9 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_9.1 it_723_12_9.2.1 it_723_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_10 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_10.1 it_723_12_10.2.1 it_723_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_11 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_11.1 it_723_12_11.2.1 it_723_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_723_12_12 : itemOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 it_723_12_12.1 it_723_12_12.2.1 it_723_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_723_12 : coverOKF key_723_12 es_723_12 = true := by decide +kernel
theorem ent_723_12 : entryOKF (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 es_723_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_723_12
    (by simp only [es_723_12, List.all_cons, List.all_nil, iok_723_12_0, iok_723_12_1, iok_723_12_2, iok_723_12_3, iok_723_12_4, iok_723_12_5, iok_723_12_6, iok_723_12_7, iok_723_12_8, iok_723_12_9, iok_723_12_10, iok_723_12_11, iok_723_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_723_12_0 : itemOK0F (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 jt_723_12_0.1 jt_723_12_0.2.1 jt_723_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_723_12_1 : itemOK0F (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 jt_723_12_1.1 jt_723_12_1.2.1 jt_723_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_723_12_2 : itemOK0F (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 jt_723_12_2.1 jt_723_12_2.2.1 jt_723_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_723_12_3 : itemOK0F (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 jt_723_12_3.1 jt_723_12_3.2.1 jt_723_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_723_12 : coverOK0F key_723_12 fs_723_12 = true := by decide +kernel
theorem ent0_723_12 : entryOK0F (tailP 723 0) (tailP 723 1) (tailP 723 2) key_723_12 fs_723_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_723_12
    (by simp only [fs_723_12, List.all_cons, List.all_nil, jok_723_12_0, jok_723_12_1, jok_723_12_2, jok_723_12_3, Bool.and_true])
theorem ok_723_12 : ffKeyOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_723_12 ak_ok_723_12 ap_ok_723_12 (key_723_12, es_723_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_723_12
    (Or.inr ⟨(key_723_12, fs_723_12), List.mem_cons_self, rfl, ent0_723_12⟩)
set_option maxRecDepth 100000 in
theorem kn_723 : allNonneg (toM (tailP 723 4)) = true ∧ allNonneg (toM (tailP 723 8)) = true := by
  constructor <;> decide +kernel
theorem ok_723 : ffOK 723 mp_723 ak_723 ap_723 dv_723 dv0_723 = true := ffOK_of _ _ _ _ _ _ kn_723.1 kn_723.2 (fun k hk => by
  interval_cases k
  · exact ok_723_0
  · exact ok_723_1
  · exact ok_723_2
  · exact ok_723_3
  · exact ok_723_4
  · exact ok_723_5
  · exact ok_723_6
  · exact ok_723_7
  · exact ok_723_8
  · exact ok_723_9
  · exact ok_723_10
  · exact ok_723_11
  · exact ok_723_12
  · exact ok_723_13
  · exact ok_723_14
  · exact ok_723_15)

end EL.FF.Data2
