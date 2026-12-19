/- Phase 13: kernel checks of the first-family tails of FFData3 (one declaration per key, item or cover). -/
import EnzymeLoadingLean.FFData3
namespace EL.FF.Data3
open EL EL.Vx EL.FF EL.ULowM

set_option maxRecDepth 100000 in
theorem ok_822_0 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_1 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_2 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_3 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_5 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_6 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_7 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_8 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_9 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_10 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_11 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_13 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_14 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_822_15 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_822_4 : alOK 822 ak_822 3 4 5 key_822_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_822_4 : alOK 822 ap_822 6 8 7 key_822_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_0 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_0.1 it_822_4_0.2.1 it_822_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_1 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_1.1 it_822_4_1.2.1 it_822_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_2 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_2.1 it_822_4_2.2.1 it_822_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_3 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_3.1 it_822_4_3.2.1 it_822_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_4 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_4.1 it_822_4_4.2.1 it_822_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_5 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_5.1 it_822_4_5.2.1 it_822_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_6 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_6.1 it_822_4_6.2.1 it_822_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_7 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_7.1 it_822_4_7.2.1 it_822_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_8 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_8.1 it_822_4_8.2.1 it_822_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_4_9 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 it_822_4_9.1 it_822_4_9.2.1 it_822_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_822_4 : coverOKF key_822_4 es_822_4 = true := by decide +kernel
theorem ent_822_4 : entryOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_4 es_822_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_822_4
    (by simp only [es_822_4, List.all_cons, List.all_nil, iok_822_4_0, iok_822_4_1, iok_822_4_2, iok_822_4_3, iok_822_4_4, iok_822_4_5, iok_822_4_6, iok_822_4_7, iok_822_4_8, iok_822_4_9, Bool.and_true])
theorem ok_822_4 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_822_4 ak_ok_822_4 ap_ok_822_4 (key_822_4, es_822_4) List.mem_cons_self rfl ent_822_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_822_12 : alOK 822 ak_822 3 4 5 key_822_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_822_12 : alOK 822 ap_822 6 8 7 key_822_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_0 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_0.1 it_822_12_0.2.1 it_822_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_1 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_1.1 it_822_12_1.2.1 it_822_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_2 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_2.1 it_822_12_2.2.1 it_822_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_3 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_3.1 it_822_12_3.2.1 it_822_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_4 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_4.1 it_822_12_4.2.1 it_822_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_5 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_5.1 it_822_12_5.2.1 it_822_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_6 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_6.1 it_822_12_6.2.1 it_822_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_7 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_7.1 it_822_12_7.2.1 it_822_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_8 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_8.1 it_822_12_8.2.1 it_822_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_9 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_9.1 it_822_12_9.2.1 it_822_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_10 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_10.1 it_822_12_10.2.1 it_822_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_11 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_11.1 it_822_12_11.2.1 it_822_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_822_12_12 : itemOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 it_822_12_12.1 it_822_12_12.2.1 it_822_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_822_12 : coverOKF key_822_12 es_822_12 = true := by decide +kernel
theorem ent_822_12 : entryOKF (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 es_822_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_822_12
    (by simp only [es_822_12, List.all_cons, List.all_nil, iok_822_12_0, iok_822_12_1, iok_822_12_2, iok_822_12_3, iok_822_12_4, iok_822_12_5, iok_822_12_6, iok_822_12_7, iok_822_12_8, iok_822_12_9, iok_822_12_10, iok_822_12_11, iok_822_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_822_12_0 : itemOK0F (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 jt_822_12_0.1 jt_822_12_0.2.1 jt_822_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_822_12_1 : itemOK0F (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 jt_822_12_1.1 jt_822_12_1.2.1 jt_822_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_822_12_2 : itemOK0F (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 jt_822_12_2.1 jt_822_12_2.2.1 jt_822_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_822_12_3 : itemOK0F (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 jt_822_12_3.1 jt_822_12_3.2.1 jt_822_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_822_12 : coverOK0F key_822_12 fs_822_12 = true := by decide +kernel
theorem ent0_822_12 : entryOK0F (tailP 822 0) (tailP 822 1) (tailP 822 2) key_822_12 fs_822_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_822_12
    (by simp only [fs_822_12, List.all_cons, List.all_nil, jok_822_12_0, jok_822_12_1, jok_822_12_2, jok_822_12_3, Bool.and_true])
theorem ok_822_12 : ffKeyOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_822_12 ak_ok_822_12 ap_ok_822_12 (key_822_12, es_822_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_822_12
    (Or.inr ⟨(key_822_12, fs_822_12), List.mem_cons_self, rfl, ent0_822_12⟩)
set_option maxRecDepth 100000 in
theorem kn_822 : allNonneg (toM (tailP 822 4)) = true ∧ allNonneg (toM (tailP 822 8)) = true := by
  constructor <;> decide +kernel
theorem ok_822 : ffOK 822 mp_822 ak_822 ap_822 dv_822 dv0_822 = true := ffOK_of _ _ _ _ _ _ kn_822.1 kn_822.2 (fun k hk => by
  interval_cases k
  · exact ok_822_0
  · exact ok_822_1
  · exact ok_822_2
  · exact ok_822_3
  · exact ok_822_4
  · exact ok_822_5
  · exact ok_822_6
  · exact ok_822_7
  · exact ok_822_8
  · exact ok_822_9
  · exact ok_822_10
  · exact ok_822_11
  · exact ok_822_12
  · exact ok_822_13
  · exact ok_822_14
  · exact ok_822_15)

set_option maxRecDepth 100000 in
theorem ok_828_0 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_1 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_2 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_3 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_5 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_6 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_7 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_8 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_9 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_10 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_11 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_13 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_14 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_828_15 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_828_4 : alOK 828 ak_828 3 4 5 key_828_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_828_4 : alOK 828 ap_828 6 8 7 key_828_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_0 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_0.1 it_828_4_0.2.1 it_828_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_1 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_1.1 it_828_4_1.2.1 it_828_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_2 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_2.1 it_828_4_2.2.1 it_828_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_3 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_3.1 it_828_4_3.2.1 it_828_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_4 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_4.1 it_828_4_4.2.1 it_828_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_5 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_5.1 it_828_4_5.2.1 it_828_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_6 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_6.1 it_828_4_6.2.1 it_828_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_7 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_7.1 it_828_4_7.2.1 it_828_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_8 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_8.1 it_828_4_8.2.1 it_828_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_4_9 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 it_828_4_9.1 it_828_4_9.2.1 it_828_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_828_4 : coverOKF key_828_4 es_828_4 = true := by decide +kernel
theorem ent_828_4 : entryOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_4 es_828_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_828_4
    (by simp only [es_828_4, List.all_cons, List.all_nil, iok_828_4_0, iok_828_4_1, iok_828_4_2, iok_828_4_3, iok_828_4_4, iok_828_4_5, iok_828_4_6, iok_828_4_7, iok_828_4_8, iok_828_4_9, Bool.and_true])
theorem ok_828_4 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_828_4 ak_ok_828_4 ap_ok_828_4 (key_828_4, es_828_4) List.mem_cons_self rfl ent_828_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_828_12 : alOK 828 ak_828 3 4 5 key_828_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_828_12 : alOK 828 ap_828 6 8 7 key_828_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_0 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_0.1 it_828_12_0.2.1 it_828_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_1 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_1.1 it_828_12_1.2.1 it_828_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_2 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_2.1 it_828_12_2.2.1 it_828_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_3 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_3.1 it_828_12_3.2.1 it_828_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_4 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_4.1 it_828_12_4.2.1 it_828_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_5 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_5.1 it_828_12_5.2.1 it_828_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_6 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_6.1 it_828_12_6.2.1 it_828_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_7 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_7.1 it_828_12_7.2.1 it_828_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_8 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_8.1 it_828_12_8.2.1 it_828_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_9 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_9.1 it_828_12_9.2.1 it_828_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_10 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_10.1 it_828_12_10.2.1 it_828_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_11 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_11.1 it_828_12_11.2.1 it_828_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_828_12_12 : itemOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 it_828_12_12.1 it_828_12_12.2.1 it_828_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_828_12 : coverOKF key_828_12 es_828_12 = true := by decide +kernel
theorem ent_828_12 : entryOKF (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 es_828_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_828_12
    (by simp only [es_828_12, List.all_cons, List.all_nil, iok_828_12_0, iok_828_12_1, iok_828_12_2, iok_828_12_3, iok_828_12_4, iok_828_12_5, iok_828_12_6, iok_828_12_7, iok_828_12_8, iok_828_12_9, iok_828_12_10, iok_828_12_11, iok_828_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_828_12_0 : itemOK0F (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 jt_828_12_0.1 jt_828_12_0.2.1 jt_828_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_828_12_1 : itemOK0F (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 jt_828_12_1.1 jt_828_12_1.2.1 jt_828_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_828_12_2 : itemOK0F (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 jt_828_12_2.1 jt_828_12_2.2.1 jt_828_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_828_12_3 : itemOK0F (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 jt_828_12_3.1 jt_828_12_3.2.1 jt_828_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_828_12 : coverOK0F key_828_12 fs_828_12 = true := by decide +kernel
theorem ent0_828_12 : entryOK0F (tailP 828 0) (tailP 828 1) (tailP 828 2) key_828_12 fs_828_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_828_12
    (by simp only [fs_828_12, List.all_cons, List.all_nil, jok_828_12_0, jok_828_12_1, jok_828_12_2, jok_828_12_3, Bool.and_true])
theorem ok_828_12 : ffKeyOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_828_12 ak_ok_828_12 ap_ok_828_12 (key_828_12, es_828_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_828_12
    (Or.inr ⟨(key_828_12, fs_828_12), List.mem_cons_self, rfl, ent0_828_12⟩)
set_option maxRecDepth 100000 in
theorem kn_828 : allNonneg (toM (tailP 828 4)) = true ∧ allNonneg (toM (tailP 828 8)) = true := by
  constructor <;> decide +kernel
theorem ok_828 : ffOK 828 mp_828 ak_828 ap_828 dv_828 dv0_828 = true := ffOK_of _ _ _ _ _ _ kn_828.1 kn_828.2 (fun k hk => by
  interval_cases k
  · exact ok_828_0
  · exact ok_828_1
  · exact ok_828_2
  · exact ok_828_3
  · exact ok_828_4
  · exact ok_828_5
  · exact ok_828_6
  · exact ok_828_7
  · exact ok_828_8
  · exact ok_828_9
  · exact ok_828_10
  · exact ok_828_11
  · exact ok_828_12
  · exact ok_828_13
  · exact ok_828_14
  · exact ok_828_15)

set_option maxRecDepth 100000 in
theorem ok_850_0 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_1 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_2 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_3 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_5 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_6 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_7 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_8 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_9 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_10 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_11 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_13 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_14 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_850_15 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_850_4 : alOK 850 ak_850 3 4 5 key_850_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_850_4 : alOK 850 ap_850 6 8 7 key_850_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_0 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_0.1 it_850_4_0.2.1 it_850_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_1 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_1.1 it_850_4_1.2.1 it_850_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_2 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_2.1 it_850_4_2.2.1 it_850_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_3 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_3.1 it_850_4_3.2.1 it_850_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_4 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_4.1 it_850_4_4.2.1 it_850_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_5 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_5.1 it_850_4_5.2.1 it_850_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_6 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_6.1 it_850_4_6.2.1 it_850_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_7 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_7.1 it_850_4_7.2.1 it_850_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_8 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_8.1 it_850_4_8.2.1 it_850_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_4_9 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 it_850_4_9.1 it_850_4_9.2.1 it_850_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_850_4 : coverOKF key_850_4 es_850_4 = true := by decide +kernel
theorem ent_850_4 : entryOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_4 es_850_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_850_4
    (by simp only [es_850_4, List.all_cons, List.all_nil, iok_850_4_0, iok_850_4_1, iok_850_4_2, iok_850_4_3, iok_850_4_4, iok_850_4_5, iok_850_4_6, iok_850_4_7, iok_850_4_8, iok_850_4_9, Bool.and_true])
theorem ok_850_4 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_850_4 ak_ok_850_4 ap_ok_850_4 (key_850_4, es_850_4) List.mem_cons_self rfl ent_850_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_850_12 : alOK 850 ak_850 3 4 5 key_850_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_850_12 : alOK 850 ap_850 6 8 7 key_850_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_0 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_0.1 it_850_12_0.2.1 it_850_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_1 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_1.1 it_850_12_1.2.1 it_850_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_2 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_2.1 it_850_12_2.2.1 it_850_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_3 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_3.1 it_850_12_3.2.1 it_850_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_4 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_4.1 it_850_12_4.2.1 it_850_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_5 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_5.1 it_850_12_5.2.1 it_850_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_6 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_6.1 it_850_12_6.2.1 it_850_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_7 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_7.1 it_850_12_7.2.1 it_850_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_8 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_8.1 it_850_12_8.2.1 it_850_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_9 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_9.1 it_850_12_9.2.1 it_850_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_10 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_10.1 it_850_12_10.2.1 it_850_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_11 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_11.1 it_850_12_11.2.1 it_850_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_850_12_12 : itemOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 it_850_12_12.1 it_850_12_12.2.1 it_850_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_850_12 : coverOKF key_850_12 es_850_12 = true := by decide +kernel
theorem ent_850_12 : entryOKF (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 es_850_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_850_12
    (by simp only [es_850_12, List.all_cons, List.all_nil, iok_850_12_0, iok_850_12_1, iok_850_12_2, iok_850_12_3, iok_850_12_4, iok_850_12_5, iok_850_12_6, iok_850_12_7, iok_850_12_8, iok_850_12_9, iok_850_12_10, iok_850_12_11, iok_850_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_850_12_0 : itemOK0F (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 jt_850_12_0.1 jt_850_12_0.2.1 jt_850_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_850_12_1 : itemOK0F (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 jt_850_12_1.1 jt_850_12_1.2.1 jt_850_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_850_12_2 : itemOK0F (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 jt_850_12_2.1 jt_850_12_2.2.1 jt_850_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_850_12_3 : itemOK0F (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 jt_850_12_3.1 jt_850_12_3.2.1 jt_850_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_850_12 : coverOK0F key_850_12 fs_850_12 = true := by decide +kernel
theorem ent0_850_12 : entryOK0F (tailP 850 0) (tailP 850 1) (tailP 850 2) key_850_12 fs_850_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_850_12
    (by simp only [fs_850_12, List.all_cons, List.all_nil, jok_850_12_0, jok_850_12_1, jok_850_12_2, jok_850_12_3, Bool.and_true])
theorem ok_850_12 : ffKeyOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_850_12 ak_ok_850_12 ap_ok_850_12 (key_850_12, es_850_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_850_12
    (Or.inr ⟨(key_850_12, fs_850_12), List.mem_cons_self, rfl, ent0_850_12⟩)
set_option maxRecDepth 100000 in
theorem kn_850 : allNonneg (toM (tailP 850 4)) = true ∧ allNonneg (toM (tailP 850 8)) = true := by
  constructor <;> decide +kernel
theorem ok_850 : ffOK 850 mp_850 ak_850 ap_850 dv_850 dv0_850 = true := ffOK_of _ _ _ _ _ _ kn_850.1 kn_850.2 (fun k hk => by
  interval_cases k
  · exact ok_850_0
  · exact ok_850_1
  · exact ok_850_2
  · exact ok_850_3
  · exact ok_850_4
  · exact ok_850_5
  · exact ok_850_6
  · exact ok_850_7
  · exact ok_850_8
  · exact ok_850_9
  · exact ok_850_10
  · exact ok_850_11
  · exact ok_850_12
  · exact ok_850_13
  · exact ok_850_14
  · exact ok_850_15)

set_option maxRecDepth 100000 in
theorem ok_856_0 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 0 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_1 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 1 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_2 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 2 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_3 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 3 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_5 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 5 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_6 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 6 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_7 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 7 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_8 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 8 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_9 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 9 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_10 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 10 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_11 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 11 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_13 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 13 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_14 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 14 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ok_856_15 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 15 (false, false, false, false)) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem ak_ok_856_4 : alOK 856 ak_856 3 4 5 key_856_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_856_4 : alOK 856 ap_856 6 8 7 key_856_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_0 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_0.1 it_856_4_0.2.1 it_856_4_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_1 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_1.1 it_856_4_1.2.1 it_856_4_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_2 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_2.1 it_856_4_2.2.1 it_856_4_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_3 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_3.1 it_856_4_3.2.1 it_856_4_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_4 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_4.1 it_856_4_4.2.1 it_856_4_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_5 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_5.1 it_856_4_5.2.1 it_856_4_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_6 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_6.1 it_856_4_6.2.1 it_856_4_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_7 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_7.1 it_856_4_7.2.1 it_856_4_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_8 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_8.1 it_856_4_8.2.1 it_856_4_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_4_9 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 it_856_4_9.1 it_856_4_9.2.1 it_856_4_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_856_4 : coverOKF key_856_4 es_856_4 = true := by decide +kernel
theorem ent_856_4 : entryOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_4 es_856_4 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_856_4
    (by simp only [es_856_4, List.all_cons, List.all_nil, iok_856_4_0, iok_856_4_1, iok_856_4_2, iok_856_4_3, iok_856_4_4, iok_856_4_5, iok_856_4_6, iok_856_4_7, iok_856_4_8, iok_856_4_9, Bool.and_true])
theorem ok_856_4 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 4 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_856_4 ak_ok_856_4 ap_ok_856_4 (key_856_4, es_856_4) List.mem_cons_self rfl ent_856_4
    (Or.inl rfl)
set_option maxRecDepth 100000 in
theorem ak_ok_856_12 : alOK 856 ak_856 3 4 5 key_856_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ap_ok_856_12 : alOK 856 ap_856 6 8 7 key_856_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_0 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_0.1 it_856_12_0.2.1 it_856_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_1 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_1.1 it_856_12_1.2.1 it_856_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_2 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_2.1 it_856_12_2.2.1 it_856_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_3 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_3.1 it_856_12_3.2.1 it_856_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_4 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_4.1 it_856_12_4.2.1 it_856_12_4.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_5 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_5.1 it_856_12_5.2.1 it_856_12_5.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_6 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_6.1 it_856_12_6.2.1 it_856_12_6.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_7 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_7.1 it_856_12_7.2.1 it_856_12_7.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_8 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_8.1 it_856_12_8.2.1 it_856_12_8.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_9 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_9.1 it_856_12_9.2.1 it_856_12_9.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_10 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_10.1 it_856_12_10.2.1 it_856_12_10.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_11 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_11.1 it_856_12_11.2.1 it_856_12_11.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem iok_856_12_12 : itemOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 it_856_12_12.1 it_856_12_12.2.1 it_856_12_12.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov_856_12 : coverOKF key_856_12 es_856_12 = true := by decide +kernel
theorem ent_856_12 : entryOKF (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 es_856_12 = true :=
  entryOKF_of _ _ _ _ _ (by decide) cov_856_12
    (by simp only [es_856_12, List.all_cons, List.all_nil, iok_856_12_0, iok_856_12_1, iok_856_12_2, iok_856_12_3, iok_856_12_4, iok_856_12_5, iok_856_12_6, iok_856_12_7, iok_856_12_8, iok_856_12_9, iok_856_12_10, iok_856_12_11, iok_856_12_12, Bool.and_true])
set_option maxRecDepth 100000 in
theorem jok_856_12_0 : itemOK0F (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 jt_856_12_0.1 jt_856_12_0.2.1 jt_856_12_0.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_856_12_1 : itemOK0F (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 jt_856_12_1.1 jt_856_12_1.2.1 jt_856_12_1.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_856_12_2 : itemOK0F (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 jt_856_12_2.1 jt_856_12_2.2.1 jt_856_12_2.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem jok_856_12_3 : itemOK0F (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 jt_856_12_3.1 jt_856_12_3.2.1 jt_856_12_3.2.2 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem cov0_856_12 : coverOK0F key_856_12 fs_856_12 = true := by decide +kernel
theorem ent0_856_12 : entryOK0F (tailP 856 0) (tailP 856 1) (tailP 856 2) key_856_12 fs_856_12 = true :=
  entryOK0F_of _ _ _ _ _ (by decide) cov0_856_12
    (by simp only [fs_856_12, List.all_cons, List.all_nil, jok_856_12_0, jok_856_12_1, jok_856_12_2, jok_856_12_3, Bool.and_true])
theorem ok_856_12 : ffKeyOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 (caseList.getD 12 (false, false, false, false)) = true :=
  ffKeyOK_of _ _ _ _ _ _ key_856_12 ak_ok_856_12 ap_ok_856_12 (key_856_12, es_856_12) (List.mem_cons_of_mem _ List.mem_cons_self) rfl ent_856_12
    (Or.inr ⟨(key_856_12, fs_856_12), List.mem_cons_self, rfl, ent0_856_12⟩)
set_option maxRecDepth 100000 in
theorem kn_856 : allNonneg (toM (tailP 856 4)) = true ∧ allNonneg (toM (tailP 856 8)) = true := by
  constructor <;> decide +kernel
theorem ok_856 : ffOK 856 mp_856 ak_856 ap_856 dv_856 dv0_856 = true := ffOK_of _ _ _ _ _ _ kn_856.1 kn_856.2 (fun k hk => by
  interval_cases k
  · exact ok_856_0
  · exact ok_856_1
  · exact ok_856_2
  · exact ok_856_3
  · exact ok_856_4
  · exact ok_856_5
  · exact ok_856_6
  · exact ok_856_7
  · exact ok_856_8
  · exact ok_856_9
  · exact ok_856_10
  · exact ok_856_11
  · exact ok_856_12
  · exact ok_856_13
  · exact ok_856_14
  · exact ok_856_15)

end EL.FF.Data3
