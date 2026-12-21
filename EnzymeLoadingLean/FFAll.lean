/-
  Phase 13 (first family, step 4): the obligation (hFF) of the S88 assembly, and S88 on integer paths.

  * `ff_cover` (kernel): every distinct tail whose U class carries the first-family label is one of 24 tails `ffQ`;
    Phase 21: 12 of them are in `ffData` and pass `ffOK` (FFCheck0, 1, 4), the other 12 are their mirrors (`ffMir`,
    `EL.FF.tailMir`) and follow by `EL.FF.ff_value_mirror`.
  * `hFF_proved`: the hypothesis (hFF) of `EL.S88Asm.S88_assembly`, for every actual path (sizes ≥ 1, W ≥ W*, m ≥ 0).
  * `S88_full`: on integer paths (sizes N_t ≥ 1) with W ≥ W*, every class rising at L − 1 has a nonnegative value against
    every single-variable prefix: `S88_assembly` with (hU) from `EL.UConeBase.hU_cone_nat` (cone reduction, Phase 18) and (hFF) from `hFF_proved`.
-/
import EnzymeLoadingLean.FFCheck0
import EnzymeLoadingLean.FFCheck1
import EnzymeLoadingLean.FFCheck4
import EnzymeLoadingLean.FFMirror
import EnzymeLoadingLean.UConeBase

namespace EL.FF
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S82 EL.S88Asm EL.PrefixKP
  EL.ULowM EL.Vx

abbrev FFD := Nat × List MCert × List MCert × List MCert × List VEntry × List VEntry

def ffData : List FFD := [(474, Data0.mp_474, Data0.ak_474, Data0.ap_474, Data0.dv_474, Data0.dv0_474),
  (478, Data0.mp_478, Data0.ak_478, Data0.ap_478, Data0.dv_478, Data0.dv0_478),
  (507, Data0.mp_507, Data0.ak_507, Data0.ap_507, Data0.dv_507, Data0.dv0_507),
  (511, Data0.mp_511, Data0.ak_511, Data0.ap_511, Data0.dv_511, Data0.dv0_511),
  (559, Data1.mp_559, Data1.ak_559, Data1.ap_559, Data1.dv_559, Data1.dv0_559),
  (563, Data1.mp_563, Data1.ak_563, Data1.ap_563, Data1.dv_563, Data1.dv0_563),
  (587, Data1.mp_587, Data1.ak_587, Data1.ap_587, Data1.dv_587, Data1.dv0_587),
  (591, Data1.mp_591, Data1.ak_591, Data1.ap_591, Data1.dv_591, Data1.dv0_591),
  (1053, Data4.mp_1053, Data4.ak_1053, Data4.ap_1053, Data4.dv_1053, Data4.dv0_1053),
  (1057, Data4.mp_1057, Data4.ak_1057, Data4.ap_1057, Data4.dv_1057, Data4.dv0_1057),
  (1220, Data4.mp_1220, Data4.ak_1220, Data4.ap_1220, Data4.dv_1220, Data4.dv0_1220),
  (1224, Data4.mp_1224, Data4.ak_1224, Data4.ap_1224, Data4.dv_1224, Data4.dv0_1224)]

def ffQ : List Nat := [474,478,507,511,559,563,587,591,656,663,716,723,822,828,850,856,1053,1057,1220,1224,1283,1290,1753,1759]

/-- the 12 first-family tails of `ffData` (one of each mirror pair) -/
def ffR : List Nat := [474,478,507,511,559,563,587,591,1053,1057,1220,1224]

theorem ffR_eq : ffData.map (·.1) = ffR := rfl

/-- the mirror pairs (q', q): the tail of q' is the tail of q permuted by the mirror σ (Phase 21) -/
def ffMir : List (Nat × Nat) := [(856, 474), (850, 478), (828, 507), (822, 511), (663, 559), (656, 563), (723, 587),
  (716, 591), (1290, 1053), (1283, 1057), (1759, 1220), (1753, 1224)]

theorem ffMir_ok : ffMir.all (fun p => tailMir p.2 p.1) = true := by decide +kernel

theorem ffQ_split : ∀ q ∈ ffQ, q ∈ ffR ∨ ∃ p ∈ ffMir, p.1 = q ∧ p.2 ∈ ffR := by decide

set_option maxRecDepth 100000 in
theorem ff_cover : (List.range 2907).all (fun q => !(gd TailData.uOfC q 0 != 0 &&
    gd EL.TailPart.uModeC (gd TailData.uOfC q 0 - 1) 9 == 4) || ffQ.contains q) = true := by decide +kernel

theorem ffData_ok : ∀ d ∈ ffData, ffOK d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 = true := by
  intro d hd
  simp only [ffData, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Data0.ok_474, Data0.ok_478, Data0.ok_507, Data0.ok_511, Data1.ok_559, Data1.ok_563, Data1.ok_587, Data1.ok_591, Data4.ok_1053, Data4.ok_1057, Data4.ok_1220, Data4.ok_1224]

/-- **(hFF)**: the 24 compensated first-family tails are nonnegative against every single-variable prefix -/
theorem hFF_proved (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1) :
    ∀ r < 144, ∀ e < 33, pc r e ≠ 0 → gd TailData.uOfC (pc r e - 1) 0 ≠ 0 →
      gd EL.TailPart.uModeC (gd TailData.uOfC (pc r e - 1) 0 - 1) 9 = 4 →
      0 ≤ classVal n W F ws (riseL.getD r 0) (lastL.getD e 0) := by
  intro r hr e he hc0 hu0 hm4
  have hk : pc r e - 1 < 2907 := by have := (tail_of_class r e hr he hc0).1; omega
  have hcov := List.all_eq_true.1 ff_cover (pc r e - 1) (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
    ne_eq, hu0, hm4, not_true_eq_false, or_self, false_or] at hcov
  obtain ⟨hK, hP⟩ := KP_nonneg_wstar n hn m W hW F hF ws hws hlen r e hr he
  rw [S82_split]
  have e1 : n (ws.length + 1) = n (m + 2) := by rw [hlen]
  have e2 : n (ws.length + 2) = n (m + 3) := by rw [hlen]
  have ht : ∀ x < 9, (fun x => realTail (riseL.getD r 0) (lastL.getD e 0) x (n (ws.length + 1)) (n (ws.length + 2)) W)
      (x + 1) = kEval (tv (n (m + 2)) (n (m + 3)) W) (tailP (pc r e - 1) x) := by
    intro x hx
    have := tail_vals r e hr he hc0 (n (ws.length + 1)) (n (ws.length + 2)) W x hx
    rw [e1, e2] at this; simp only; rw [e1, e2]; exact this
  have hq : pc r e - 1 ∈ ffQ := List.contains_iff_mem.1 hcov
  rcases ffQ_split _ hq with hR | ⟨p, hp, hp1, hp2⟩
  · rw [← ffR_eq] at hR
    obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hR
    have ht' : ∀ x < 9, (fun x => realTail (riseL.getD r 0) (lastL.getD e 0) x (n (ws.length + 1))
        (n (ws.length + 2)) W) (x + 1) = kEval (tv (n (m + 2)) (n (m + 3)) W) (tailP d.1 x) := by
      rw [hdq]; exact ht
    exact ff_value n hn m W hW F hF ws hws hlen d.1 (by rw [hdq]; exact hk) _ _ _ _ _ (ffData_ok d hd) _ ht' hK hP
  · rw [← ffR_eq] at hp2
    obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hp2
    have hm : tailMir d.1 (pc r e - 1) = true := by
      have := List.all_eq_true.1 ffMir_ok p hp; rw [hdq, ← hp1]; exact this
    have hdk : d.1 < 2907 := by
      have hall : ∀ z ∈ ffR, z < 2907 := by decide
      exact hall _ (by rw [← ffR_eq]; exact List.mem_map.2 ⟨d, hd, rfl⟩)
    exact ff_value_mirror n hn m W hW F hF ws hws hlen d.1 hdk _ _ _ _ _ (ffData_ok d hd) _ hm _ ht hK hP

/-- **S88 on integer paths** (no remaining hypothesis): W ≥ W*, every class rising at L − 1 against every
single-variable prefix -/
theorem S88_full (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W)
    (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1) :
    ∀ r < 144, ∀ e < 33, 0 ≤ classVal (fun t => (N t : ℝ)) W F ws (riseL.getD r 0) (lastL.getD e 0) := by
  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t
  exact S88_assembly _ hn m W hW F hF ws hws hlen (EL.UConeBase.hU_cone_nat N hN m W hW)
    (hFF_proved _ hn m W hW F hF ws hws hlen)

end EL.FF
