/-
  Phase 18: the cone certificates checked in the kernel, and (C1) for every U class outside the first family from (C1)
  for the 18 base classes.
-/
import EnzymeLoadingLean.UCone

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow EL.ULowDom EL.ULowM
  EL.KPCov

theorem ok0 : UConeData.cone0.all coneOK = true := by decide +kernel
theorem ok1 : UConeData.cone1.all coneOK = true := by decide +kernel
theorem ok2 : UConeData.cone2.all coneOK = true := by decide +kernel
theorem ok3 : UConeData.cone3.all coneOK = true := by decide +kernel
theorem ok4 : UConeData.cone4.all coneOK = true := by decide +kernel
theorem ok5 : UConeData.cone5.all coneOK = true := by decide +kernel
theorem ok6 : UConeData.cone6.all coneOK = true := by decide +kernel
theorem ok7 : UConeData.cone7.all coneOK = true := by decide +kernel
theorem ok8 : UConeData.cone8.all coneOK = true := by decide +kernel
theorem ok9 : UConeData.cone9.all coneOK = true := by decide +kernel
theorem ok10 : UConeData.cone10.all coneOK = true := by decide +kernel
theorem ok11 : UConeData.cone11.all coneOK = true := by decide +kernel
theorem ok12 : UConeData.cone12.all coneOK = true := by decide +kernel
theorem ok13 : UConeData.cone13.all coneOK = true := by decide +kernel
theorem ok14 : UConeData.cone14.all coneOK = true := by decide +kernel
theorem ok15 : UConeData.cone15.all coneOK = true := by decide +kernel
theorem ok16 : UConeData.cone16.all coneOK = true := by decide +kernel

def allCone : List (Nat × Nat × Nat × Nat) :=
  UConeData.cone0 ++ UConeData.cone1 ++ UConeData.cone2 ++ UConeData.cone3 ++ UConeData.cone4 ++ UConeData.cone5 ++ UConeData.cone6 ++ UConeData.cone7 ++ UConeData.cone8 ++ UConeData.cone9 ++ UConeData.cone10 ++ UConeData.cone11 ++ UConeData.cone12 ++ UConeData.cone13 ++ UConeData.cone14 ++ UConeData.cone15 ++ UConeData.cone16

theorem all_ok : allCone.all coneOK = true := by
  simp only [allCone, List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, Bool.and_self]

/-- every U class outside the first family (mode 4) is a base class or has a cone certificate -/
def coverOK : Bool :=
  (List.range 1716).all (fun u => gd EL.TailPart.uModeC u 9 == 4 || UConeData.baseIds.contains u ||
    allCone.any (fun e => e.1 == u))

theorem cover_ok : coverOK = true := by decide +kernel

/-- the arithmetic of one certificate -/
theorem finish (D N1 N2 N3 Xu X1 X2 X3 : ℝ) (key : D * Xu = N1 * X1 + N2 * X2 + N3 * X3)
    (H1 : 0 ≤ X1) (H2 : 0 ≤ X2) (H3 : 0 ≤ X3)
    (hs : (0 < D ∧ 0 ≤ N1 ∧ 0 ≤ N2 ∧ 0 ≤ N3) ∨ (D < 0 ∧ N1 ≤ 0 ∧ N2 ≤ 0 ∧ N3 ≤ 0)) : 0 ≤ Xu := by
  rcases le_or_lt 0 Xu with h | hneg
  · exact h
  exfalso
  rcases hs with ⟨hD, h1, h2, h3⟩ | ⟨hD, h1, h2, h3⟩
  · have := mul_neg_of_pos_of_neg hD hneg
    nlinarith [mul_nonneg h1 H1, mul_nonneg h2 H2, mul_nonneg h3 H3]
  · have := mul_pos_of_neg_of_neg hD hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 H1, mul_nonpos_of_nonpos_of_nonneg h2 H2,
      mul_nonpos_of_nonpos_of_nonneg h3 H3]

theorem base_lt : ∀ v ∈ UConeData.baseIds, v < 1716 := by decide

/-- **one cone certificate**: (C1) for v₁, v₂, v₃ gives (C1) for u -/
theorem C1U_of_cone (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (e : Nat × Nat × Nat × Nat) (hok : coneOK e = true)
    (h1 : C1U n W m e.2.1) (h2 : C1U n W m e.2.2.1) (h3 : C1U n W m e.2.2.2) : C1U n W m e.1 := by
  obtain ⟨u, v1, v2, v3⟩ := e
  simp only [coneOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hu, hb1⟩, hb2⟩, hb3⟩, hdeg⟩, hs⟩ := hok
  have hv1 := base_lt v1 (by simpa using hb1)
  have hv2 := base_lt v2 (by simpa using hb2)
  have hv3 := base_lt v3 (by simpa using hb3)
  set b := n (m + 2); set c := n (m + 3)
  have hdA := dom_A n hn m W hW
  have hz : ∀ v, 0 ≤ zA b c W v := by
    intro v; unfold zA tv; have := hn (m + 2); have := hn (m + 3); split_ifs <;> linarith
  -- each U part in the domain variables: degree bound and value
  have hval : ∀ j < 1716, ∀ k < 3, tOK (uK j k) = true →
      PV 3 3 3 (uB j k) ∧ kEval (zA b c W) (uB j k) = kEval (tv b c W) (uK j k) := by
    intro j hj k hk ht
    have hq : gd TailData.uRepC j 0 < 2907 := by
      have := List.all_eq_true.1 urep_lt j (List.mem_range.2 hj); simpa using this
    exact toAK_sound b c W _ ((ct_rep _ hq).2 k (by omega)) ht
  simp only [degOK, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hdeg
  have g : ∀ j ∈ [u, v1, v2, v3], j < 1716 := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨pu0, eu0⟩ := hval u hu 0 (by norm_num) (hdeg 0 (by norm_num)).1.1.1
  obtain ⟨pu1, eu1⟩ := hval u hu 1 (by norm_num) (hdeg 1 (by norm_num)).1.1.1
  obtain ⟨pu2, eu2⟩ := hval u hu 2 (by norm_num) (hdeg 2 (by norm_num)).1.1.1
  obtain ⟨pa0, ea0⟩ := hval v1 hv1 0 (by norm_num) (hdeg 0 (by norm_num)).1.1.2
  obtain ⟨pa1, ea1⟩ := hval v1 hv1 1 (by norm_num) (hdeg 1 (by norm_num)).1.1.2
  obtain ⟨pa2, ea2⟩ := hval v1 hv1 2 (by norm_num) (hdeg 2 (by norm_num)).1.1.2
  obtain ⟨pb0, eb0⟩ := hval v2 hv2 0 (by norm_num) (hdeg 0 (by norm_num)).1.2
  obtain ⟨pb1, eb1⟩ := hval v2 hv2 1 (by norm_num) (hdeg 1 (by norm_num)).1.2
  obtain ⟨pb2, eb2⟩ := hval v2 hv2 2 (by norm_num) (hdeg 2 (by norm_num)).1.2
  obtain ⟨pc0, ec0⟩ := hval v3 hv3 0 (by norm_num) (hdeg 0 (by norm_num)).2
  obtain ⟨pc1, ec1⟩ := hval v3 hv3 1 (by norm_num) (hdeg 1 (by norm_num)).2
  obtain ⟨pc2, ec2⟩ := hval v3 hv3 2 (by norm_num) (hdeg 2 (by norm_num)).2
  have hsg := ksign_sound _ hz _ _ _ _ hs
  rw [kdet3_sound _ pa0 pa1 pa2 pb0 pb1 pb2 pc0 pc1 pc2, kdet3_sound _ pu0 pu1 pu2 pb0 pb1 pb2 pc0 pc1 pc2,
    kdet3_sound _ pa0 pa1 pa2 pu0 pu1 pu2 pc0 pc1 pc2, kdet3_sound _ pa0 pa1 pa2 pb0 pb1 pb2 pu0 pu1 pu2] at hsg
  rw [eu0, eu1, eu2, ea0, ea1, ea2, eb0, eb1, eb2, ec0, ec1, ec2] at hsg
  intro y hy'
  have H1 := h1 y hy'
  have H2 := h2 y hy'
  have H3 := h3 y hy'
  have key := cramer (kEval (tv b c W) (uK u 0)) (kEval (tv b c W) (uK u 1)) (kEval (tv b c W) (uK u 2))
    (kEval (tv b c W) (uK v1 0)) (kEval (tv b c W) (uK v1 1)) (kEval (tv b c W) (uK v1 2))
    (kEval (tv b c W) (uK v2 0)) (kEval (tv b c W) (uK v2 1)) (kEval (tv b c W) (uK v2 2))
    (kEval (tv b c W) (uK v3 0)) (kEval (tv b c W) (uK v3 1)) (kEval (tv b c W) (uK v3 2)) y.1 y.2
  simp only [uK] at key hsg
  exact finish _ _ _ _ _ _ _ _ key H1 H2 H3 hsg

/-- **(C1) from the 18 base classes**: (C1) for the base classes gives (C1) for every U class outside the first
family, on every actual path with W ≥ W* -/
theorem hU_of_base (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u := by
  intro u hu hm
  have hc := List.all_eq_true.1 cover_ok u (List.mem_range.2 hu)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at hc
  rcases hc with (h4 | hb) | ⟨e, he, heu⟩
  · exact absurd h4 hm
  · exact hB u hb
  · have hok := List.all_eq_true.1 all_ok e he
    have hb' : e.2.1 ∈ UConeData.baseIds ∧ e.2.2.1 ∈ UConeData.baseIds ∧ e.2.2.2 ∈ UConeData.baseIds := by
      have h' := hok
      simp only [coneOK, Bool.and_eq_true, List.contains_iff_mem] at h'
      obtain ⟨⟨⟨⟨⟨-, hb1⟩, hb2⟩, hb3⟩, -⟩, -⟩ := h'
      exact ⟨hb1, hb2, hb3⟩
    have := C1U_of_cone n hn m W hW e hok (hB _ hb'.1) (hB _ hb'.2.1) (hB _ hb'.2.2)
    rw [show u = e.1 by simpa using heu.symm]; exact this

end EL.UCone