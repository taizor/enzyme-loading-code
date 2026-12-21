/-
  Phase 18: soundness of the cone reduction.  (C1) for the base classes of a triangle gives (C1) for every class of an
  entry of that triangle; with the checks of UConeChecks and the cover, (C1) for the 28 base classes gives (C1) for all
  1,692 U classes outside the first family (`hU_of_base`).  Phase 20: the entries cover one class of each mirror pair;
  the other class follows by the mirror symmetry (`EL.UMirror.C1U_mirror`).
-/
import EnzymeLoadingLean.UConeAll

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow EL.ULowDom EL.ULowM
  EL.KPCov

theorem base_lt : ∀ v ∈ UConeData.baseIds, v < 1716 := by decide

section
variable (z : Nat → ℝ)

/-- values of the components of the U parts at the domain point -/
noncomputable def vl (j i : Nat) : ℝ := kEval z (uB j i)

/-- the real cross product of the U parts of p and q, component i -/
noncomputable def rc (p q i : Nat) : ℝ :=
  if i = 0 then vl z p 1 * vl z q 2 - vl z p 2 * vl z q 1
  else if i = 1 then vl z p 2 * vl z q 0 - vl z p 0 * vl z q 2
  else vl z p 0 * vl z q 1 - vl z p 1 * vl z q 0

theorem crossC_val (p q i : Nat) (hp : ∀ i < 3, PV 3 3 3 (uB p i)) (hq : ∀ i < 3, PV 3 3 3 (uB q i)) :
    PV 6 6 6 (crossC p q i) ∧ kEval z (crossC p q i) = rc z p q i := by
  have m : ∀ a b, a < 3 → b < 3 → PV 6 6 6 (kmul (uB p a) (uB q b)) ∧
      kEval z (kmul (uB p a) (uB q b)) = vl z p a * vl z q b := fun a b ha hb =>
    ⟨(PV_kmul (hp a ha) (hq b hb) (by norm_num) (by norm_num) (by norm_num)).1,
      kEval_kmulV z (hp a ha) (hq b hb) (by norm_num) (by norm_num) (by norm_num)⟩
  unfold crossC rc
  split_ifs
  · exact ⟨PV_ksub (m 1 2 (by norm_num) (by norm_num)).1 (m 2 1 (by norm_num) (by norm_num)).1,
      by rw [kEval_ksub, (m 1 2 (by norm_num) (by norm_num)).2, (m 2 1 (by norm_num) (by norm_num)).2]⟩
  · exact ⟨PV_ksub (m 2 0 (by norm_num) (by norm_num)).1 (m 0 2 (by norm_num) (by norm_num)).1,
      by rw [kEval_ksub, (m 2 0 (by norm_num) (by norm_num)).2, (m 0 2 (by norm_num) (by norm_num)).2]⟩
  · exact ⟨PV_ksub (m 0 1 (by norm_num) (by norm_num)).1 (m 1 0 (by norm_num) (by norm_num)).1,
      by rw [kEval_ksub, (m 0 1 (by norm_num) (by norm_num)).2, (m 1 0 (by norm_num) (by norm_num)).2]⟩

theorem dotK_val {a0 a1 a2 x0 x1 x2 : KPoly} (h0 : PV 3 3 3 a0) (h1 : PV 3 3 3 a1) (h2 : PV 3 3 3 a2)
    (g0 : PV 6 6 6 x0) (g1 : PV 6 6 6 x1) (g2 : PV 6 6 6 x2) :
    kEval z (dotK a0 a1 a2 x0 x1 x2) = kEval z a0 * kEval z x0 + kEval z a1 * kEval z x1 + kEval z a2 * kEval z x2 := by
  simp only [dotK, kEval_padd, kEval_kmulV z h0 g0 (by norm_num) (by norm_num) (by norm_num),
    kEval_kmulV z h1 g1 (by norm_num) (by norm_num) (by norm_num),
    kEval_kmulV z h2 g2 (by norm_num) (by norm_num) (by norm_num)]

end

/-- **one entry**: (C1) for the three base classes of the triangle gives (C1) for the class of the entry -/
theorem C1U_of_entry (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (e : Nat × Nat) (he : entryOK e = true) (ht : tripleOK e.2 = true)
    (h1 : C1U n W m (tri e.2).1) (h2 : C1U n W m (tri e.2).2.1) (h3 : C1U n W m (tri e.2).2.2.1) :
    C1U n W m e.1 := by
  obtain ⟨u, t⟩ := e
  rcases htri : tri t with ⟨v1, v2, v3, fl⟩
  simp only at h1 h2 h3 ht he ⊢
  rw [htri] at h1 h2 h3
  simp only [entryOK, tripleOK, htri, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at he ht
  obtain ⟨⟨⟨hu, -⟩, hu3⟩, hN⟩ := he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hb1⟩, hb2⟩, hb3⟩, ht1⟩, ht2⟩, ht3⟩, hX⟩, hD⟩ := ht
  have hv1 := base_lt v1 hb1
  have hv2 := base_lt v2 hb2
  have hv3 := base_lt v3 hb3
  set b := n (m + 2); set c := n (m + 3)
  set z := zA b c W
  have hz : ∀ v, 0 ≤ z v := by
    intro v; have := dom_A n hn m W hW; simp only [z, zA, tv]
    have := hn (m + 2); have := hn (m + 3); split_ifs <;> nlinarith
  -- the U parts in the domain variables
  have hval : ∀ j < 1716, tOK3 j = true → ∀ i < 3,
      PV 3 3 3 (uB j i) ∧ kEval z (uB j i) = kEval (tv b c W) (uK j i) := by
    intro j hj h3 i hi
    have hq : gd TailData.uRepC j 0 < 2907 := by
      have := List.all_eq_true.1 urep_lt j (List.mem_range.2 hj); simpa using this
    have hti : tOK (uK j i) = true := by
      simp only [tOK3, Bool.and_eq_true] at h3
      interval_cases i
      exacts [h3.1.1, h3.1.2, h3.2]
    exact toAK_sound b c W _ ((ct_rep _ hq).2 i (by omega)) hti
  have pv : ∀ j < 1716, tOK3 j = true → ∀ i < 3, PV 3 3 3 (uB j i) := fun j hj h i hi => (hval j hj h i hi).1
  -- the stored cross products
  have hXv : ∀ k < 3, ∀ i < 3, PV 6 6 6 (cGet t k i) ∧
      kEval z (cGet t k i) = (if k = 0 then rc z v2 v3 i else if k = 1 then rc z v3 v1 i else rc z v1 v2 i) := by
    intro k hk i hi
    obtain ⟨hz0, hgv⟩ := hX k hk i hi
    refine ⟨fun s hs => gvB_sound 6 _ (hgv s hs), ?_⟩
    have e0 := kzero_sound z _ hz0
    rw [kEval_ksub] at e0
    have hxc : kEval z (xc v1 v2 v3 k i) =
        (if k = 0 then rc z v2 v3 i else if k = 1 then rc z v3 v1 i else rc z v1 v2 i) := by
      unfold xc; split_ifs
      · exact (crossC_val z _ _ i (pv v2 hv2 ht2) (pv v3 hv3 ht3)).2
      · exact (crossC_val z _ _ i (pv v3 hv3 ht3) (pv v1 hv1 ht1)).2
      · exact (crossC_val z _ _ i (pv v1 hv1 ht1) (pv v2 hv2 ht2)).2
    linarith
  -- values of the numerators and of the determinant
  have dval : ∀ j < 1716, tOK3 j = true → ∀ k < 3,
      kEval z (dotK (uB j 0) (uB j 1) (uB j 2) (cGet t k 0) (cGet t k 1) (cGet t k 2)) =
        vl z j 0 * kEval z (cGet t k 0) + vl z j 1 * kEval z (cGet t k 1) + vl z j 2 * kEval z (cGet t k 2) := by
    intro j hj h k hk
    exact dotK_val z (pv j hj h 0 (by norm_num)) (pv j hj h 1 (by norm_num)) (pv j hj h 2 (by norm_num))
      (hXv k hk 0 (by norm_num)).1 (hXv k hk 1 (by norm_num)).1 (hXv k hk 2 (by norm_num)).1
  have sgn : ∀ p : KPoly, (if fl then knn else fun p => knn (kneg p)) p = true →
      (if fl then 0 ≤ kEval z p else kEval z p ≤ 0) := by
    intro p hp; cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      have := knn_sound z hz _ hp; rw [kEval_kneg] at this; linarith
    · simp only [↓reduceIte] at hp ⊢; exact knn_sound z hz _ hp
  have sgnD : (if fl then kpos else fun p => kpos (kneg p))
      (dotK (uB v1 0) (uB v1 1) (uB v1 2) (cGet t 0 0) (cGet t 0 1) (cGet t 0 2)) = true →
      (if fl then 0 < kEval z (dotK (uB v1 0) (uB v1 1) (uB v1 2) (cGet t 0 0) (cGet t 0 1) (cGet t 0 2))
        else kEval z (dotK (uB v1 0) (uB v1 1) (uB v1 2) (cGet t 0 0) (cGet t 0 1) (cGet t 0 2)) < 0) := by
    intro hp; cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      have := kpos_sound z hz _ hp; rw [kEval_kneg] at this; linarith
    · simp only [↓reduceIte] at hp ⊢; exact kpos_sound z hz _ hp
  have eD := sgnD hD
  have eN0 := sgn _ (hN 0 (by norm_num))
  have eN1 := sgn _ (hN 1 (by norm_num))
  have eN2 := sgn _ (hN 2 (by norm_num))
  rw [dval v1 hv1 ht1 0 (by norm_num)] at eD
  rw [dval u hu hu3 0 (by norm_num)] at eN0
  rw [dval u hu hu3 1 (by norm_num)] at eN1
  rw [dval u hu hu3 2 (by norm_num)] at eN2
  simp only [(hXv 0 (by norm_num) 0 (by norm_num)).2, (hXv 0 (by norm_num) 1 (by norm_num)).2,
    (hXv 0 (by norm_num) 2 (by norm_num)).2, (hXv 1 (by norm_num) 0 (by norm_num)).2,
    (hXv 1 (by norm_num) 1 (by norm_num)).2, (hXv 1 (by norm_num) 2 (by norm_num)).2,
    (hXv 2 (by norm_num) 0 (by norm_num)).2, (hXv 2 (by norm_num) 1 (by norm_num)).2,
    (hXv 2 (by norm_num) 2 (by norm_num)).2, ↓reduceIte, rc, vl] at eD eN0 eN1 eN2
  simp only [show (1 : Nat) ≠ 0 from by norm_num, show (2 : Nat) ≠ 0 from by norm_num,
    show (2 : Nat) ≠ 1 from by norm_num, ↓reduceIte] at eD eN0 eN1 eN2
  -- the real values of the U parts
  have rv : ∀ j < 1716, tOK3 j = true → ∀ i < 3, kEval z (uB j i) = kEval (tv b c W) (uK j i) :=
    fun j hj h i hi => (hval j hj h i hi).2
  simp only [rv u hu hu3 0 (by norm_num), rv u hu hu3 1 (by norm_num), rv u hu hu3 2 (by norm_num),
    rv v1 hv1 ht1 0 (by norm_num), rv v1 hv1 ht1 1 (by norm_num), rv v1 hv1 ht1 2 (by norm_num),
    rv v2 hv2 ht2 0 (by norm_num), rv v2 hv2 ht2 1 (by norm_num), rv v2 hv2 ht2 2 (by norm_num),
    rv v3 hv3 ht3 0 (by norm_num), rv v3 hv3 ht3 1 (by norm_num), rv v3 hv3 ht3 2 (by norm_num)]
    at eD eN0 eN1 eN2
  intro y hy
  have H1 := h1 y hy
  have H2 := h2 y hy
  have H3 := h3 y hy
  simp only [uK] at eD eN0 eN1 eN2
  refine finish _ _ _ _ _ _ _ _ (cramer _ _ _ _ _ _ _ _ _ _ _ _ y.1 y.2) H1 H2 H3 ?_
  cases fl
  · simp only [Bool.false_eq_true, ↓reduceIte] at eD eN0 eN1 eN2
    right; unfold rdet; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [↓reduceIte] at eD eN0 eN1 eN2
    left; unfold rdet; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end EL.UCone

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow

/-- (C1) of a direct class, from (C1) of the base classes -/
theorem C1U_direct (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) (u : Nat) (hd : direct u = true) : C1U n W m u := by
  simp only [direct, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at hd
  rcases hd with hb | ⟨e, he, heu⟩
  · exact hB u hb
  · have hok := List.all_eq_true.1 ent_all e he
    have ht2 : e.2 < UConeData.nTri := by
      simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1.2
    have htr := tri_all e.2 ht2
    have hmem : (tri e.2).1 ∈ UConeData.baseIds ∧ (tri e.2).2.1 ∈ UConeData.baseIds ∧
        (tri e.2).2.2.1 ∈ UConeData.baseIds := by
      have h' := htr
      simp only [tripleOK, Bool.and_eq_true, List.contains_iff_mem] at h'
      exact ⟨h'.1.1.1.1.1.1.1.2, h'.1.1.1.1.1.1.2, h'.1.1.1.1.1.2⟩
    have := C1U_of_entry n hn m W hW e hok htr (hB _ hmem.1) (hB _ hmem.2.1) (hB _ hmem.2.2)
    rw [show u = e.1 by simpa using heu.symm]; exact this

/-- **(C1) from the base classes**: (C1) for the base classes gives (C1) for every U class outside the first
family, on every actual path with W ≥ W* (directly, or by the mirror symmetry `EL.UMirror.C1U_mirror`) -/
theorem hU_of_base (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u := by
  intro u hu hm
  have hc := cov_all u hu
  simp only [covP, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with (h4 | hd) | ⟨q, hq, hqu, hd⟩
  · exact absurd h4 hm
  · exact C1U_direct n hn m W hW hB u hd
  · have hmir := List.all_eq_true.1 mir_all q hq
    rw [← hqu]
    exact EL.UMirror.C1U_mirror n W m q.2 q.1 hmir (C1U_direct n hn m W hW hB q.2 hd)

end EL.UCone
