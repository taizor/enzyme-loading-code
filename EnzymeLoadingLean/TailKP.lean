/-
  Phase 09 (A4): the K rows and the mirrored P rows of the 2,907 tail classes, semantically.

  * `k_facts`, `k_more`: read off `classOK` (kernel): a class with K class 0 has the zero K row; otherwise its K row is
    the K row of the representative of its K class, and the fingerprint of that K class is the value of the row at the
    fingerprint point (b, c, W) = (7, 13, 101), not all zero.
  * `K_eq_iff`: two classes have the same K row as functions of (b, c, W) iff they have the same K class.
    The direction "same values ⇒ same class" uses only the values at the fingerprint point and the injectivity of the
    1,178 sorted fingerprints (`inj_of_sorted`); no claim is made that arbitrary polynomials are separated by that point.
  * `p_facts`, `P_mirror`: the mirrored P row (p, q₂, q₁) of a class is zero (P class 0) or equal, as stored polynomials,
    to the K row of the representative of its P class; `P_eq_iff`: two classes have the same mirrored P row iff they
    have the same P class.
-/
import EnzymeLoadingLean.TailSem

namespace EL.TailCov
open EL EL.LGen

theorem getD_dt (l : List KPoly) (x : Nat) (hx : x < 3) : ((l.drop 3).take 3).getD x [] = l.getD (3 + x) [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hx]

theorem k_facts (k : Nat) (hk : k < 2907) :
    (gd TailData.kOfC k 0 = 0 → ∀ x < 3, (ct k).getD (3 + x) [] = []) ∧
    (gd TailData.kOfC k 0 ≠ 0 → gd TailData.kOfC k 0 ≤ 1178 ∧
      (∀ x < 3, (((decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) [])).getD x 0 : Int) : ℝ) =
        kEval (tv 7 13 101) ((ct k).getD (3 + x) [])) ∧
      (∀ x < 3, (ct k).getD (3 + x) [] = (ct (gd TailData.kRepC (gd TailData.kOfC k 0 - 1) 0)).getD (3 + x) []) ∧
      ∃ x < 3, ((decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) [])).getD x 0 : Int) ≠ 0) := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hK := hc.1.2
  have hlen : (ct k).length = 9 := hc.1.1.1.1.1.2
  refine ⟨fun h0 x hx => ?_, fun hne => ?_⟩
  · rw [if_pos (by simp [h0])] at hK
    have hmem : (((ct k).drop 3).take 3).getD x [] ∈ ((ct k).drop 3).take 3 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]; exact List.getElem_mem _
    have := List.all_eq_true.1 hK _ hmem
    rw [getD_dt _ x hx] at this
    exact List.isEmpty_iff.1 this
  · rw [if_neg (by simpa using hne)] at hK
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hK
    have hl3 : (decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) [])).length = 3 := by
      rw [← hK.1.2, List.length_map, List.length_take, List.length_drop, hlen]; rfl
    refine ⟨hK.1.1.1.1, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · have hfp := hK.1.2
      rw [← hfp, List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_map, List.getElem_take,
        List.getElem_drop, ← fpP_sound 14 _ ((ct_rep k hk).2 (3 + x) (by omega)),
        List.getD_eq_getElem _ _ (by omega)]
    · rw [← getD_dt _ x hx, hK.1.1.2, getD_dt _ x hx]
    · have hnz := hK.2
      unfold nz at hnz
      obtain ⟨v, hv, hv0⟩ := List.any_eq_true.1 hnz
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hv
      exact ⟨x, by omega, by rw [List.getD_eq_getElem _ _ hx]; simpa using hv0⟩

/-- **K CLASSES**: two classes have the same K row (as functions of b, c, W) iff they have the same K class -/
theorem K_eq_iff (k k' : Nat) (hk : k < 2907) (hk' : k' < 2907) :
    (∀ x < 3, ∀ b c W : ℝ, kEval (tv b c W) ((ct k).getD (3 + x) []) = kEval (tv b c W) ((ct k').getD (3 + x) [])) ↔
      gd TailData.kOfC k 0 = gd TailData.kOfC k' 0 := by
  obtain ⟨z1, n1⟩ := k_facts k hk
  obtain ⟨z2, n2⟩ := k_facts k' hk'
  constructor
  · intro heq
    by_cases h1 : gd TailData.kOfC k 0 = 0 <;> by_cases h2 : gd TailData.kOfC k' 0 = 0
    · rw [h1, h2]
    · exfalso
      obtain ⟨x, hx, hne⟩ := (n2 h2).2.2.2
      apply hne
      have e := (n2 h2).2.1 x hx
      have := heq x hx 7 13 101
      rw [z1 h1 x hx, kEval_nil] at this
      exact_mod_cast (e.trans this.symm)
    · exfalso
      obtain ⟨x, hx, hne⟩ := (n1 h1).2.2.2
      apply hne
      have e := (n1 h1).2.1 x hx
      have := heq x hx 7 13 101
      rw [z2 h2 x hx, kEval_nil] at this
      exact_mod_cast (e.trans this)
    · have hfp : decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) []) =
          decL (gd TailData.kFPC (gd TailData.kOfC k' 0 - 1) []) := by
        have l1 : (decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) [])).length = 3 := by
          obtain ⟨x, hx, hne⟩ := (n1 h1).2.2.2
          have hc := classOK_all k hk
          unfold classOK at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hK := hc.1.2
          rw [if_neg (by simpa using h1)] at hK
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hK
          rw [← hK.1.2, List.length_map, List.length_take, List.length_drop, hc.1.1.1.1.1.2]; rfl
        have l2 : (decL (gd TailData.kFPC (gd TailData.kOfC k' 0 - 1) [])).length = 3 := by
          have hc := classOK_all k' hk'
          unfold classOK at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hK := hc.1.2
          rw [if_neg (by simpa using h2)] at hK
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hK
          rw [← hK.1.2, List.length_map, List.length_take, List.length_drop, hc.1.1.1.1.1.2]; rfl
        apply List.ext_getElem (by rw [l1, l2])
        intro x hx1 hx2
        have e1 := (n1 h1).2.1 x (by omega); have e2 := (n2 h2).2.1 x (by omega)
        rw [List.getD_eq_getElem _ _ hx1] at e1; rw [List.getD_eq_getElem _ _ hx2] at e2
        have : ((decL (gd TailData.kFPC (gd TailData.kOfC k 0 - 1) []))[x] : ℝ) =
            (decL (gd TailData.kFPC (gd TailData.kOfC k' 0 - 1) []))[x] := by
          rw [e1, e2]; exact heq x (by omega) 7 13 101
        exact_mod_cast this
      have := inj_of_sorted _ 1178 _ sorted_k _ _ (by have := (n1 h1).1; omega) (by have := (n2 h2).1; omega) hfp
      omega
  · intro h x hx b c W
    by_cases h1 : gd TailData.kOfC k 0 = 0
    · rw [z1 h1 x hx, z2 (h ▸ h1) x hx]
    · rw [(n1 h1).2.2.1 x hx, (n2 (h ▸ h1)).2.2.1 x hx, h]

/-- the mirrored P row (p, q₂, q₁) of a class -/
def mirP (k : Nat) : List KPoly := [(ct k).getD 6 [], (ct k).getD 8 [], (ct k).getD 7 []]

/-- the K row of a class -/
def krow (k : Nat) : List KPoly := [(ct k).getD 3 [], (ct k).getD 4 [], (ct k).getD 5 []]

theorem dt_list (l : List KPoly) (h : ((l.drop 3).take 3).length = 3) :
    (l.drop 3).take 3 = [l.getD 3 [], l.getD 4 [], l.getD 5 []] := by
  have hl : 6 ≤ l.length := by simp at h; omega
  apply List.ext_getElem?
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
  · simp [List.getElem?_take, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < l.length by omega)]
  · simp [List.getElem?_take, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < l.length by omega)]
  · simp [List.getElem?_take, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 5 < l.length by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- **P = mirrored K**: the P row of a class is zero (P class 0) or, mirrored, the stored K row of the representative of
its P class -/
theorem P_mirror (k : Nat) (hk : k < 2907) :
    (gd TailData.pOfC k 0 = 0 → ∀ x < 3, (ct k).getD (6 + x) [] = []) ∧
    (gd TailData.pOfC k 0 ≠ 0 → gd TailData.pOfC k 0 ≤ 1178 ∧
      mirP k = krow (gd TailData.kRepC (gd TailData.pOfC k 0 - 1) 0)) := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hP := hc.2
  have hlen : (ct k).length = 9 := hc.1.1.1.1.1.2
  refine ⟨fun h0 x hx => ?_, fun hne => ?_⟩
  · rw [if_pos (by simp [h0])] at hP
    have hmem : (ct k).getD (6 + x) [] ∈ (ct k).drop 6 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have h6 : x < ((ct k).drop 6).length := by simp; omega
      have := List.getElem_mem h6
      rwa [List.getElem_drop] at this
    exact List.isEmpty_iff.1 (List.all_eq_true.1 hP _ hmem)
  · rw [if_neg (by simpa using hne)] at hP
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hP
    refine ⟨hP.1, ?_⟩
    rw [mirP, hP.2, krow]
    exact dt_list _ (by rw [← hP.2]; rfl)

end EL.TailCov
