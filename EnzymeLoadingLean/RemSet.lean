/-
  Phase 11 (A): exactness of the remaining set of U classes, checked in linear passes (no quadratic counting).

  The label list `lab` (RemSetData, untrusted) is checked against `uModeC` (first family), `hint44` (the 44) and
  `passList` (Phase 10).  `idxP p l` lists the positions i with `p l[i]` in increasing order; `mem_idxP` gives its
  membership exactly, `nodup_idxP` its absence of duplicates.

  * `rem_iff` (REMAINING-SET-EXACTNESS): u ∈ remList ↔ u < 1716, u not first family, u not among the 44, u ∉ passList.
  * `rem_len` (REMAINING-COUNT-359), `remBase_len` (REMAINING-BASE-317), kinds 8 / 2 / 32.
  * `cert_len`, `cert_nodup`, `cert_iff` (CERTIFIED-SET-NODUP): the certified union (the 44 ∪ passList) has 1,333
    distinct members; `cover`: every index < 1716 is first family, certified or remaining, and these are disjoint.
-/
import EnzymeLoadingLean.S88Asm44
import EnzymeLoadingLean.ULowAll
import EnzymeLoadingLean.RemSetData

namespace EL.RemSet
open EL.TailCov EL.ULowData EL.U44

/-! ### positions of a predicate -/

def idxGo (p : Nat → Bool) : Nat → List Nat → List Nat
  | _, [] => []
  | i, x :: xs => if p x then i :: idxGo p (i + 1) xs else idxGo p (i + 1) xs

def idxP (p : Nat → Bool) (l : List Nat) : List Nat := idxGo p 0 l

theorem mem_idxGo (p : Nat → Bool) : ∀ (l : List Nat) (i j : Nat),
    j ∈ idxGo p i l ↔ i ≤ j ∧ j < i + l.length ∧ p (l.getD (j - i) 0) = true
  | [], i, j => by simp [idxGo]; omega
  | x :: xs, i, j => by
    have ih := mem_idxGo p xs (i + 1) j
    by_cases hj : j = i
    · subst hj
      have hn : j ∉ idxGo p (j + 1) xs := by rw [ih]; omega
      by_cases hx : p x <;> simp [idxGo, hx, hn]
    · have e : j ∈ idxGo p i (x :: xs) ↔ j ∈ idxGo p (i + 1) xs := by
        by_cases hx : p x <;> simp [idxGo, hx, hj]
      rw [e, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ]; exact h3
      · rintro ⟨h1, h2, h3⟩
        simp at h2
        refine ⟨by omega, by omega, ?_⟩
        rw [show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ] at h3; exact h3

theorem mem_idxP (p : Nat → Bool) (l : List Nat) (j : Nat) :
    j ∈ idxP p l ↔ j < l.length ∧ p (l.getD j 0) = true := by
  unfold idxP; rw [mem_idxGo]; simp

theorem nodup_idxGo (p : Nat → Bool) : ∀ (l : List Nat) (i : Nat), (idxGo p i l).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, i => by
    by_cases hx : p x
    · simp only [idxGo, hx, if_true]
      refine List.nodup_cons.2 ⟨fun h => ?_, nodup_idxGo p xs (i + 1)⟩
      rw [mem_idxGo] at h; omega
    · simp only [idxGo, hx]; exact nodup_idxGo p xs (i + 1)

theorem nodup_idxP (p : Nat → Bool) (l : List Nat) : (idxP p l).Nodup := nodup_idxGo p l 0

/-! ### the chunked mode table as a flat list -/

theorem gd_flatten {α : Type} (d : α) : ∀ (C : List (List α)) (k : Nat),
    (∀ c ∈ C.dropLast, c.length = 100) → (∀ c ∈ C, c.length ≤ 100) → gd C k d = C.flatten.getD k d
  | [], k, _, _ => by simp [gd]
  | [c], k, _, h2 => by
    have hc := h2 c (by simp)
    by_cases hk : k < 100
    · simp [gd, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · have h1 : 1 ≤ k / 100 := by omega
      have e : [c].getD (k / 100) [] = [] := List.getD_eq_default _ _ (by simp; omega)
      simp only [gd, e, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.getD_eq_default _ _ (by omega : c.length ≤ k)]
      simp
  | c :: c' :: C, k, h1, h2 => by
    have hc : c.length = 100 := h1 c (by simp)
    have ih := gd_flatten d (c' :: C) (k - 100) (fun x hx => h1 x (by
      rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    by_cases hk : k < 100
    · simp only [gd, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, List.getD_cons_zero, List.flatten_cons]
      rw [List.getD_append _ _ _ _ (by omega)]
    · have e1 : k / 100 = (k - 100) / 100 + 1 := by omega
      have e2 : k % 100 = (k - 100) % 100 := by omega
      have : gd (c :: c' :: C) k d = gd (c' :: C) (k - 100) d := by
        simp only [gd, e1, e2, List.getD_cons_succ]
      rw [this, ih]
      show (c' :: C).flatten.getD (k - 100) d = (c ++ (c' :: C).flatten).getD k d
      rw [List.getD_append_right _ _ _ _ (by rw [hc]; omega), hc]

def modes : List Nat := EL.TailPart.uModeC.flatten

theorem modes_shape : (EL.TailPart.uModeC.dropLast.all (fun c => c.length == 100)) = true ∧
    (EL.TailPart.uModeC.all (fun c => c.length ≤ 100)) = true := by decide +kernel

theorem gd_modes (u : Nat) : gd EL.TailPart.uModeC u 9 = modes.getD u 9 :=
  gd_flatten 9 _ u (fun c hc => by simpa using List.all_eq_true.1 modes_shape.1 c hc)
    (fun c hc => by simpa using List.all_eq_true.1 modes_shape.2 c hc)

/-! ### the checks of the label list -/

def S44 : List Nat := hint44.map (fun h => h.2 - 1)
def firstList : List Nat := idxP (· == 0) lab
def i44 : List Nat := idxP (fun x => x == 1 || x == 3) lab
def certList : List Nat := idxP (fun x => x == 1 || x == 2 || x == 3) lab
def remList : List Nat := idxP (· == 4) lab

theorem lab_shape : lab.length = 1716 ∧ modes.length = 1716 ∧ lab.all (· < 5) = true := by decide +kernel

/-- label 0 exactly at the first family -/
theorem lab_modes : (lab.zip modes).all (fun q => (q.1 == 0) == (q.2 == 4)) = true := by decide +kernel

theorem i44_eq : i44.all (fun u => S44.contains u) = true ∧ S44.all (fun u => i44.contains u) = true := by
  decide +kernel

theorem pass_eq : passList = idxP (fun x => x == 2 || x == 3) lab := by decide +kernel

theorem hint44_len : hint44.length = 44 := by decide +kernel

theorem lab_at (u : Nat) (hu : u < 1716) : lab.getD u 0 < 5 := by
  have h := List.all_eq_true.1 lab_shape.2.2 (lab.getD u 0) (by
    rw [List.getD_eq_getElem _ _ (by rw [lab_shape.1]; exact hu)]; exact List.getElem_mem _)
  simpa using h

theorem first_iff (u : Nat) (hu : u < 1716) : gd EL.TailPart.uModeC u 9 = 4 ↔ lab.getD u 0 = 0 := by
  rw [gd_modes]
  have hl : u < (lab.zip modes).length := by simp [lab_shape.1, lab_shape.2.1, hu]
  have h := List.all_eq_true.1 lab_modes _ (List.getElem_mem hl)
  rw [List.getElem_zip] at h
  rw [List.getD_eq_getElem _ _ (by rw [lab_shape.2.1]; exact hu), List.getD_eq_getElem _ _ (by rw [lab_shape.1]; exact hu)]
  simp only [beq_iff_eq] at h
  have := h; simp only [Bool.beq_eq_decide_eq, decide_eq_decide] at this
  exact this.symm

theorem in44_iff (u : Nat) : (∃ k < 44, (hint44.getD k default).2 - 1 = u) ↔ u ∈ i44 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hm : (hint44.getD k default).2 - 1 ∈ S44 := by
      unfold S44; rw [List.getD_eq_getElem _ _ (by rw [hint44_len]; exact hk)]
      exact List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
    simpa using List.all_eq_true.1 i44_eq.2 _ hm
  · intro h
    have hm : u ∈ S44 := by simpa using List.all_eq_true.1 i44_eq.1 _ h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    exact ⟨k, by rw [hint44_len] at hk; exact hk, by rw [List.getD_eq_getElem _ _ hk]⟩

/-- **REMAINING-SET-EXACTNESS** -/
theorem rem_iff (u : Nat) : u ∈ remList ↔ u < 1716 ∧ gd EL.TailPart.uModeC u 9 ≠ 4 ∧
    (∀ k < 44, (hint44.getD k default).2 - 1 ≠ u) ∧ u ∉ passList := by
  have h44 : (∀ k < 44, (hint44.getD k default).2 - 1 ≠ u) ↔ u ∉ i44 := by
    rw [← in44_iff]; push Not; rfl
  rw [h44, pass_eq, remList, mem_idxP, mem_idxP, i44, mem_idxP, lab_shape.1]
  constructor
  · rintro ⟨hu, h4⟩
    have h4' : lab.getD u 0 = 4 := by simpa using h4
    refine ⟨hu, fun h => ?_, ?_, ?_⟩
    · rw [first_iff u hu] at h; omega
    · intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
    · intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
  · rintro ⟨hu, hf, h1, h2⟩
    rw [Ne, first_iff u hu] at hf
    have := lab_at u hu
    simp only [hu, true_and, Bool.or_eq_true, beq_iff_eq, not_or] at h1 h2
    refine ⟨hu, ?_⟩
    simp only [beq_iff_eq]; omega

/-- **REMAINING-COUNT-359**, kinds (**REMAINING-BASE-317**) -/
theorem rem_len : remList.length = 359 := by decide +kernel
theorem rem_kinds : (remList.filter (fun u => gd EL.TailPart.uModeC u 9 == 0)).length = 317 ∧
    (remList.filter (fun u => gd EL.TailPart.uModeC u 9 == 1)).length = 8 ∧
    (remList.filter (fun u => gd EL.TailPart.uModeC u 9 == 2)).length = 2 ∧
    (remList.filter (fun u => gd EL.TailPart.uModeC u 9 == 3)).length = 32 := by decide +kernel
theorem rem_nodup : remList.Nodup := nodup_idxP _ _

/-- **CERTIFIED-SET-NODUP**: the certified union (the 44 ∪ passList) -/
theorem cert_len : certList.length = 1333 ∧ firstList.length = 24 ∧ i44.length = 44 := by decide +kernel
theorem cert_nodup : certList.Nodup := nodup_idxP _ _

theorem cert_iff (u : Nat) : u ∈ certList ↔ (∃ k < 44, (hint44.getD k default).2 - 1 = u) ∨ u ∈ passList := by
  rw [in44_iff, pass_eq, certList, i44, mem_idxP, mem_idxP, mem_idxP]
  constructor
  · rintro ⟨hu, h⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · left; exact ⟨hu, by rw [h]; rfl⟩
    · right; exact ⟨hu, by rw [h]; rfl⟩
    · left; exact ⟨hu, by rw [h]; rfl⟩
  · rintro (⟨hu, h⟩ | ⟨hu, h⟩) <;> refine ⟨hu, ?_⟩ <;> simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢ <;> omega

/-- every index < 1716 is first family, certified or remaining, and only one of them -/
theorem cover (u : Nat) (hu : u < 1716) :
    (u ∈ firstList ∨ u ∈ certList ∨ u ∈ remList) ∧ ¬ (u ∈ certList ∧ u ∈ remList) ∧
    ¬ (u ∈ firstList ∧ u ∈ remList) ∧ ¬ (u ∈ firstList ∧ u ∈ certList) := by
  have := lab_at u hu
  simp only [firstList, certList, remList, mem_idxP, lab_shape.1, hu, true_and, Bool.or_eq_true, beq_iff_eq]
  omega

end EL.RemSet
