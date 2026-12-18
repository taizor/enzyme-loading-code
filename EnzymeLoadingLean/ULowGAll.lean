/-
  Phase 11 (continued): split (8 classes) and base4 (2 classes).
  * split: nine integer subdomains b, c ∈ {1, 2, ≥ 3} (`splitSpecs`); `C1U_split`: (C1) on every actual path with
    positive integer sizes (INTEGER-PATH-ASSEMBLY: the integer specialization is needed only here).
  * base4: X − Π ≥ 21, 2Z − Π ≥ 20 at the cut t = m + 1 ≥ 5 (`base4Spec`); `C1U_base4`: (C1) for m ≥ 4 (real sizes).
    For m ≤ 3 the base4 classes remain open (v2.31 certifies them only with T ≥ 4, verify_s88.py T4).
  * `remaining_hU13`: on integer paths, the U obligation reduces to the 32 vertex classes (every m) and the 2 base4
    classes for m ≤ 3.
-/
import EnzymeLoadingLean.ULowGData
import EnzymeLoadingLean.ULowM2All

namespace EL.ULowG
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov EL.ULowM EL.ULowDom EL.RemSet

def splitSpecs : List Spec :=
  [⟨true, 1, true, 1, 1, 0⟩, ⟨true, 1, true, 2, 1, 0⟩, ⟨true, 1, false, 3, 1, 0⟩,
   ⟨true, 2, true, 1, 1, 0⟩, ⟨true, 2, true, 2, 1, 0⟩, ⟨true, 2, false, 3, 1, 0⟩,
   ⟨false, 3, true, 1, 1, 0⟩, ⟨false, 3, true, 2, 1, 0⟩, ⟨false, 3, false, 3, 1, 0⟩]

def base4Spec : Spec := ⟨false, 1, false, 1, 21, 20⟩

def splitOK (u : Nat) (cs9 : List (List (Nat × List (List Nat × Poly)))) : Bool :=
  cs9.length == 9 && (splitSpecs.zip cs9).all (fun q => uclsG q.1 u q.2)

theorem split_ok_205 : splitOK 205 (Data.split_205).2 = true := by decide +kernel
theorem split_ok_209 : splitOK 209 (Data.split_209).2 = true := by decide +kernel
theorem split_ok_244 : splitOK 244 (Data.split_244).2 = true := by decide +kernel
theorem split_ok_248 : splitOK 248 (Data.split_248).2 = true := by decide +kernel
theorem split_ok_289 : splitOK 289 (Data.split_289).2 = true := by decide +kernel
theorem split_ok_295 : splitOK 295 (Data.split_295).2 = true := by decide +kernel
theorem split_ok_328 : splitOK 328 (Data.split_328).2 = true := by decide +kernel
theorem split_ok_334 : splitOK 334 (Data.split_334).2 = true := by decide +kernel

theorem base4_ok : Data.base4Data.all (fun e => uclsG base4Spec e.1 e.2) = true := by decide +kernel

theorem split_data_ok : Data.splitData.all (fun e => splitOK e.1 e.2) = true := by
  simp only [Data.splitData, List.all_cons, List.all_nil, Bool.and_true, split_ok_205, split_ok_209, split_ok_244, split_ok_248, split_ok_289, split_ok_295, split_ok_328, split_ok_334]

theorem int_fit (k : ℕ) (hk : 1 ≤ k) : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega

theorem split_fit (b c : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) : ∃ s ∈ splitSpecs, Fits s (b : ℝ) (c : ℝ) := by
  rcases int_fit b hb with rfl | rfl | hb3 <;> rcases int_fit c hc with rfl | rfl | hc3
  · exact ⟨⟨true, 1, true, 1, 1, 0⟩, by simp [splitSpecs], by simp [Fits]⟩
  · exact ⟨⟨true, 1, true, 2, 1, 0⟩, by simp [splitSpecs], by simp [Fits]⟩
  · exact ⟨⟨true, 1, false, 3, 1, 0⟩, by simp [splitSpecs], by simp [Fits]; exact_mod_cast hc3⟩
  · exact ⟨⟨true, 2, true, 1, 1, 0⟩, by simp [splitSpecs], by simp [Fits]⟩
  · exact ⟨⟨true, 2, true, 2, 1, 0⟩, by simp [splitSpecs], by simp [Fits]⟩
  · exact ⟨⟨true, 2, false, 3, 1, 0⟩, by simp [splitSpecs], by simp [Fits]; exact_mod_cast hc3⟩
  · exact ⟨⟨false, 3, true, 1, 1, 0⟩, by simp [splitSpecs], by simp [Fits]; exact_mod_cast hb3⟩
  · exact ⟨⟨false, 3, true, 2, 1, 0⟩, by simp [splitSpecs], by simp [Fits]; exact_mod_cast hb3⟩
  · exact ⟨⟨false, 3, false, 3, 1, 0⟩, by simp [splitSpecs], by
      simp [Fits]; exact ⟨by exact_mod_cast hb3, by exact_mod_cast hc3⟩⟩

/-- **SPLIT-C1U** on integer paths -/
theorem C1U_split (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W)
    (u : Nat) (hu : u < 1716) (cs9 : List (List (Nat × List (List Nat × Poly)))) (h : splitOK u cs9 = true) :
    C1U (fun t => (N t : ℝ)) W m u := by
  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t
  simp only [splitOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  obtain ⟨s, hs, hf⟩ := split_fit (N (m + 2)) (N (m + 3)) (hN _) (hN _)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  have hi9 : i < 9 := by simpa [splitSpecs] using hi
  have hz : (splitSpecs.zip cs9)[i]'(by simp [hl, hi9]; simpa [splitSpecs] using hi9) ∈ splitSpecs.zip cs9 :=
    List.getElem_mem _
  have hc := ha _ hz
  simp only [List.getElem_zip] at hc
  refine C1U_of_uG _ _ hn m W hW u hu _ hc hf ?_ ?_
  · have := Xq_one _ hn (m + 1) (by omega)
    have hx : (splitSpecs[i]'hi).xOff = 1 := by
      interval_cases i <;> rfl
    rw [hx]; simpa using this
  · have := Zhalf _ hn (m + 1)
    have hf0 : (splitSpecs[i]'hi).fOff = 0 := by
      interval_cases i <;> rfl
    rw [hf0]; simp; linarith

/-- **BASE4-C1U** for m ≥ 4 -/
theorem C1U_base4 (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (hm : 4 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (u : Nat) (hu : u < 1716) (cs : List (Nat × List (List Nat × Poly))) (h : uclsG base4Spec u cs = true) :
    C1U n W m u :=
  C1U_of_uG base4Spec n hn m W hW u hu cs h ⟨by simpa [base4Spec] using hn (m + 2), by simpa [base4Spec] using hn (m + 3)⟩
    (by have := Xq_21 n hn (m + 1) (by omega); simpa [base4Spec] using this)
    (by have := F_20 n hn (m + 1) (by omega); simpa [base4Spec] using this)

def vertexIds : List Nat := remList12.filter (fun u => gd EL.TailPart.uModeC u 9 == 3)

theorem rem12_split : remList12.all (fun u => (gd EL.TailPart.uModeC u 9 == 1 && Data.splitIds.contains u) ||
    (gd EL.TailPart.uModeC u 9 == 2 && Data.base4Ids.contains u) || gd EL.TailPart.uModeC u 9 == 3) = true ∧
    Data.splitIds = Data.splitData.map Prod.fst ∧ Data.base4Ids = Data.base4Data.map Prod.fst ∧
    vertexIds.length = 32 := by decide +kernel

theorem rem12_lt (u : Nat) (h : u ∈ remList12) : u < 1716 := by
  simp only [remList12, remList11, List.mem_filter] at h
  exact ((rem_iff u).1 h.1.1).1

/-- **HU-REMAINING** (integer paths): only the vertex classes (every m) and the base4 classes for m ≤ 3 remain -/
theorem remaining_hU13 (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ)
    (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W)
    (hV : ∀ u ∈ vertexIds, C1U (fun t => (N t : ℝ)) W m u)
    (hB4 : m ≤ 3 → ∀ u ∈ Data.base4Ids, C1U (fun t => (N t : ℝ)) W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u := by
  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t
  refine remaining_hU12 _ hn m W hW (fun u hu => ?_)
  have hc := List.all_eq_true.1 rem12_split.1 u hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
  rcases hc with ((⟨-, hs⟩ | ⟨-, hb⟩) | hv)
  · rw [rem12_split.2.1] at hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    exact C1U_split N hN m W hW e.1 (rem12_lt _ hu) e.2 (List.all_eq_true.1 split_data_ok e he)
  · by_cases hm : 4 ≤ m
    · rw [rem12_split.2.2.1] at hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact C1U_base4 _ hn m hm W hW e.1 (rem12_lt _ hu) e.2 (List.all_eq_true.1 base4_ok e he)
    · exact hB4 (by omega) u hb
  · exact hV u (List.mem_filter.2 ⟨hu, by simpa using hv⟩)

end EL.ULowG
