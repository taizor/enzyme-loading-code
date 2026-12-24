/-
  Phase 41: Proposition S140, the kernel checks over the stored letters (728 middle letters in the two roles of a
  level-2 letter and of a first letter 0 → 2, and 271 last letters).
-/
import EnzymeLoadingLean.S140Def

set_option Elab.async false

namespace EL.S140
open EL

/-! ### the kernel checks -/

def mid2R (k : Nat) : Bool := (List.range' k 91).all (fun i => mid2W (TierDB.midL.getD i []))
def start2R (k : Nat) : Bool := (List.range' k 91).all (fun i => start2W (TierDB.midL.getD i []))

set_option maxRecDepth 100000 in
theorem last2_ok : TierDB.lastL.all last2W = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mid2_a : mid2R 0 = true ∧ mid2R 91 = true ∧ mid2R 182 = true ∧ mid2R 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mid2_b : mid2R 364 = true ∧ mid2R 455 = true ∧ mid2R 546 = true ∧ mid2R 637 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem start2_a : start2R 0 = true ∧ start2R 91 = true ∧ start2R 182 = true ∧ start2R 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem start2_b : start2R 364 = true ∧ start2R 455 = true ∧ start2R 546 = true ∧ start2R 637 = true := by decide +kernel

theorem range_split (p : Nat → Bool) (h : ∀ k ∈ [0, 91, 182, 273, 364, 455, 546, 637], (List.range' k 91).all p = true)
    (i : Nat) (hi : i < 728) : p i = true := by
  have := h (91 * (i / 91)) (by
    have : i / 91 < 8 := by omega
    interval_cases (i / 91) <;> simp)
  exact List.all_eq_true.1 this i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem mid2_ok' (i : Nat) (hi : i < 728) : mid2W (TierDB.midL.getD i []) = true :=
  range_split (fun i => mid2W (TierDB.midL.getD i [])) (by
    obtain ⟨a, b, c, d⟩ := mid2_a; obtain ⟨e, f, g, h⟩ := mid2_b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a, b, c, d, e, f, g, h⟩) i hi
theorem start2_ok (i : Nat) (hi : i < 728) : start2W (TierDB.midL.getD i []) = true :=
  range_split (fun i => start2W (TierDB.midL.getD i [])) (by
    obtain ⟨a, b, c, d⟩ := start2_a; obtain ⟨e, f, g, h⟩ := start2_b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a, b, c, d, e, f, g, h⟩) i hi

end EL.S140
