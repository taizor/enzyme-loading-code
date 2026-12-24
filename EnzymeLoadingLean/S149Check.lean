/-
  Phase 41: the open-start paths (Propositions S140 to S149), the kernel checks of `S149Def` over the stored letters
  (the rises 1 → 2 are in `S149CheckRise`).
-/
import EnzymeLoadingLean.S149Def
import EnzymeLoadingLean.S140Check

set_option Elab.async false

namespace EL.S149
open EL EL.S140

def all91 (p : EL.Deriv.Ent → Bool) (k : Nat) : Bool := (List.range' k 91).all (fun i => p (TierDB.midL.getD i []))

theorem all_of (p : EL.Deriv.Ent → Bool) (h1 : all91 p 0 = true ∧ all91 p 91 = true ∧ all91 p 182 = true ∧ all91 p 273 = true)
    (h2 : all91 p 364 = true ∧ all91 p 455 = true ∧ all91 p 546 = true ∧ all91 p 637 = true) (i : Nat) (hi : i < 728) :
    p (TierDB.midL.getD i []) = true :=
  range_split (fun i => p (TierDB.midL.getD i [])) (by
    obtain ⟨a, b, c, d⟩ := h1; obtain ⟨e, f, g, h⟩ := h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨a, b, c, d, e, f, g, h⟩) i hi

set_option maxRecDepth 100000 in
theorem l1_ok : TierDB.lastL.all l1W = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem l2_ok : TierDB.lastL.all l2W = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem st1_a : all91 st1W 0 = true ∧ all91 st1W 91 = true ∧ all91 st1W 182 = true ∧ all91 st1W 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem st1_b : all91 st1W 364 = true ∧ all91 st1W 455 = true ∧ all91 st1W 546 = true ∧ all91 st1W 637 = true := by decide +kernel
theorem st1_ok (i : Nat) (hi : i < 728) : st1W (TierDB.midL.getD i []) = true := all_of st1W st1_a st1_b i hi
set_option maxRecDepth 100000 in
theorem m11_a : all91 m11W 0 = true ∧ all91 m11W 91 = true ∧ all91 m11W 182 = true ∧ all91 m11W 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem m11_b : all91 m11W 364 = true ∧ all91 m11W 455 = true ∧ all91 m11W 546 = true ∧ all91 m11W 637 = true := by decide +kernel
theorem m11_ok (i : Nat) (hi : i < 728) : m11W (TierDB.midL.getD i []) = true := all_of m11W m11_a m11_b i hi
set_option maxRecDepth 100000 in
theorem m22_a : all91 m22W 0 = true ∧ all91 m22W 91 = true ∧ all91 m22W 182 = true ∧ all91 m22W 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem m22_b : all91 m22W 364 = true ∧ all91 m22W 455 = true ∧ all91 m22W 546 = true ∧ all91 m22W 637 = true := by decide +kernel
theorem m22_ok (i : Nat) (hi : i < 728) : m22W (TierDB.midL.getD i []) = true := all_of m22W m22_a m22_b i hi

end EL.S149
