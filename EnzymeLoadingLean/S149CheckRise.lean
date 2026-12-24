/-
  Phase 41: the open-start paths (Propositions S140 to S149), the kernel check of the rises 1 → 2 of `S149Def`.
-/
import EnzymeLoadingLean.S149Check

set_option Elab.async false

namespace EL.S149
open EL EL.S140

set_option maxRecDepth 100000 in
theorem m12_a : all91 m12W 0 = true ∧ all91 m12W 91 = true ∧ all91 m12W 182 = true ∧ all91 m12W 273 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem m12_b : all91 m12W 364 = true ∧ all91 m12W 455 = true ∧ all91 m12W 546 = true ∧ all91 m12W 637 = true := by decide +kernel
theorem m12_ok (i : Nat) (hi : i < 728) : m12W (TierDB.midL.getD i []) = true := all_of m12W m12_a m12_b i hi

end EL.S149
