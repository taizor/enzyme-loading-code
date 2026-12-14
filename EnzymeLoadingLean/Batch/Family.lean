/-
  Phase 02: the crude family on the batch.  For each entry the kernel decides `crudeEntry` (both parities);
  members are closed by the family lemma `crude_entry_sound` without their 16 piece certificates.
-/
import EnzymeLoadingLean.Batch.SfProof1
import EnzymeLoadingLean.Batch.SfProof2
import EnzymeLoadingLean.Batch.SfProof3
import EnzymeLoadingLean.Batch.SfProof4
import EnzymeLoadingLean.Batch.SfProof5

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

theorem crude_U001 : crudeEntry U001 = false := by decide +kernel
theorem crude_U002 : crudeEntry U002 = true := by decide +kernel
theorem crude_U003 : crudeEntry U003 = true := by decide +kernel
theorem crude_U004 : crudeEntry U004 = true := by decide +kernel
theorem crude_U005 : crudeEntry U005 = true := by decide +kernel
theorem crude_U006 : crudeEntry U006 = true := by decide +kernel
theorem crude_U007 : crudeEntry U007 = true := by decide +kernel
theorem crude_U008 : crudeEntry U008 = true := by decide +kernel
theorem crude_U009 : crudeEntry U009 = true := by decide +kernel
theorem crude_U010 : crudeEntry U010 = true := by decide +kernel
theorem crude_U011 : crudeEntry U011 = true := by decide +kernel
theorem crude_U012 : crudeEntry U012 = false := by decide +kernel
theorem crude_U013 : crudeEntry U013 = false := by decide +kernel
theorem crude_U014 : crudeEntry U014 = false := by decide +kernel
theorem crude_U015 : crudeEntry U015 = false := by decide +kernel
theorem crude_U016 : crudeEntry U016 = false := by decide +kernel
theorem crude_U017 : crudeEntry U017 = false := by decide +kernel
theorem crude_U018 : crudeEntry U018 = false := by decide +kernel
theorem crude_U019 : crudeEntry U019 = false := by decide +kernel
theorem crude_U020 : crudeEntry U020 = false := by decide +kernel
theorem crude_U021 : crudeEntry U021 = false := by decide +kernel
theorem crude_U022 : crudeEntry U022 = false := by decide +kernel
theorem crude_U023 : crudeEntry U023 = false := by decide +kernel
theorem crude_U024 : crudeEntry U024 = false := by decide +kernel
theorem crude_U025 : crudeEntry U025 = false := by decide +kernel
theorem crude_U026 : crudeEntry U026 = false := by decide +kernel
theorem crude_U027 : crudeEntry U027 = false := by decide +kernel
theorem crude_U028 : crudeEntry U028 = false := by decide +kernel
theorem crude_U029 : crudeEntry U029 = false := by decide +kernel
theorem crude_U030 : crudeEntry U030 = false := by decide +kernel
theorem crude_U031 : crudeEntry U031 = false := by decide +kernel
theorem crude_U032 : crudeEntry U032 = false := by decide +kernel
theorem crude_U033 : crudeEntry U033 = false := by decide +kernel
theorem crude_U034 : crudeEntry U034 = false := by decide +kernel
theorem crude_U035 : crudeEntry U035 = false := by decide +kernel
theorem crude_U041 : crudeEntry U041 = false := by decide +kernel
theorem crude_U042 : crudeEntry U042 = false := by decide +kernel
theorem crude_U043 : crudeEntry U043 = false := by decide +kernel
theorem crude_U044 : crudeEntry U044 = false := by decide +kernel
theorem crude_U045 : crudeEntry U045 = false := by decide +kernel
theorem crude_U046 : crudeEntry U046 = false := by decide +kernel
theorem crude_U047 : crudeEntry U047 = false := by decide +kernel
theorem crude_U048 : crudeEntry U048 = false := by decide +kernel
theorem crude_U050 : crudeEntry U050 = true := by decide +kernel

/-- (C1) for the family members of the batch, from the family lemma alone -/
theorem family_C1 : ∀ e ∈ [U002, U003, U004, U005, U006, U007, U008, U009, U010, U011, U050], ∀ (todd : Bool) (k : Nat) (x : Nat → ℝ), (∀ i, 0 ≤ x i) →
    (∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf e.d) todd k).1.eval x := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [crude_entry_sound U002 sfF_U002 sfT_U002 crude_U002, crude_entry_sound U003 sfF_U003 sfT_U003 crude_U003, crude_entry_sound U004 sfF_U004 sfT_U004 crude_U004, crude_entry_sound U005 sfF_U005 sfT_U005 crude_U005, crude_entry_sound U006 sfF_U006 sfT_U006 crude_U006, crude_entry_sound U007 sfF_U007 sfT_U007 crude_U007, crude_entry_sound U008 sfF_U008 sfT_U008 crude_U008, crude_entry_sound U009 sfF_U009 sfT_U009 crude_U009, crude_entry_sound U010 sfF_U010 sfT_U010 crude_U010, crude_entry_sound U011 sfF_U011 sfT_U011 crude_U011, crude_entry_sound U050 sfF_U050 sfT_U050 crude_U050]

end EL.S88.Batch
