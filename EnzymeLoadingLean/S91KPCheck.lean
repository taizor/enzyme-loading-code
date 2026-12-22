/-
  Phase 27: the kernel checks of the cone reduction of the K and P rows of the class that rises at L - 2.
-/
import EnzymeLoadingLean.S91KPDef

set_option Elab.async false

namespace EL.S91
open EL

set_option maxRecDepth 100000 in
theorem gen_0 : (S91Data.reps.getD 0 []).all (genOK 0 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem gen_2 : (S91Data.reps.getD 2 []).all (genOK 0 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem gen_4 : (S91Data.reps.getD 4 []).all (genOK 1 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem gen_5 : (S91Data.reps.getD 5 []).all (genOK 1 2) = true := by decide +kernel
theorem gen_1 : (S91Data.reps.getD 1 []).all (genOK 0 1) = true := by decide
theorem gen_3 : (S91Data.reps.getD 3 []).all (genOK 1 0) = true := by decide

set_option maxRecDepth 100000 in
theorem tri_all : (List.range S91Data.tris.length).all triOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rep_all : (List.range 144).all repOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mem_0 : (List.range 33).all (memOK 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_1 : (List.range 33).all (memOK 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_2 : (List.range 33).all (memOK 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_3 : (List.range 33).all (memOK 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_4 : (List.range 33).all (memOK 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_5 : (List.range 33).all (memOK 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_6 : (List.range 33).all (memOK 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_7 : (List.range 33).all (memOK 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_8 : (List.range 33).all (memOK 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_9 : (List.range 33).all (memOK 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_10 : (List.range 33).all (memOK 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_11 : (List.range 33).all (memOK 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_12 : (List.range 33).all (memOK 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_13 : (List.range 33).all (memOK 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_14 : (List.range 33).all (memOK 14) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_15 : (List.range 33).all (memOK 15) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_16 : (List.range 33).all (memOK 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_17 : (List.range 33).all (memOK 17) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_18 : (List.range 33).all (memOK 18) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_19 : (List.range 33).all (memOK 19) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_20 : (List.range 33).all (memOK 20) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_21 : (List.range 33).all (memOK 21) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_22 : (List.range 33).all (memOK 22) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_23 : (List.range 33).all (memOK 23) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_24 : (List.range 33).all (memOK 24) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_25 : (List.range 33).all (memOK 25) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_26 : (List.range 33).all (memOK 26) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_27 : (List.range 33).all (memOK 27) = true := by decide +kernel

/-- all membership checks -/
theorem mem_all (s e : Nat) (hs : s < 28) (he : e < 33) : memOK s e = true := by
  have key : ∀ s < 28, (List.range 33).all (memOK s) = true := by
    intro s hs
    interval_cases s
    · exact mem_0
    · exact mem_1
    · exact mem_2
    · exact mem_3
    · exact mem_4
    · exact mem_5
    · exact mem_6
    · exact mem_7
    · exact mem_8
    · exact mem_9
    · exact mem_10
    · exact mem_11
    · exact mem_12
    · exact mem_13
    · exact mem_14
    · exact mem_15
    · exact mem_16
    · exact mem_17
    · exact mem_18
    · exact mem_19
    · exact mem_20
    · exact mem_21
    · exact mem_22
    · exact mem_23
    · exact mem_24
    · exact mem_25
    · exact mem_26
    · exact mem_27
  exact List.all_eq_true.1 (key s hs) e (List.mem_range.2 he)

/-- all generator tests of the representatives -/
theorem gen_all (side p : Nat) (hs : side < 2) (hp : p < 3) : (S91Data.reps.getD (3 * side + p) []).all (genOK side p) = true := by
  interval_cases side <;> interval_cases p
  · exact gen_0
  · exact gen_1
  · exact gen_2
  · exact gen_3
  · exact gen_4
  · exact gen_5

end EL.S91
