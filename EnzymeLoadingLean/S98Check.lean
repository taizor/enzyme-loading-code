/-
  Phase 40: Theorem S98, the kernel checks: every stored middle letter keeps the cones (728 letters, of which 28 + 28
  have a block inside a level, 219 rise from level 1 to level 2 and one is the bounce), and every start and last
  letter lands in them.  The range is cut only to bound the memory of the kernel.
-/
import EnzymeLoadingLean.S98Def

set_option Elab.async false
set_option maxRecDepth 100000

namespace EL.S98
open EL

def midR (a k : Nat) : Bool := (List.range' a k).all (fun i => midOK (TierDB.midL.getD i []))

theorem mid_0 : midR 0 6 = true := by decide +kernel
theorem mid_6 : midR 6 6 = true := by decide +kernel
theorem mid_12 : midR 12 6 = true := by decide +kernel
theorem mid_18 : midR 18 6 = true := by decide +kernel
theorem mid_24 : midR 24 6 = true := by decide +kernel
theorem mid_30 : midR 30 6 = true := by decide +kernel
theorem mid_36 : midR 36 6 = true := by decide +kernel
theorem mid_42 : midR 42 6 = true := by decide +kernel
theorem mid_48 : midR 48 6 = true := by decide +kernel
theorem mid_54 : midR 54 6 = true := by decide +kernel
theorem mid_60 : midR 60 6 = true := by decide +kernel
theorem mid_66 : midR 66 6 = true := by decide +kernel
theorem mid_72 : midR 72 21 = true := by decide +kernel
theorem mid_93 : midR 93 21 = true := by decide +kernel
theorem mid_114 : midR 114 21 = true := by decide +kernel
theorem mid_135 : midR 135 21 = true := by decide +kernel
theorem mid_156 : midR 156 21 = true := by decide +kernel
theorem mid_177 : midR 177 21 = true := by decide +kernel
theorem mid_198 : midR 198 21 = true := by decide +kernel
theorem mid_219 : midR 219 21 = true := by decide +kernel
theorem mid_240 : midR 240 21 = true := by decide +kernel
theorem mid_261 : midR 261 21 = true := by decide +kernel
theorem mid_282 : midR 282 21 = true := by decide +kernel
theorem mid_303 : midR 303 21 = true := by decide +kernel
theorem mid_324 : midR 324 21 = true := by decide +kernel
theorem mid_345 : midR 345 21 = true := by decide +kernel
theorem mid_366 : midR 366 21 = true := by decide +kernel
theorem mid_387 : midR 387 21 = true := by decide +kernel
theorem mid_408 : midR 408 21 = true := by decide +kernel
theorem mid_429 : midR 429 21 = true := by decide +kernel
theorem mid_450 : midR 450 21 = true := by decide +kernel
theorem mid_471 : midR 471 21 = true := by decide +kernel
theorem mid_492 : midR 492 21 = true := by decide +kernel
theorem mid_513 : midR 513 21 = true := by decide +kernel
theorem mid_534 : midR 534 21 = true := by decide +kernel
theorem mid_555 : midR 555 21 = true := by decide +kernel
theorem mid_576 : midR 576 21 = true := by decide +kernel
theorem mid_597 : midR 597 21 = true := by decide +kernel
theorem mid_618 : midR 618 21 = true := by decide +kernel
theorem mid_639 : midR 639 21 = true := by decide +kernel
theorem mid_660 : midR 660 21 = true := by decide +kernel
theorem mid_681 : midR 681 21 = true := by decide +kernel
theorem mid_702 : midR 702 21 = true := by decide +kernel
theorem mid_723 : midR 723 5 = true := by decide +kernel

theorem starts_ok : TierDB.firstL.all (startOK' 1) = true := by decide +kernel
theorem lasts_ok : TierDB.lastL.all lastOK = true := by decide +kernel
theorem open_0 : (List.range' 0 182).all (fun i => startOK' 0 (TierDB.midL.getD i [])) = true := by decide +kernel
theorem open_182 : (List.range' 182 182).all (fun i => startOK' 0 (TierDB.midL.getD i [])) = true := by decide +kernel
theorem open_364 : (List.range' 364 182).all (fun i => startOK' 0 (TierDB.midL.getD i [])) = true := by decide +kernel
theorem open_546 : (List.range' 546 182).all (fun i => startOK' 0 (TierDB.midL.getD i [])) = true := by decide +kernel

theorem midR_get {a k : Nat} (h : midR a k = true) (i : Nat) (h1 : a ≤ i) (h2 : i < a + k) :
    midOK (TierDB.midL.getD i []) = true :=
  List.all_eq_true.1 h i (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem mid_ok (i : Nat) (hi : i < 728) : midOK (TierDB.midL.getD i []) = true := by
  rcases Nat.lt_or_ge i 6 with h | h6
  · exact midR_get mid_0 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12 with h | h12
  · exact midR_get mid_6 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 18 with h | h18
  · exact midR_get mid_12 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 24 with h | h24
  · exact midR_get mid_18 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 30 with h | h30
  · exact midR_get mid_24 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 36 with h | h36
  · exact midR_get mid_30 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 42 with h | h42
  · exact midR_get mid_36 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 48 with h | h48
  · exact midR_get mid_42 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 54 with h | h54
  · exact midR_get mid_48 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 60 with h | h60
  · exact midR_get mid_54 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 66 with h | h66
  · exact midR_get mid_60 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 72 with h | h72
  · exact midR_get mid_66 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 93 with h | h93
  · exact midR_get mid_72 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 114 with h | h114
  · exact midR_get mid_93 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 135 with h | h135
  · exact midR_get mid_114 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 156 with h | h156
  · exact midR_get mid_135 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 177 with h | h177
  · exact midR_get mid_156 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 198 with h | h198
  · exact midR_get mid_177 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 219 with h | h219
  · exact midR_get mid_198 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 240 with h | h240
  · exact midR_get mid_219 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 261 with h | h261
  · exact midR_get mid_240 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 282 with h | h282
  · exact midR_get mid_261 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 303 with h | h303
  · exact midR_get mid_282 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 324 with h | h324
  · exact midR_get mid_303 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 345 with h | h345
  · exact midR_get mid_324 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 366 with h | h366
  · exact midR_get mid_345 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 387 with h | h387
  · exact midR_get mid_366 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 408 with h | h408
  · exact midR_get mid_387 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 429 with h | h429
  · exact midR_get mid_408 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 450 with h | h450
  · exact midR_get mid_429 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 471 with h | h471
  · exact midR_get mid_450 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 492 with h | h492
  · exact midR_get mid_471 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 513 with h | h513
  · exact midR_get mid_492 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 534 with h | h534
  · exact midR_get mid_513 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 555 with h | h555
  · exact midR_get mid_534 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 576 with h | h576
  · exact midR_get mid_555 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 597 with h | h597
  · exact midR_get mid_576 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 618 with h | h618
  · exact midR_get mid_597 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 639 with h | h639
  · exact midR_get mid_618 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 660 with h | h660
  · exact midR_get mid_639 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 681 with h | h681
  · exact midR_get mid_660 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 702 with h | h702
  · exact midR_get mid_681 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 723 with h | h723
  · exact midR_get mid_702 i (by omega) (by omega)
  exact midR_get mid_723 i (by omega) (by omega)

theorem open_ok (i : Nat) (hi : i < 728) : startOK' 0 (TierDB.midL.getD i []) = true := by
  rcases (show (0 ≤ i ∧ i < 0 + 182) ∨ (182 ≤ i ∧ i < 182 + 182) ∨ (364 ≤ i ∧ i < 364 + 182) ∨
      (546 ≤ i ∧ i < 546 + 182) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact List.all_eq_true.1 open_0 i (List.mem_range'_1.2 ⟨h1, h2⟩)
  · exact List.all_eq_true.1 open_182 i (List.mem_range'_1.2 ⟨h1, h2⟩)
  · exact List.all_eq_true.1 open_364 i (List.mem_range'_1.2 ⟨h1, h2⟩)
  · exact List.all_eq_true.1 open_546 i (List.mem_range'_1.2 ⟨h1, h2⟩)

end EL.S98
