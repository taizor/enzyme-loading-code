/-
  Phase 18 (revised in Phases 19 and 20): (C1) for the 28 base classes of the cone reduction (`EL.UConeData.baseIds`)
  and the U obligation of S88 for every U class outside the first family (`hU_cone`).
  The base is closed under the mirror symmetry (Phase 20, `EL.UMirror`): 14 classes are proved directly and their 14
  mirror classes follow by `EL.UMirror.C1U_mirror`.  The 14:
  * 6 classes: exact multiplier certificates checked by `uclsM` (67, 168, 475, 906 from the Phase 11 data, copied;
    404, 1473 new in Phase 19);
  * 1 class: an exact multiplier certificate on the extended region, checked by `uclsM2` (458, Phase 19);
  * 3 classes: the low-dimensional test `uclsOK` (Phase 10), checked directly (344, 348, 1508);
  * 2 classes: batch certificates of their own entries only (870, 1439; UBase);
  * 2 classes: the chain certificates of Phase 13 (186, 197; `C1U_of_vx`, `C1U_of_vx0`).
-/
import EnzymeLoadingLean.UConeSound
import EnzymeLoadingLean.ULowM2
import EnzymeLoadingLean.UBase
import EnzymeLoadingLean.VxCheck2
import EnzymeLoadingLean.VxCheck4
import EnzymeLoadingLean.VxD0m0
import EnzymeLoadingLean.VxD0m1

namespace EL.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.ULow EL.ULowM EL.UCone EL.Vx EL.TailCov

def mc67 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc67_ok : uclsM 67 mc67 = true := by decide +kernel

def mc168 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1])])]), (4, [([1], [(1, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (4, [0,2])])]), (1, []), (12, [([3], [(27, []), (12, [0,0,0,0,1]), (12, [0,0,0,1]), (36, [0,0,1]), (40, [0,1]), (12, [0,1,0,1]), (36, [0,1,1]), (12, [1,0,1]), (24, [1,1]), (12, [1,1,0,1]), (36, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (4, [([2], [(2, [0,0,0,1]), (1, [0,1])])]), (6, [([1], [(12, [0,1]), (3, [0,1,0,1]), (9, [0,1,1]), (4, [0,2])])]), (1, []), (4, [([3], [(32, []), (4, [0,0,0,0,1]), (8, [0,0,0,1]), (16, [0,0,1]), (20, [0,1]), (4, [0,1,0,1]), (12, [0,1,1]), (21, [1]), (8, [1,0,0,1]), (12, [1,0,1]), (20, [1,1]), (4, [1,1,0,1]), (12, [1,1,1])])])]
theorem mc168_ok : uclsM 168 mc168 = true := by decide +kernel

def mc475 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1])])]), (2, [([1], [(3, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (3, [0,2])])]), (1, []), (1, [([1,3], [(1, [])])]), (1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1]), (1, [0,1])])]), (1, [([1], [(5, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (1, [0,2])])]), (1, []), (1, [([3], [(1, [0,1])]), ([1,3], [(1, [])])])]
theorem mc475_ok : uclsM 475 mc475 = true := by decide +kernel

def mc906 : List (Nat × List (List Nat × Poly)) := [(12, [([3], [(2, []), (30, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (30, [1,1]), (1, [1,1,0,1]), (3, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (30, [1,1]), (11, [1,1,0,1]), (33, [1,1,1])])]), (1, []), (1, []), (1, []), (6, [([0], [(13, [0,1])]), ([3], [(7, [0,1])])]), (1, [([2], [(1, [])])]), (1, []), (1, []), (1, [([3], [(2, [0,1]), (2, [1,1])])]), (1, []), (1, []), (1, []), (6, [([0], [(7, [0,1])]), ([3], [(6, [0,1])])]), (1, []), (1, []), (1, [])]
theorem mc906_ok : uclsM 906 mc906 = true := by decide +kernel

def mc404 : List (Nat × List (List Nat × Poly)) := [(1, []), (144, [([1], [(36, []), (3, [0,0,1]), (960, [0,1]), (144, [0,1,0,1]), (432, [0,1,1]), (40, [0,2]), (180, [1,1])])]), (10, [([2], [(4, []), (5, [0,0,0,1]), (2, [0,1])])]), (108, [([3], [(1278, []), (108, [0,0,0,0,1]), (219, [0,0,0,1]), (657, [0,0,1]), (540, [0,1]), (108, [0,1,0,1]), (324, [0,1,1]), (1029, [1]), (134, [1,0,0,1]), (546, [1,0,1]), (540, [1,1]), (108, [1,1,0,1]), (324, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (12, [([1], [(40, [0,1]), (12, [0,1,0,1]), (37, [0,1,1]), (8, [0,2])])]), (2, [([2], [(1, [0,0,0,1])])]), (1, [([1,3], [(1, [])])]), (1, []), (1, []), (1, []), (1, [])]
theorem mc404_ok : uclsM 404 mc404 = true := by decide +kernel

def mc1473 : List (Nat × List (List Nat × Poly)) := [(1, []), (12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc1473_ok : uclsM 1473 mc1473 = true := by decide +kernel

def mc458 : List (Nat × List (List Nat × Poly)) := [(1, []), (2, [([1], [(5, []), (3, [0,1])])]), (2, [([2], [(1, [])])]), (12, [([3], [(4, [0,0,0,1]), (12, [0,1])]), ([5], [(39, []), (18, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [([3], [(2, []), (1, [0,0,1])]), ([4], [(3, []), (1, [0,0,1])])]), (1, []), (1, []), (1, []), (1, [])]
theorem mc458_ok : uclsM2 458 mc458 = true := by decide +kernel

theorem low344_ok : uclsOK 344 = true := by decide +kernel
theorem low348_ok : uclsOK 348 = true := by decide +kernel
theorem low1508_ok : uclsOK 1508 = true := by decide +kernel

theorem mir91 : EL.UMirror.mirOK 67 91 = true := by decide +kernel
theorem mir301 : EL.UMirror.mirOK 186 301 = true := by decide +kernel
theorem mir303 : EL.UMirror.mirOK 197 303 = true := by decide +kernel
theorem mir312 : EL.UMirror.mirOK 168 312 = true := by decide +kernel
theorem mir509 : EL.UMirror.mirOK 404 509 = true := by decide +kernel
theorem mir553 : EL.UMirror.mirOK 348 553 = true := by decide +kernel
theorem mir560 : EL.UMirror.mirOK 344 560 = true := by decide +kernel
theorem mir632 : EL.UMirror.mirOK 458 632 = true := by decide +kernel
theorem mir642 : EL.UMirror.mirOK 475 642 = true := by decide +kernel
theorem mir1215 : EL.UMirror.mirOK 906 1215 = true := by decide +kernel
theorem mir1580 : EL.UMirror.mirOK 1439 1580 = true := by decide +kernel
theorem mir1631 : EL.UMirror.mirOK 870 1631 = true := by decide +kernel
theorem mir1696 : EL.UMirror.mirOK 1473 1696 = true := by decide +kernel
theorem mir1705 : EL.UMirror.mirOK 1508 1705 = true := by decide +kernel

variable (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

theorem vx186 : C1U n W m 186 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 186 (by norm_num) _ _ D0m0.ok_186
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 186 (by norm_num) _ _ Data2.ok_186

theorem vx197 : C1U n W m 197 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 197 (by norm_num) _ _ D0m1.ok_197
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 197 (by norm_num) _ _ Data4.ok_197

/-- (C1) for the 14 classes proved directly -/
theorem rep_C1U : C1U n W m 67 ∧ C1U n W m 168 ∧ C1U n W m 186 ∧ C1U n W m 197 ∧ C1U n W m 344 ∧ C1U n W m 348 ∧ C1U n W m 404 ∧ C1U n W m 458 ∧ C1U n W m 475 ∧ C1U n W m 870 ∧ C1U n W m 906 ∧ C1U n W m 1439 ∧ C1U n W m 1473 ∧ C1U n W m 1508 := by
  exact ⟨C1U_of_uM n hn m W hW 67 (by norm_num) _ mc67_ok,
    C1U_of_uM n hn m W hW 168 (by norm_num) _ mc168_ok,
    vx186 n hn m W hW,
    vx197 n hn m W hW,
    C1U_of_uLow n hn m W hW 344 (by norm_num) low344_ok,
    C1U_of_uLow n hn m W hW 348 (by norm_num) low348_ok,
    C1U_of_uM n hn m W hW 404 (by norm_num) _ mc404_ok,
    C1U_of_uM2 n hn m W hW 458 (by norm_num) _ mc458_ok,
    C1U_of_uM n hn m W hW 475 (by norm_num) _ mc475_ok,
    EL.UBase.C1U_870 n hn m W hW,
    C1U_of_uM n hn m W hW 906 (by norm_num) _ mc906_ok,
    EL.UBase.C1U_1439 n hn m W hW,
    C1U_of_uM n hn m W hW 1473 (by norm_num) _ mc1473_ok,
    C1U_of_uLow n hn m W hW 1508 (by norm_num) low1508_ok⟩

/-- **(C1) for the 28 base classes** (14 directly, 14 by the mirror symmetry) -/
theorem base_C1U : ∀ v ∈ UConeData.baseIds, C1U n W m v := by
  have h := rep_C1U n hn m W hW
  obtain ⟨h67, h168, h186, h197, h344, h348, h404, h458, h475, h870, h906, h1439, h1473, h1508⟩ := h
  intro v hv
  simp only [UConeData.baseIds, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h67
  · exact EL.UMirror.C1U_mirror n W m 67 91 mir91 h67
  · exact h168
  · exact h186
  · exact h197
  · exact EL.UMirror.C1U_mirror n W m 186 301 mir301 h186
  · exact EL.UMirror.C1U_mirror n W m 197 303 mir303 h197
  · exact EL.UMirror.C1U_mirror n W m 168 312 mir312 h168
  · exact h344
  · exact h348
  · exact h404
  · exact h458
  · exact h475
  · exact EL.UMirror.C1U_mirror n W m 404 509 mir509 h404
  · exact EL.UMirror.C1U_mirror n W m 348 553 mir553 h348
  · exact EL.UMirror.C1U_mirror n W m 344 560 mir560 h344
  · exact EL.UMirror.C1U_mirror n W m 458 632 mir632 h458
  · exact EL.UMirror.C1U_mirror n W m 475 642 mir642 h475
  · exact h870
  · exact h906
  · exact EL.UMirror.C1U_mirror n W m 906 1215 mir1215 h906
  · exact h1439
  · exact h1473
  · exact h1508
  · exact EL.UMirror.C1U_mirror n W m 1439 1580 mir1580 h1439
  · exact EL.UMirror.C1U_mirror n W m 870 1631 mir1631 h870
  · exact EL.UMirror.C1U_mirror n W m 1473 1696 mir1696 h1473
  · exact EL.UMirror.C1U_mirror n W m 1508 1705 mir1705 h1508

/-- **the U obligation of S88 by the cone reduction**: every U class outside the first family satisfies (C1) on every
actual path with W ≥ W* -/
theorem hU_cone : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  hU_of_base n hn m W hW (base_C1U n hn m W hW)

omit hn hW in
theorem hU_cone_nat (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u :=
  hU_cone _ (fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t) m W hW

end EL.UConeBase
