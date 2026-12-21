/-
  Phase 18 (revised in Phase 19): (C1) for the 28 base classes of the cone reduction (`EL.UConeData.baseIds`) and the
  U obligation of S88 for every U class outside the first family (`hU_cone`).
  * 12 classes: exact multiplier certificates checked by `uclsM` (9 entries of the Phase 11 data, copied, and 3 new
    ones, Phase 19);
  * 2 classes: exact multiplier certificates on the extended region, checked by `uclsM2` (new, Phase 19);
  * 6 classes: the low-dimensional test `uclsOK` (Phase 10), checked directly;
  * 4 classes: batch certificates of 4 entries only (UBase4, Phase 19; before: the 44 certified U parts);
  * 4 classes: the chain certificates of Phase 13 (`C1U_of_vx`, `C1U_of_vx0`).
  This file no longer depends on the Phase 02 batch of 44 entries.
  With `hU_of_base` (UConeSound), this replaces the Phase 10-14 chain `remaining_hU14`.
-/
import EnzymeLoadingLean.UConeSound
import EnzymeLoadingLean.ULowM2
import EnzymeLoadingLean.UBase4
import EnzymeLoadingLean.VxCheck13
import EnzymeLoadingLean.VxCheck14
import EnzymeLoadingLean.VxCheck2
import EnzymeLoadingLean.VxCheck4
import EnzymeLoadingLean.VxD0m0
import EnzymeLoadingLean.VxD0m1
import EnzymeLoadingLean.VxD0m3
import EnzymeLoadingLean.VxD0m4

namespace EL.UConeBase
open EL EL.S88 EL.Path EL.S88Asm EL.ULow EL.ULowM EL.UCone EL.Vx EL.TailCov

def mc67 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc67_ok : uclsM 67 mc67 = true := by decide +kernel

def mc91 : List (Nat × List (List Nat × Poly)) := [(1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, []), (1, []), (1, [([3], [(1, []), (1, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc91_ok : uclsM 91 mc91 = true := by decide +kernel

def mc168 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1])])]), (4, [([1], [(1, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (4, [0,2])])]), (1, []), (12, [([3], [(27, []), (12, [0,0,0,0,1]), (12, [0,0,0,1]), (36, [0,0,1]), (40, [0,1]), (12, [0,1,0,1]), (36, [0,1,1]), (12, [1,0,1]), (24, [1,1]), (12, [1,1,0,1]), (36, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (4, [([2], [(2, [0,0,0,1]), (1, [0,1])])]), (6, [([1], [(12, [0,1]), (3, [0,1,0,1]), (9, [0,1,1]), (4, [0,2])])]), (1, []), (4, [([3], [(32, []), (4, [0,0,0,0,1]), (8, [0,0,0,1]), (16, [0,0,1]), (20, [0,1]), (4, [0,1,0,1]), (12, [0,1,1]), (21, [1]), (8, [1,0,0,1]), (12, [1,0,1]), (20, [1,1]), (4, [1,1,0,1]), (12, [1,1,1])])])]
theorem mc168_ok : uclsM 168 mc168 = true := by decide +kernel

def mc312 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (4, [([0], [(1, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (4, [0,2])])]), (2, [([2], [(1, [0,0,0,1])])]), (1, []), (1, []), (12, [([3], [(27, []), (12, [0,0,0,0,1]), (12, [0,0,0,1]), (36, [0,0,1]), (40, [0,1]), (12, [0,1,0,1]), (36, [0,1,1]), (12, [1,0,1]), (24, [1,1]), (12, [1,1,0,1]), (36, [1,1,1])])]), (1, []), (1, []), (1, []), (6, [([0], [(12, [0,1]), (3, [0,1,0,1]), (9, [0,1,1]), (4, [0,2])])]), (4, [([2], [(2, [0,0,0,1]), (1, [0,1])])]), (1, []), (1, []), (4, [([3], [(32, []), (4, [0,0,0,0,1]), (8, [0,0,0,1]), (16, [0,0,1]), (20, [0,1]), (4, [0,1,0,1]), (12, [0,1,1]), (21, [1]), (8, [1,0,0,1]), (12, [1,0,1]), (20, [1,1]), (4, [1,1,0,1]), (12, [1,1,1])])]), (1, [])]
theorem mc312_ok : uclsM 312 mc312 = true := by decide +kernel

def mc475 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1])])]), (2, [([1], [(3, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (3, [0,2])])]), (1, []), (1, [([1,3], [(1, [])])]), (1, []), (1, []), (1, []), (1, []), (2, [([2], [(1, [0,0,0,1]), (1, [0,1])])]), (1, [([1], [(5, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (1, [0,2])])]), (1, []), (1, [([3], [(1, [0,1])]), ([1,3], [(1, [])])])]
theorem mc475_ok : uclsM 475 mc475 = true := by decide +kernel

def mc642 : List (Nat × List (List Nat × Poly)) := [(1, []), (1, []), (2, [([0], [(3, [0,1]), (2, [0,1,0,1]), (6, [0,1,1]), (3, [0,2])])]), (2, [([2], [(1, [0,0,0,1])])]), (1, []), (1, []), (1, [([0,3], [(1, [])])]), (1, []), (1, []), (1, []), (1, [([0], [(5, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (1, [0,2])])]), (2, [([2], [(1, [0,0,0,1]), (1, [0,1])])]), (1, []), (1, []), (1, [([3], [(1, [0,1])]), ([0,3], [(1, [])])]), (1, [])]
theorem mc642_ok : uclsM 642 mc642 = true := by decide +kernel

def mc906 : List (Nat × List (List Nat × Poly)) := [(12, [([3], [(2, []), (30, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (30, [1,1]), (1, [1,1,0,1]), (3, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (30, [1,1]), (11, [1,1,0,1]), (33, [1,1,1])])]), (1, []), (1, []), (1, []), (6, [([0], [(13, [0,1])]), ([3], [(7, [0,1])])]), (1, [([2], [(1, [])])]), (1, []), (1, []), (1, [([3], [(2, [0,1]), (2, [1,1])])]), (1, []), (1, []), (1, []), (6, [([0], [(7, [0,1])]), ([3], [(6, [0,1])])]), (1, []), (1, []), (1, [])]
theorem mc906_ok : uclsM 906 mc906 = true := by decide +kernel

def mc1215 : List (Nat × List (List Nat × Poly)) := [(1, []), (12, [([3], [(2, []), (30, [0,1]), (1, [0,1,0,1]), (3, [0,1,1]), (30, [1,1]), (1, [1,1,0,1]), (3, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (30, [1,1]), (11, [1,1,0,1]), (33, [1,1,1])])]), (1, [([2], [(1, [])])]), (6, [([1], [(13, [0,1])]), ([3], [(7, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [([3], [(2, [0,1]), (2, [1,1])])]), (1, []), (6, [([1], [(7, [0,1])]), ([3], [(6, [0,1])])]), (1, []), (1, []), (1, []), (1, [])]
theorem mc1215_ok : uclsM 1215 mc1215 = true := by decide +kernel

def mc1696 : List (Nat × List (List Nat × Poly)) := [(12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (1, []), (1, []), (12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc1696_ok : uclsM 1696 mc1696 = true := by decide +kernel

def mc404 : List (Nat × List (List Nat × Poly)) := [(1, []), (144, [([1], [(36, []), (3, [0,0,1]), (960, [0,1]), (144, [0,1,0,1]), (432, [0,1,1]), (40, [0,2]), (180, [1,1])])]), (10, [([2], [(4, []), (5, [0,0,0,1]), (2, [0,1])])]), (108, [([3], [(1278, []), (108, [0,0,0,0,1]), (219, [0,0,0,1]), (657, [0,0,1]), (540, [0,1]), (108, [0,1,0,1]), (324, [0,1,1]), (1029, [1]), (134, [1,0,0,1]), (546, [1,0,1]), (540, [1,1]), (108, [1,1,0,1]), (324, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (12, [([1], [(40, [0,1]), (12, [0,1,0,1]), (37, [0,1,1]), (8, [0,2])])]), (2, [([2], [(1, [0,0,0,1])])]), (1, [([1,3], [(1, [])])]), (1, []), (1, []), (1, []), (1, [])]
theorem mc404_ok : uclsM 404 mc404 = true := by decide +kernel

def mc509 : List (Nat × List (List Nat × Poly)) := [(144, [([0], [(36, []), (3, [0,0,1]), (960, [0,1]), (144, [0,1,0,1]), (432, [0,1,1]), (40, [0,2]), (180, [1,1])])]), (1, []), (1, []), (1, []), (108, [([3], [(1278, []), (108, [0,0,0,0,1]), (219, [0,0,0,1]), (657, [0,0,1]), (540, [0,1]), (108, [0,1,0,1]), (324, [0,1,1]), (1029, [1]), (134, [1,0,0,1]), (546, [1,0,1]), (540, [1,1]), (108, [1,1,0,1]), (324, [1,1,1])])]), (10, [([2], [(4, []), (5, [0,0,0,1]), (2, [0,1])])]), (1, []), (1, []), (12, [([0], [(40, [0,1]), (12, [0,1,0,1]), (37, [0,1,1]), (8, [0,2])])]), (1, []), (1, []), (1, []), (1, [([0,3], [(1, [])])]), (2, [([2], [(1, [0,0,0,1])])]), (1, []), (1, [])]
theorem mc509_ok : uclsM 509 mc509 = true := by decide +kernel

def mc1473 : List (Nat × List (List Nat × Poly)) := [(1, []), (12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (12, [([3], [(3, []), (21, [0,1]), (32, [1]), (3, [1,1,0,1]), (8, [1,1,1])]), ([4], [(12, [0,0,0,0,1]), (39, [0,1]), (4, [1]), (60, [1,1]), (9, [1,1,0,1]), (28, [1,1,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
theorem mc1473_ok : uclsM 1473 mc1473 = true := by decide +kernel

def mc458 : List (Nat × List (List Nat × Poly)) := [(1, []), (2, [([1], [(5, []), (3, [0,1])])]), (2, [([2], [(1, [])])]), (12, [([3], [(4, [0,0,0,1]), (12, [0,1])]), ([5], [(39, []), (18, [0,1])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [([3], [(2, []), (1, [0,0,1])]), ([4], [(3, []), (1, [0,0,1])])]), (1, []), (1, []), (1, []), (1, [])]
theorem mc458_ok : uclsM2 458 mc458 = true := by decide +kernel

def mc632 : List (Nat × List (List Nat × Poly)) := [(2, [([0], [(5, []), (3, [0,1])])]), (1, []), (1, []), (1, []), (12, [([3], [(4, [0,0,0,1]), (12, [0,1])]), ([5], [(39, []), (18, [0,1])])]), (2, [([2], [(1, [])])]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [([3], [(2, []), (1, [0,0,1])]), ([4], [(3, []), (1, [0,0,1])])]), (1, []), (1, []), (1, [])]
theorem mc632_ok : uclsM2 632 mc632 = true := by decide +kernel

theorem low344_ok : uclsOK 344 = true := by decide +kernel
theorem low348_ok : uclsOK 348 = true := by decide +kernel
theorem low553_ok : uclsOK 553 = true := by decide +kernel
theorem low560_ok : uclsOK 560 = true := by decide +kernel
theorem low1508_ok : uclsOK 1508 = true := by decide +kernel
theorem low1705_ok : uclsOK 1705 = true := by decide +kernel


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

theorem vx301 : C1U n W m 301 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 301 (by norm_num) _ _ D0m3.ok_301
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 301 (by norm_num) _ _ Data13.ok_301

theorem vx303 : C1U n W m 303 := by
  rcases m with _ | m
  · exact C1U_of_vx0 n hn W hW 303 (by norm_num) _ _ D0m4.ok_303
  · exact C1U_of_vx n hn (m + 1) (by omega) W hW 303 (by norm_num) _ _ Data14.ok_303

/-- **(C1) for the 28 base classes** -/
theorem base_C1U : ∀ v ∈ UConeData.baseIds, C1U n W m v := by
  intro v hv
  simp only [UConeData.baseIds, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C1U_of_uM n hn m W hW 67 (by norm_num) _ mc67_ok
  · exact C1U_of_uM n hn m W hW 91 (by norm_num) _ mc91_ok
  · exact C1U_of_uM n hn m W hW 168 (by norm_num) _ mc168_ok
  · exact vx186 n hn m W hW
  · exact vx197 n hn m W hW
  · exact vx301 n hn m W hW
  · exact vx303 n hn m W hW
  · exact C1U_of_uM n hn m W hW 312 (by norm_num) _ mc312_ok
  · exact C1U_of_uLow n hn m W hW 344 (by norm_num) low344_ok
  · exact C1U_of_uLow n hn m W hW 348 (by norm_num) low348_ok
  · exact C1U_of_uM n hn m W hW 404 (by norm_num) _ mc404_ok
  · exact C1U_of_uM2 n hn m W hW 458 (by norm_num) _ mc458_ok
  · exact C1U_of_uM n hn m W hW 475 (by norm_num) _ mc475_ok
  · exact C1U_of_uM n hn m W hW 509 (by norm_num) _ mc509_ok
  · exact C1U_of_uLow n hn m W hW 553 (by norm_num) low553_ok
  · exact C1U_of_uLow n hn m W hW 560 (by norm_num) low560_ok
  · exact C1U_of_uM2 n hn m W hW 632 (by norm_num) _ mc632_ok
  · exact C1U_of_uM n hn m W hW 642 (by norm_num) _ mc642_ok
  · exact EL.UBase4.C1U_870 n hn m W hW
  · exact C1U_of_uM n hn m W hW 906 (by norm_num) _ mc906_ok
  · exact C1U_of_uM n hn m W hW 1215 (by norm_num) _ mc1215_ok
  · exact EL.UBase4.C1U_1439 n hn m W hW
  · exact C1U_of_uM n hn m W hW 1473 (by norm_num) _ mc1473_ok
  · exact C1U_of_uLow n hn m W hW 1508 (by norm_num) low1508_ok
  · exact EL.UBase4.C1U_1580 n hn m W hW
  · exact EL.UBase4.C1U_1631 n hn m W hW
  · exact C1U_of_uM n hn m W hW 1696 (by norm_num) _ mc1696_ok
  · exact C1U_of_uLow n hn m W hW 1705 (by norm_num) low1705_ok

/-- **the U obligation of S88 by the cone reduction**: every U class outside the first family satisfies (C1) on every
actual path with W ≥ W* -/
theorem hU_cone : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  hU_of_base n hn m W hW (base_C1U n hn m W hW)

omit hn hW in
theorem hU_cone_nat (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ) (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u :=
  hU_cone _ (fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t) m W hW

end EL.UConeBase
