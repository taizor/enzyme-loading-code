/-
  Phase 09 (A5): the 44 certified U parts (U001 among them) in the 1,716 U classes, and their U terms.

  * `align44`: for each of the 44 entries, the generator pair of `EL.Tails.tailHints` is the pair (r, e) of the 4,752
    (riseL, lastL indices), its tail is nonzero, and its U class is the stored one; the 44 U classes are distinct
    (kernel).  Hints (r, e, u) untrusted.
  * `tailAt_eval`: the Poly tail of `EL.Tails` evaluates to the real tail (`realTail`) at (b, c, W).
  * `entry_U_vals`: the U part of an entry (polynomials in a, b, c, W) and the U part of its U class (packed
    polynomials in b, c, W) agree at every (b, c, W) (BATCH44-U-ALIGNMENT).
  * `formsW_eval`, `uOf_eval`: the region expressions of Phases 02-06 evaluated at the region point of an actual path
    are the U part at (n_{L-2}, n_{L-1}, n_L, W) (both parities).
  * `C1U_44`: on every actual path with W ≥ W* (T = m + 4 ≥ 4), the U class of each entry satisfies (C1) against every
    U ratio of `Horig` at the cut: s_f + s₁ y₁ + s₂ y₂ ≥ s_f - h(-s_U) ≥ 0 (BATCH44-U-CONTRIBUTION); with S82 this
    is the nonnegativity of the U term of every word of the class whose tail has one of these U parts.
  Phase 19: the generic evaluation lemmas (`tailAt_eval`, `args_eval`, ...) and `ok44` moved to UAlign (same names),
  which does not depend on the Phase 02 batch.
-/
import EnzymeLoadingLean.S82
import EnzymeLoadingLean.Level3a
import EnzymeLoadingLean.TailsBatch
import EnzymeLoadingLean.UAlign


namespace EL.U44
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.Tails EL.Cone EL.Path EL.Support EL.S82

/-! ### the 44 in the U classes -/

/-- (r, e, U class) of the 44 entries (hint, untrusted) -/
def hint44 : List ((Nat × Nat) × Nat) := [((21, 2), 215), ((62, 18), 607), ((74, 23), 746), ((87, 11), 983),
  ((127, 11), 1564), ((12, 26), 142), ((26, 20), 278), ((112, 4), 1447), ((129, 21), 1584), ((36, 9), 346),
  ((4, 9), 65), ((114, 12), 1474), ((58, 25), 600), ((96, 26), 1123), ((28, 19), 291), ((20, 4), 204), ((24, 17), 259),
  ((22, 7), 231), ((30, 21), 305), ((22, 2), 228), ((26, 21), 279), ((26, 17), 275), ((19, 7), 192), ((65, 18), 633),
  ((44, 12), 459), ((23, 2), 241), ((28, 17), 289), ((48, 17), 508), ((40, 2), 396), ((44, 8), 455), ((39, 0), 382),
  ((45, 0), 463), ((58, 10), 591), ((93, 12), 1074), ((42, 12), 433), ((129, 18), 1581), ((133, 18), 1632),
  ((82, 12), 871), ((111, 12), 1440), ((48, 19), 510), ((40, 13), 405), ((38, 3), 371), ((89, 24), 1019),
  ((65, 24), 638)]

theorem align44 : hint44.length = 44 ∧ (tailHints.zip hint44).all ok44 = true ∧ (hint44.map (·.2)).Nodup := by
  refine ⟨by decide, by decide +kernel, by decide⟩

/-- **BATCH44-U-ALIGNMENT**: the U part of each entry equals the U part of its U class at every (b, c, W) -/
theorem entry_U_vals (k : Nat) (hk : k < 44) (a b c W : ℝ) :
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.sf =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 0 []) ∧
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.s1 =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 1 []) ∧
    Poly.eval (v4 a b c W) (EL.S88.Batch.allEntries.getD k default).d.s2 =
      kEval (tv b c W) ((ct (gd TailData.uRepC ((hint44.getD k default).2 - 1) 0)).getD 2 []) := by
  obtain ⟨hl, hc, -⟩ := align44
  obtain ⟨hl0, hc0⟩ := batch44_check
  have hlen : EL.S88.Batch.allEntries.length = 44 := by rw [EL.S88.Batch.coverage_length]
  have hth : tailHints.length = 44 := hl0
  have hm1 : (EL.S88.Batch.allEntries.getD k default, tailHints.getD k default) ∈ EL.S88.Batch.allEntries.zip tailHints := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have hm2 : (tailHints.getD k default, hint44.getD k default) ∈ tailHints.zip hint44 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have h1 := List.all_eq_true.1 hc0 _ hm1
  have h2 := List.all_eq_true.1 hc _ hm2
  simp only [ok44, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨hr, he⟩, hri⟩, hle⟩, hpc⟩, hu⟩, hu0⟩ := h2
  obtain ⟨-, -, hv⟩ := uMatch_sound _ _ _ h1
  obtain ⟨e1, e2, e3⟩ := hv (v4 a b c W)
  have hk' : pc (hint44.getD k default).1.1 (hint44.getD k default).1.2 - 1 < 2907 := by
    have := (tail_of_class _ _ hr he hpc).1; omega
  have hum := (u_more _ hk' (by rw [hu]; exact hu0)).1
  rw [hu] at hum
  have tv1 := tail_vals _ _ hr he hpc b c W 0 (by norm_num)
  have tv2 := tail_vals _ _ hr he hpc b c W 1 (by norm_num)
  have tv3 := tail_vals _ _ hr he hpc b c W 2 (by norm_num)
  rw [hri, hle] at tv1 tv2 tv3
  have ev1 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 1
  have ev2 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 2
  have ev3 := tailAt_eval (v4 a b c W) (tailHints.getD k default).1 (tailHints.getD k default).2 3
  simp only [v4, show (1 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 0 from by norm_num,
    show (2 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num, show (3 : ℕ) ≠ 2 from by norm_num,
    if_false, if_true] at ev1 ev2 ev3
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; simp only [uPart]; rw [ev1, tv1, hum 0 (by norm_num)]
  · rw [← e2]; simp only [uPart]; rw [ev2, tv2, hum 1 (by norm_num)]
  · rw [← e3]; simp only [uPart]; rw [ev3, tv3, hum 2 (by norm_num)]

/-- **BATCH44-U-CONTRIBUTION**: on every actual path with W ≥ W*, the U class of each of the 44 entries satisfies (C1)
against every U ratio of `Horig` at the cut L - 2 = m + 1, at (b, c) = (n_{m+2}, n_{m+3}). -/
theorem C1U_44 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (k : Nat) (hk : k < 44)
    (y : EL.Support.Row) (hy : y ∈ Horig n W (m + 1)) :
    let cls := gd TailData.uRepC ((hint44.getD k default).2 - 1) 0
    let b := n (m + 2)
    let c := n (m + 3)
    0 ≤ kEval (tv b c W) ((ct cls).getD 0 []) + y.1 * kEval (tv b c W) ((ct cls).getD 1 []) +
      y.2 * kEval (tv b c W) ((ct cls).getD 2 []) := by
  intro cls b c
  have hlen : EL.S88.Batch.allEntries.length = 44 := EL.S88.Batch.coverage_length
  have hmem : EL.S88.Batch.allEntries.getD k default ∈ EL.S88.Batch.allEntries := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hC := EL.S64.batch44_level3a n hn m W hW _ hmem
  simp only [EL.S88.uOf, substP_eval, args_eval] at hC
  obtain ⟨e1, e2, e3⟩ := entry_U_vals k hk (n (m + 1)) b c W
  rw [e1, e2, e3] at hC
  have hle := le_h (Horig n W (m + 1)) (by rw [Horig_eq]; exact EL.S64.Ht_ne n _) (-kEval (tv b c W) ((ct cls).getD 1 []),
    -kEval (tv b c W) ((ct cls).getD 2 [])) y hy
  unfold EL.S64.hO at hC
  unfold ip at hle
  simp only at hle
  linarith

end EL.U44
