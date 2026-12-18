/-
  Phase 11 (continued): the multiplier certifier with the extended constraint list
    extras2 par = extras par ++ [b0 form, bL2 form]   (`EL.ULowDom.b0_even`, `b0_odd`, `bL2_cut`).
  Same region, pieces and sign convention as `EL.ULowM` (`certOK`, `certOK_sound`); `C1U_of_uM2` is `C1U_of_uM` with
  the longer list.  The certificates of Phase 11 for `uclsM` are not affected.
-/
import EnzymeLoadingLean.ULowM
import EnzymeLoadingLean.ULowDom2

namespace EL.ULowM
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow
  EL.ULowDom

def more (par : Bool) : List Poly :=
  [sub (Poly.mul (pc_ 2) (merge mW one))
    (if par then merge (merge (Poly.mul (pc_ 2) (Poly.mul (Poly.mul (merge mB one) (merge mC one)) mZ))
        (Poly.mul (merge mB one) (sub (Poly.mul (pc_ 2) mX) mP))) (Poly.mul (pc_ 2) (Poly.mul mB (merge mC one)))
     else merge (merge (Poly.mul (Poly.mul (merge mB one) (merge mC one)) (sub (Poly.mul (pc_ 2) mX) mP))
        (Poly.mul (pc_ 2) (Poly.mul (merge mB one) mZ))) (Poly.mul (pc_ 2) (Poly.mul mB (merge mC one)))),
   sub (Poly.mul (pc_ 2) (merge mW one))
    (merge (Poly.mul (Poly.mul (merge mB one) (merge mC (pc_ 2))) mP) (Poly.mul (pc_ 2) (Poly.mul mB (merge mC one))))]

def extras2 (par : Bool) : List Poly := extras par ++ more par

theorem more_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ g ∈ more (decide (Odd (m + 1))),
      0 ≤ Poly.eval (yM (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W) g := by
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yM_vals (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W
  have hsum := XZ_sum n (m + 1)
  have hZ : ZT n (m + 1) = 2 * PiT n (m + 1) - 1 - XT n (m + 1) := by linarith
  have h2 := bL2_cut n hn m W hW
  intro g hg
  simp only [more, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases Nat.even_or_odd m with hm | hm
  · have hp : decide (Odd (m + 1)) = true := by simp [hm.add_one]
    rw [hp] at hg
    have h1 := b0_even n hn m W hW hm
    rw [hZ] at h1
    rcases hg with rfl | rfl
    · simp only [if_true, eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX, eZ, eP, eW]
      push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eP, eW]; push_cast; nlinarith
  · have hp : decide (Odd (m + 1)) = false := by simp [Nat.not_odd_iff_even.2 hm.add_one]
    rw [hp] at hg
    have h1 := b0_odd n hn m W hW hm
    rw [hZ] at h1
    rcases hg with rfl | rfl
    · simp only [Bool.false_eq_true, if_false, eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eX,
        eZ, eP, eW]
      push_cast; nlinarith
    · simp only [eval_sub, Poly.eval_merge, Poly.eval_mul, eval_one, eval_pc, eB, eC, eP, eW]; push_cast; nlinarith

def caseTG2 (sf s1 s2 : KPoly) (key : Bool × Bool × Bool × Bool) : Poly × List Poly :=
  ((caseTG sf s1 s2 key).1, (caseTG sf s1 s2 key).2 ++ more key.1)

def uMOK2 (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  cs.length == 16 && (caseList.zip cs).all (fun q => certOK (caseTG2 sf s1 s2 q.1).1 (caseTG2 sf s1 s2 q.1).2 q.2.1 q.2.2)

def uclsM2 (u : Nat) (cs : List (Nat × List (List Nat × Poly))) : Bool :=
  let q := gd TailData.uRepC u 0
  uMOK2 ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) cs

theorem uMOK2_case (sf s1 s2 : KPoly) (cs : List (Nat × List (List Nat × Poly))) (h : uMOK2 sf s1 s2 cs = true)
    (key : Bool × Bool × Bool × Bool) (hk : key ∈ caseList) :
    ∃ D cert, certOK (caseTG2 sf s1 s2 key).1 (caseTG2 sf s1 s2 key).2 D cert = true := by
  simp only [uMOK2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have hi' : i < cs.length := by rw [hl]; simpa [caseList] using hi
  have hz : (caseList.zip cs)[i]'(by simp [hi, hi']) ∈ caseList.zip cs := List.getElem_mem _
  have := ha _ hz
  simp only [List.getElem_zip] at this
  exact ⟨_, _, this⟩

/-- **C1U-MULTIPLIER-CONNECTION** with the extended constraints -/
theorem C1U_of_uM2 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (hu : u < 1716) (cs : List (Nat × List (List Nat × Poly))) (h : uclsM2 u cs = true) : C1U n W m u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  set q := gd TailData.uRepC u 0
  set b := n (m + 2); set c := n (m + 3)
  set X := XT n (m + 1); set P := PiT n (m + 1)
  have hsum := XZ_sum n (m + 1)
  have hZe : ZT n (m + 1) = 2 * P - 1 - X := by linarith
  have hXq := Xq_one n hn (m + 1) (by omega)
  have hZh := Zhalf n hn (m + 1)
  rw [hZe] at hZh
  have hy0 := yM_nonneg b c P X W (hn _) (hn _) hXq (by linarith) (W_link n hn m W hW)
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yM_vals b c P X W
  set Y := yM b c P X W
  set u1 := kEval (tv b c W) ((ct q).getD 1 []); set u2 := kEval (tv b c W) ((ct q).getD 2 [])
  set f := kEval (tv b c W) ((ct q).getD 0 [])
  have ef : Poly.eval Y (toM ((ct q).getD 0 [])) = f := toM_sound b c P X W _ (hg 0 (by norm_num))
  have e1 : Poly.eval Y (toM ((ct q).getD 1 [])) = u1 := toM_sound b c P X W _ (hg 1 (by norm_num))
  have e2 : Poly.eval Y (toM ((ct q).getD 2 [])) = u2 := toM_sound b c P X W _ (hg 2 (by norm_num))
  set d1 := -u1; set d2 := -u2
  set s1 := decide (0 ≤ d1); set s2 := decide (0 ≤ d2); set big := decide (|d1| ≤ |d2|)
  set par := decide (Odd (m + 1))
  have ea1 : (if s1 then d1 else -d1) = |d1| := by
    by_cases h' : 0 ≤ d1
    · simp [s1, h', abs_of_nonneg h']
    · simp [s1, h', abs_of_neg (not_le.1 h')]
  have ea2 : (if s2 then d2 else -d2) = |d2| := by
    by_cases h' : 0 ≤ d2
    · simp [s2, h', abs_of_nonneg h']
    · simp [s2, h', abs_of_neg (not_le.1 h')]
  have hc : ∀ x ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ x := by
    simp only [pieceCons, ea1, ea2, List.mem_cons, List.mem_nil_iff, or_false]
    rintro x (rfl | rfl | rfl)
    · exact abs_nonneg _
    · exact abs_nonneg _
    · by_cases hb : |d1| ≤ |d2| <;> simp [big, hb] <;> linarith
  obtain ⟨D, cert, hcert⟩ := uMOK2_case _ _ _ cs h (par, s1, s2, big) (mem_caseList _ _ _ _)
  have hpe := pbP_eval Y (neg (toM ((ct q).getD 1 []))) (neg (toM ((ct q).getD 2 []))) par s1 s2 big
  rw [eval_neg, eval_neg, e1, e2, eX, eZ, eP] at hpe
  have hgs : ∀ g ∈ (caseTG2 ((ct q).getD 0 []) ((ct q).getD 1 []) ((ct q).getD 2 []) (par, s1, s2, big)).2,
      0 ≤ Poly.eval Y g := by
    intro g hgm
    simp only [caseTG2, caseTG, List.mem_append] at hgm
    rcases hgm with (hgm | hgm) | hgm
    · have hm' : Poly.eval Y g ∈ (pbP (neg (toM ((ct q).getD 1 []))) (neg (toM ((ct q).getD 2 []))) par s1 s2 big).2.map
          (Poly.eval Y) := List.mem_map.2 ⟨g, hgm, rfl⟩
      rw [hpe.2] at hm'
      exact hc _ hm'
    · exact extras_nonneg n hn m W hW g hgm
    · exact more_nonneg n hn m W hW g hgm
  have hp := certOK_sound Y hy0 _ _ hgs D cert hcert
  simp only [caseTG2, caseTG, eval_sub, ef, hpe.1] at hp
  have hpb := piece_bound n hn (m + 1) d1 d2 s1 s2 big hc
  rw [hZe] at hpb
  have hle := le_h (Ht n (m + 1)) (Ht_ne n _) (d1, d2) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hpb
  unfold ip at hle; simp only at hle
  simp only [d1, d2] at hle
  linarith

end EL.ULowM
