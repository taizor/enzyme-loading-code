/-
  Phase 12 (vertex classes): the class theorem.
  * `key_bound`: a certified vertex entry gives h_{m+1}(d) ≤ s_f on its key (m ≥ 1).
  * `hT_le_of_case`: a Phase 11 multiplier certificate (`EL.ULowM.caseTG`) gives the same on its key.
  * `C1U_of_vx`: a class all of whose 16 keys are covered by one of the two satisfies C1U for m ≥ 1.
-/
import EnzymeLoadingLean.VxSem5

namespace EL.Vx
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow
  EL.ULowDom EL.ULowM EL.Chain

/-- **h_{m+1}(d) ≤ s_f on a key certified by a vertex entry** -/
theorem key_bound (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
    (g1 g2 big : Bool) (es : List Entry)
    (hE : entryOK sf s1p s2p (decide (Odd (m + 1)), g1, g2, big) es = true)
    (hg1 : g1 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p))
    (hg2 : g2 = decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p))
    (hbig : big = decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|)) :
    hT n (m + 1) (-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p, -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p) ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
  obtain ⟨hne, -, -⟩ := entry_parts n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
  set d1 := -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p
  set d2 := -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p
  have hd : (d1, d2) = (sgnR g1 |d1|, sgnR g2 |d2|) := by
    rw [hg1, hg2]; exact Prod.ext (dir_sgn d1) (dir_sgn d2)
  have hopp : Opp (d1, d2) := by
    unfold Opp; simp only
    by_cases h1 : 0 ≤ d1 <;> by_cases h2 : 0 ≤ d2
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
    · nlinarith [not_le.1 h2]
    · nlinarith [not_le.1 h1]
    · exact absurd (by rw [hg1, hg2]; simp [h1, h2]) hne
  have hc := chain_le n hn (m + 1) (d1, d2) hopp
  obtain ⟨τ, hτ, hB⟩ := chain_stop n hn (m + 1) (d1, d2)
  refine le_trans hc (le_trans hB ?_)
  rw [hd]
  rcases Nat.lt_or_eq_of_le hτ with hlt | rfl
  · rcases Nat.eq_zero_or_pos τ with rfl | hpos
    · exact stop0 n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig
    · exact stopTau n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig τ hpos (by omega)
  · rw [Cst_self, if_neg (by omega), Nat.add_sub_cancel]
    exact stopL2 n hn m hm1 W hW sf s1p s2p hf h1p h2p g1 g2 big es hE hg1 hg2 hbig

/-- **h_{m+1}(d) ≤ s_f on a key certified by a Phase 11 multiplier certificate** (any m) -/
theorem hT_le_of_case (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (sf s1p s2p : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p) (D : Nat)
    (cert : List (List Nat × Poly))
    (h : certOK (caseTG sf s1p s2p (decide (Odd (m + 1)), decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p),
        decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p),
        decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))).1
      (caseTG sf s1p s2p (decide (Odd (m + 1)), decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p),
        decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p),
        decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))).2
      D cert = true) :
    hT n (m + 1) (-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p, -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p) ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf := by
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
  set u1 := kEval (tv b c W) s1p; set u2 := kEval (tv b c W) s2p
  set f := kEval (tv b c W) sf
  have ef : Poly.eval Y (toM sf) = f := toM_sound b c P X W _ hf
  have e1 : Poly.eval Y (toM s1p) = u1 := toM_sound b c P X W _ h1p
  have e2 : Poly.eval Y (toM s2p) = u2 := toM_sound b c P X W _ h2p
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
  have hpe := pbP_eval Y (neg (toM s1p)) (neg (toM s2p)) par s1 s2 big
  rw [eval_neg, eval_neg, e1, e2, eX, eZ, eP] at hpe
  have hgs : ∀ g ∈ (caseTG sf s1p s2p (par, s1, s2, big)).2, 0 ≤ Poly.eval Y g := by
    intro g hgm
    simp only [caseTG, List.mem_append] at hgm
    rcases hgm with hgm | hgm
    · have hm' : Poly.eval Y g ∈ (pbP (neg (toM s1p)) (neg (toM s2p)) par s1 s2 big).2.map (Poly.eval Y) :=
        List.mem_map.2 ⟨g, hgm, rfl⟩
      rw [hpe.2] at hm'
      exact hc _ hm'
    · exact extras_nonneg n hn m W hW g hgm
  have hp := certOK_sound Y hy0 _ _ hgs D cert h
  simp only [caseTG, eval_sub, ef, hpe.1] at hp
  have hpb := piece_bound n hn (m + 1) d1 d2 s1 s2 big hc
  rw [hZe] at hpb
  linarith

/-! ### the class test -/

def upOf (u : Nat) : List (Int × Nat) × List (Int × Nat) × List (Int × Nat) :=
  let q := gd TailData.uRepC u 0
  ((ct q).getD 0 [], (ct q).getD 1 [], (ct q).getD 2 [])

abbrev MCert := Nat × Nat × List (List Nat × Poly)
abbrev VEntry := (Bool × Bool × Bool × Bool) × List Entry

/-- one key: a Phase 11 certificate (key index, D, multipliers) or a vertex entry -/
def keyOK (u : Nat) (mp : List MCert) (vx : List VEntry) (key : Bool × Bool × Bool × Bool) : Bool :=
  let p := upOf u
  mp.any (fun e => caseList.getD e.1 (false, false, false, false) == key &&
      certOK (caseTG p.1 p.2.1 p.2.2 key).1 (caseTG p.1 p.2.1 p.2.2 key).2 e.2.1 e.2.2) ||
    vx.any (fun v => v.1 == key && entryOK p.1 p.2.1 p.2.2 key v.2)

/-- every key -/
def vclsOK (u : Nat) (mp : List MCert) (vx : List VEntry) : Bool := caseList.all (keyOK u mp vx)

theorem vclsOK_of (u : Nat) (mp : List MCert) (vx : List VEntry)
    (h : ∀ k < 16, keyOK u mp vx (caseList.getD k (false, false, false, false)) = true) : vclsOK u mp vx = true := by
  unfold vclsOK; rw [List.all_eq_true]; intro key hkey
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hkey
  have := h k (by simpa [caseList] using hk)
  rwa [List.getD_eq_getElem _ _ hk] at this

theorem keyOK_of_vx (u : Nat) (mp : List MCert) (vx : List VEntry) (v : VEntry) (hv : v ∈ vx)
    (hne : v.1.2.1 ≠ v.1.2.2.1) (hcov : coverOK v.1 v.2 = true)
    (hall : v.2.all (fun e => itemOK (upOf u).1 (upOf u).2.1 (upOf u).2.2 v.1 e.1 e.2.1 e.2.2) = true) :
    keyOK u mp vx v.1 = true := by
  unfold keyOK
  rw [Bool.or_eq_true]; right
  rw [List.any_eq_true]
  refine ⟨v, hv, ?_⟩
  simp only [beq_self_eq_true, Bool.true_and, entryOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hne, hcov⟩, hall⟩

/-- **C1U for a vertex class** on every actual path with W ≥ W* and m ≥ 1 -/
theorem C1U_of_vx (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (hm1 : 1 ≤ m) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (u : Nat) (hu : u < 1716) (mp : List MCert) (vx : List VEntry) (h : vclsOK u mp vx = true) : C1U n W m u := by
  intro y hy
  have hq : gd TailData.uRepC u 0 < 2907 := by
    have := List.all_eq_true.1 urep_lt u (List.mem_range.2 hu); simpa using this
  have hg := (ct_rep _ hq).2
  have hf := hg 0 (by norm_num); have h1p := hg 1 (by norm_num); have h2p := hg 2 (by norm_num)
  set sf := (ct (gd TailData.uRepC u 0)).getD 0 []
  set s1p := (ct (gd TailData.uRepC u 0)).getD 1 []
  set s2p := (ct (gd TailData.uRepC u 0)).getD 2 []
  set b := n (m + 2); set c := n (m + 3)
  set d1 := -kEval (tv b c W) s1p; set d2 := -kEval (tv b c W) s2p
  set key := (decide (Odd (m + 1)), decide (0 ≤ d1), decide (0 ≤ d2), decide (|d1| ≤ |d2|))
  have hk := List.all_eq_true.1 h key (mem_caseList _ _ _ _)
  simp only [keyOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  have hbound : hT n (m + 1) (d1, d2) ≤ kEval (tv b c W) sf := by
    rcases hk with ⟨e, -, hke, hc⟩ | ⟨v, -, hkv, hv⟩
    · exact hT_le_of_case n hn m W hW sf s1p s2p hf h1p h2p e.2.1 e.2.2 hc
    · exact key_bound n hn m hm1 W hW sf s1p s2p hf h1p h2p _ _ _ v.2 hv rfl rfl rfl
  have hle := le_h (Ht n (m + 1)) (Ht_ne n _) (d1, d2) y (by rw [← Horig_eq n W]; exact hy)
  unfold hT at hbound
  unfold ip at hle; simp only at hle
  simp only [d1, d2] at hle
  linarith

end EL.Vx
