/-
  Phase 08 (C2, C3): semantics of the tail checks.

  * `tail_sem`: the packed tail component evaluates to the real tail
    Σ_{m at level 2} ev(R_i)(b, W)(x, m) · ev(E_j)(c, W)(m, final) (all terms of the rise and last letters have degree ≤ 7
    in (n, W), checked by `terms_ok`, so no product carries);
  * `fpP_sound`: the fingerprint is the value at (b, c, W) = (7, 13, 101);
  * `inj_of_sorted`: a strictly increasing order of fingerprints makes them pairwise different.
-/
import EnzymeLoadingLean.TailMisc

namespace EL.TailCov
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.Tails EL.LGen

/-! ### packed terms -/

noncomputable def tv (b c W : ℝ) (v : Nat) : ℝ := if v = 0 then b else if v = 1 then c else if v = 2 then W else 1

def S3 : List Nat := [0, 1, 2]

theorem dig3 (a0 a1 a2 : Nat) (h0 : a0 < 16) (h1 : a1 < 16) (h2 : a2 < 16) (v : Nat) :
    dig (a0 + 16 * a1 + 256 * a2) v = if v = 0 then a0 else if v = 1 then a1 else if v = 2 then a2 else 0 := by
  rcases v with _ | _ | _ | v
  · simp [dig_zero]; omega
  · simp [dig_succ, dig_zero]; omega
  · simp [dig_succ, dig_zero]; omega
  · simp only [dig_succ]
    have : (a0 + 16 * a1 + 256 * a2) / 16 / 16 / 16 = 0 := by omega
    rw [this, dig_zero_key]; simp

theorem good3 (a0 a1 a2 : Nat) (h : a0 + a1 + a2 ≤ 7) : Good S3 7 (a0 + 16 * a1 + 256 * a2) := by
  have hd := dig3 a0 a1 a2 (by omega) (by omega) (by omega)
  refine ⟨Nat.div_eq_of_lt (by unfold NV; norm_num; omega), ?_, fun v hv hS => ?_⟩
  · unfold tdeg NV; simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd]; simp; omega
  · rw [hd]; simp only [S3, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    rw [if_neg hS.1, if_neg hS.2.1, if_neg hS.2.2]

theorem keyEval_tv (b c W : ℝ) (d k : Nat) (hk : Good S3 d k) :
    keyEval (tv b c W) k = b ^ dig k 0 * c ^ dig k 1 * W ^ dig k 2 := by
  unfold keyEval NV
  rw [← Finset.prod_range_mul_prod_Ico _ (show 3 ≤ 14 by norm_num)]
  have : ∏ v ∈ Finset.Ico 3 14, tv b c W v ^ dig k v = 1 := by
    apply Finset.prod_eq_one; intro v hv; rw [Finset.mem_Ico] at hv
    rw [hk.2.2 v (by unfold NV; omega) (by simp [S3]; omega)]; simp
  rw [this, mul_one]; simp [Finset.prod_range_succ, tv]

/-- the degree bound of a stored term -/
def termOK (t : Nat) : Bool := let e := (decodeTerm t).2; e.getD 0 0 + e.getD 1 0 ≤ 7

theorem packTR_sound (b c W : ℝ) (t : Nat) (h : termOK t = true) :
    Good S3 7 (packTR t).2 ∧ (packTR t).1 * keyEval (tv b c W) (packTR t).2 = Poly.eval (xs b W) [decodeTerm t] := by
  simp only [termOK, decide_eq_true_eq] at h
  have hg := good3 ((decodeTerm t).2.getD 0 0) 0 ((decodeTerm t).2.getD 1 0) (by omega)
  have hd := dig3 ((decodeTerm t).2.getD 0 0) 0 ((decodeTerm t).2.getD 1 0) (by omega) (by omega) (by omega)
  simp only [mul_zero, add_zero] at hg hd
  refine ⟨hg, ?_⟩
  simp only [packTR, Poly.eval, add_zero]
  rw [keyEval_tv b c W 7 _ hg, hd, hd, hd, monoEval_xs]; simp

theorem packTE_sound (b c W : ℝ) (t : Nat) (h : termOK t = true) :
    Good S3 7 (packTE t).2 ∧ (packTE t).1 * keyEval (tv b c W) (packTE t).2 = Poly.eval (xs c W) [decodeTerm t] := by
  simp only [termOK, decide_eq_true_eq] at h
  have hg := good3 0 ((decodeTerm t).2.getD 0 0) ((decodeTerm t).2.getD 1 0) (by omega)
  have hd := dig3 0 ((decodeTerm t).2.getD 0 0) ((decodeTerm t).2.getD 1 0) (by omega) (by omega) (by omega)
  simp only [zero_add] at hg hd
  refine ⟨hg, ?_⟩
  simp only [packTE, Poly.eval, add_zero]
  rw [keyEval_tv b c W 7 _ hg, hd, hd, hd, monoEval_xs]; simp

theorem packP_sound (pk : Nat → Int × Nat) (y : Nat → ℝ) (z : Nat → ℝ) (l : List Nat)
    (h : ∀ t ∈ l, Good S3 7 (pk t).2 ∧ (pk t).1 * keyEval y (pk t).2 = Poly.eval z [decodeTerm t]) :
    PG S3 7 (packP pk l) ∧ kEval y (packP pk l) = Poly.eval z (decodeP l) := by
  induction l with
  | nil => exact ⟨fun u hu => by simp [packP] at hu, by simp [packP, kEval_nil, decodeP, Poly.eval]⟩
  | cons t l ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun t' h' => h t' (List.mem_cons_of_mem _ h'))
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    simp only [packP, List.foldr] at ih1 ih2 ⊢
    refine ⟨PG_kmerge S3 7 _ _ (fun u hu => by simp at hu; rw [hu]; exact h1) ih1, ?_⟩
    rw [kEval_kmerge, kEval_cons, kEval_nil, add_zero, h2, ih2]
    simp only [decodeP, List.map_cons, Poly.eval, add_zero]

/-- every term of the rise and last letters has degree ≤ 7 -/
def lettersOK : Bool :=
  riseL.all (fun i => (relR i).length == ((letterOf 1 i).filter (fun e => 1 ≤ e.1 && e.1 ≤ 9 && 10 ≤ e.2.1 && e.2.1 ≤ 18)).length &&
      (letterOf 1 i).all (fun e => e.2.2.all termOK)) &&
    lastL.all (fun j => (letterOf 2 j).all (fun e => e.2.2.all termOK))

theorem terms_ok : lettersOK = true := by decide +kernel

/-! ### the tail evaluates to the real tail -/

theorem getK_rel (pk : Nat → Int × Nat) (y z : Nat → ℝ) (P : Nat × Nat × List Nat → Bool) (x m : Nat)
    (hP : ∀ e : Nat × Nat × List Nat, e.1 = x → e.2.1 = m → P e = true) :
    ∀ L : Ent, (∀ e ∈ L, ∀ t ∈ e.2.2, Good S3 7 (pk t).2 ∧ (pk t).1 * keyEval y (pk t).2 = Poly.eval z [decodeTerm t]) →
      PG S3 7 (getK ((L.filter P).map (fun e => (e.1, e.2.1, packP pk e.2.2))) x m) ∧
      kEval y (getK ((L.filter P).map (fun e => (e.1, e.2.1, packP pk e.2.2))) x m) = Poly.eval z (entryP L x m)
  | [], _ => ⟨fun u hu => by simp [getK] at hu, by simp [getK, kEval_nil, entryP, Poly.eval]⟩
  | e :: L, h => by
    obtain ⟨ih1, ih2⟩ := getK_rel pk y z P x m hP L (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    have hp := packP_sound pk y z e.2.2 (h e List.mem_cons_self)
    rw [List.filter_cons]
    by_cases hk : (e.1 == x && e.2.1 == m) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [if_pos (hP e hk.1 hk.2)]
      simp only [List.map_cons, getK, List.foldr, entryP] at ih1 ih2 ⊢
      rw [if_pos (by simp [hk]), if_pos (by simp [hk])]
      exact ⟨PG_kmerge S3 7 _ _ hp.1 ih1, by rw [kEval_kmerge, hp.2, ih2, Poly.eval_append]⟩
    · have hk' : (e.1 == x && e.2.1 == m) = false := by simpa using hk
      split_ifs
      · simp only [List.map_cons, getK, List.foldr, entryP, hk', Bool.false_eq_true, ite_false] at ih1 ih2 ⊢
        exact ⟨ih1, ih2⟩
      · simp only [entryP, List.foldr, hk', Bool.false_eq_true, ite_false] at ih2 ⊢; exact ⟨ih1, ih2⟩

theorem mem_riseL_terms (i : Nat) (hi : i ∈ riseL) : ∀ e ∈ letterOf 1 i, ∀ t ∈ e.2.2, termOK t = true := by
  have h := terms_ok; unfold lettersOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  intro e he t ht; exact (h.1 i hi).2 e he t ht

theorem mem_lastL_terms (j : Nat) (hj : j ∈ lastL) : ∀ e ∈ letterOf 2 j, ∀ t ∈ e.2.2, termOK t = true := by
  have h := terms_ok; unfold lettersOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  intro e he t ht; exact h.2 j hj e he t ht

/-- the real tail component at the level-1 state x -/
noncomputable def realTail (i j x : Nat) (b c W : ℝ) : ℝ :=
  (lev2.map (fun m => ev (letterOf 1 i) b W x m * ev (letterOf 2 j) c W m 19)).sum

/-- **the packed tail evaluates to the real tail** (no product carries) -/
theorem tail_sem (i j x : Nat) (hi : i ∈ riseL) (hj : j ∈ lastL) (hx1 : 1 ≤ x) (hx9 : x ≤ 9) (b c W : ℝ) :
    PG S3 14 (tailAtK i j x) ∧ kEval (tv b c W) (tailAtK i j x) = realTail i j x b c W := by
  have hR : ∀ m ∈ lev2, PG S3 7 (getK (relR i) x m) ∧ kEval (tv b c W) (getK (relR i) x m) = ev (letterOf 1 i) b W x m := by
    intro m hm
    have hm' : 10 ≤ m ∧ m ≤ 18 := by simp [lev2] at hm; omega
    exact getK_rel packTR (tv b c W) (xs b W) _ x m (fun e h1 h2 => by simp [h1, h2]; omega) _
      (fun e he t ht => packTR_sound b c W t (mem_riseL_terms i hi e he t ht))
  have hE : ∀ m ∈ lev2, PG S3 7 (getK (colE j) m 19) ∧ kEval (tv b c W) (getK (colE j) m 19) = ev (letterOf 2 j) c W m 19 := by
    intro m hm
    have hm' : 10 ≤ m ∧ m ≤ 18 := by simp [lev2] at hm; omega
    exact getK_rel packTE (tv b c W) (xs c W) _ m 19 (fun e h1 h2 => by simp [h1, h2]; omega) _
      (fun e he t ht => packTE_sound b c W t (mem_lastL_terms j hj e he t ht))
  unfold tailAtK realTail
  generalize lev2 = ms at hR hE
  induction ms with
  | nil => exact ⟨fun u hu => by simp at hu, by simp [kEval_nil]⟩
  | cons m ms ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun m' h' => hR m' (List.mem_cons_of_mem _ h')) (fun m' h' => hE m' (List.mem_cons_of_mem _ h'))
    obtain ⟨r1, r2⟩ := hR m List.mem_cons_self
    obtain ⟨e1, e2⟩ := hE m List.mem_cons_self
    simp only [List.foldr, List.map_cons, List.sum_cons]
    refine ⟨PG_kmerge S3 14 _ _ (PG_kmul S3 7 7 _ _ r1 e1 (by norm_num)).1 ih1, ?_⟩
    rw [kEval_kmerge, kEval_kmul_of _ S3 7 7 _ _ r1 e1 (by norm_num), r2, e2, ih2]

/-! ### fingerprints -/

theorem fpP_sound (d : Nat) (p : KPoly) (hp : PG S3 d p) : ((fpP p : Int) : ℝ) = kEval (tv 7 13 101) p := by
  induction p with
  | nil => simp [fpP, kEval_nil]
  | cons t p ih =>
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    unfold fpP at ih' ⊢
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, kEval_cons]
    rw [ih', keyEval_tv 7 13 101 d t.2 (hp t List.mem_cons_self)]
    simp [fpKey]

theorem lexLt_irrefl : ∀ a : List Int, lexLt a a = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

theorem lexLt_trans : ∀ a b c : List Int, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], [], _, h, _ => by simp [lexLt] at h
  | [], _ :: _, [], _, h => by simp [lexLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | x :: xs, y :: ys, [], _, h => by simp [lexLt] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, lexLt_trans xs ys zs h1 h2⟩

theorem chainLt_pairwise : ∀ l : List (List Int), chainLt l = true → l.Pairwise (fun a b => lexLt a b = true)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp
  | a :: b :: l, h => by
    simp only [chainLt, Bool.and_eq_true] at h
    have ih := chainLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact lexLt_trans _ _ _ h.1 (List.rel_of_pairwise_cons ih hc)

/-- **the fingerprints of the classes are pairwise different** -/
theorem inj_of_sorted (fpC : List (List (List Nat))) (n : Nat) (ord : List Nat) (h : sortedOK fpC n ord = true)
    (i j : Nat) (hi : i < n) (hj : j < n) (he : decL (gd fpC i []) = decL (gd fpC j [])) : i = j := by
  simp only [sortedOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hlt⟩, hch⟩ := h
  have hpw := chainLt_pairwise _ hch
  rw [List.pairwise_map] at hpw
  set f : Nat → List Int := fun k => decL (gd fpC k [])
  have hne : ∀ a b (ha : a < ord.length) (hb : b < ord.length), a ≠ b → f ord[a] ≠ f ord[b] := by
    intro a b ha hb hab heq
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · have := List.pairwise_iff_getElem.1 hpw a b ha hb h1
      simp only [f] at heq; rw [heq, lexLt_irrefl] at this; exact Bool.false_ne_true this
    · have := List.pairwise_iff_getElem.1 hpw b a hb ha h1
      simp only [f] at heq; rw [heq, lexLt_irrefl] at this; exact Bool.false_ne_true this
  let g : Fin n → Fin n := fun a => ⟨ord[a.val]'(by rw [hlen]; exact a.2), hlt _ (List.getElem_mem _)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    simp only [g, Fin.mk.injEq] at hab
    by_contra h
    exact hne a b (by rw [hlen]; exact a.2) (by rw [hlen]; exact b.2) (fun e => h (Fin.ext e)) (by rw [hab])
  have hgs := Finite.injective_iff_surjective.1 hginj
  obtain ⟨a, ha⟩ := hgs ⟨i, hi⟩
  obtain ⟨b, hb⟩ := hgs ⟨j, hj⟩
  simp only [g, Fin.ext_iff] at ha hb
  by_contra hij
  have hab : a ≠ b := fun e => hij (by rw [← ha, ← hb, e])
  exact hne a b (by rw [hlen]; exact a.2) (by rw [hlen]; exact b.2) (fun e => hab (Fin.ext e))
    (by simp only [f]; rw [ha, hb]; exact he)

/-! ### collecting the chunks -/

theorem rowOK_all (r : Nat) (hr : r < 144) : rowOK r = true := by
  have : r / 8 < 18 := by omega
  interval_cases h : r / 8
  · exact List.all_eq_true.1 rows_0 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_1 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_2 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_3 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_4 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_5 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_6 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_7 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_8 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_9 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_10 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_11 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_12 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_13 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_14 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_15 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_16 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 rows_17 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem classOK_all (k : Nat) (hk : k < 2907) : classOK k = true := by
  have : k / 100 < 30 := by omega
  interval_cases h : k / 100
  · exact List.all_eq_true.1 classes_0 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_1 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_2 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_3 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_4 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_5 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_6 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_7 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_8 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_9 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_10 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_11 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_12 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_13 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_14 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_15 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_16 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_17 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_18 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_19 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_20 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_21 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_22 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_23 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_24 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_25 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_26 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_27 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_28 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 classes_29 k (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-! ### the tail classes -/

theorem riseL_mem (r : Nat) (hr : r < 144) : riseL.getD r 0 ∈ riseL := by
  rw [List.getD_eq_getElem _ _ (by rw [lens.1]; exact hr)]; exact List.getElem_mem _
theorem lastL_mem (e : Nat) (he : e < 33) : lastL.getD e 0 ∈ lastL := by
  rw [List.getD_eq_getElem _ _ (by rw [lens.2.1]; exact he)]; exact List.getElem_mem _

theorem tail9_getD (r e x : Nat) (hx : x < 9) : (tail9 r e).getD x [] = tailAtK (riseL.getD r 0) (lastL.getD e 0) (x + 1) := by
  unfold tail9; rw [List.getD_eq_getElem _ _ (by simpa using hx)]; simp

/-- the real tail of the pair (r, e), component x (0..8 = the level-1 states f, e1, e2, c, d1, d2, p, q1, q2) -/
noncomputable def rt (r e x : Nat) (b c W : ℝ) : ℝ := realTail (riseL.getD r 0) (lastL.getD e 0) (x + 1) b c W

theorem rt_eq (r e x : Nat) (hr : r < 144) (he : e < 33) (hx : x < 9) (b c W : ℝ) :
    rt r e x b c W = kEval (tv b c W) ((tail9 r e).getD x []) ∧ PG S3 14 ((tail9 r e).getD x []) := by
  rw [tail9_getD r e x hx]
  have := tail_sem _ _ (x + 1) (riseL_mem r hr) (lastL_mem e he) (by omega) (by omega) b c W
  exact ⟨this.2.symm, this.1⟩

/-- a nonzero pair has the stored tail of its class -/
theorem tail_of_class (r e : Nat) (hr : r < 144) (he : e < 33) (hc : pc r e ≠ 0) :
    pc r e ≤ 2907 ∧ tail9 r e = ct (pc r e - 1) := by
  have := List.all_eq_true.1 (rowOK_all r hr) e (List.mem_range.2 he)
  simp only at this
  rw [if_neg (by simpa using hc)] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem rp_bound (k : Nat) (hk : k < 2907) : (rp k).1 < 144 ∧ (rp k).2 < 33 := by
  have h := List.all_eq_true.1 rp_bounds k (List.mem_range.2 hk)
  simpa using h

/-- the class data evaluates like the tail of its representative pair -/
theorem ct_rep (k : Nat) (hk : k < 2907) : tail9 (rp k).1 (rp k).2 = ct k ∧ ∀ x < 9, PG S3 14 ((ct k).getD x []) := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hpc : pc (rp k).1 (rp k).2 = k + 1 := hc.1.1.1.1.1.1
  have hb := rp_bound k hk
  have := (tail_of_class _ _ hb.1 hb.2 (by omega)).2
  rw [hpc, Nat.add_sub_cancel] at this
  refine ⟨this, fun x hx => ?_⟩
  rw [← this]; exact (rt_eq _ _ x hb.1 hb.2 hx 0 0 0).2

theorem fp_ct (k : Nat) (hk : k < 2907) (x : Nat) (hx : x < 9) :
    (((decL (gd TailData.clsFPC k [])).getD x 0 : Int) : ℝ) = kEval (tv 7 13 101) ((ct k).getD x []) := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hfp : (ct k).map fpP = decL (gd TailData.clsFPC k []) := hc.1.1.1.1.2
  have hlen : (ct k).length = 9 := hc.1.1.1.1.1.2
  rw [← hfp, List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_map, ← fpP_sound 14 _ ((ct_rep k hk).2 x hx),
    List.getD_eq_getElem _ _ (by rw [hlen]; exact hx)]

theorem nz_ct (k : Nat) (hk : k < 2907) : ∃ x < 9, kEval (tv 7 13 101) ((ct k).getD x []) ≠ 0 := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hnz := hc.1.1.1.2
  have hlen : (decL (gd TailData.clsFPC k [])).length = 9 := by
    rw [← hc.1.1.1.1.2, List.length_map]; exact hc.1.1.1.1.1.2
  unfold nz at hnz
  obtain ⟨v, hv, hv0⟩ := List.any_eq_true.1 hnz
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hv
  refine ⟨x, by omega, ?_⟩
  rw [← fp_ct k hk x (by omega), List.getD_eq_getElem _ _ hx]
  exact_mod_cast (by simpa using hv0)

/-- **TAIL ZERO**: a pair has class 0 iff all nine components of its real tail vanish identically -/
theorem tail_zero_iff (r e : Nat) (hr : r < 144) (he : e < 33) :
    pc r e = 0 ↔ ∀ x < 9, ∀ b c W : ℝ, rt r e x b c W = 0 := by
  constructor
  · intro h0 x hx b c W
    have := List.all_eq_true.1 (rowOK_all r hr) e (List.mem_range.2 he)
    simp only [h0, beq_self_eq_true, ite_true, List.all_eq_true] at this
    rw [(rt_eq r e x hr he hx b c W).1]
    have hm : (tail9 r e).getD x [] ∈ tail9 r e := by
      rw [List.getD_eq_getElem _ _ (by simp [tail9, hx])]; exact List.getElem_mem _
    rw [List.isEmpty_iff.1 (this _ hm)]; rfl
  · intro hz
    by_contra hc
    obtain ⟨hle, ht⟩ := tail_of_class r e hr he hc
    obtain ⟨x, hx, hne⟩ := nz_ct (pc r e - 1) (by omega)
    apply hne
    rw [← ht, ← (rt_eq r e x hr he hx 7 13 101).1]; exact hz x hx 7 13 101

/-- **TAIL CLASSES**: two nonzero pairs have the same real tail (as functions of b, c, W) iff they have the same class -/
theorem tail_eq_iff (r e r' e' : Nat) (hr : r < 144) (he : e < 33) (hr' : r' < 144) (he' : e' < 33)
    (hc : pc r e ≠ 0) (hc' : pc r' e' ≠ 0) :
    (∀ x < 9, ∀ b c W : ℝ, rt r e x b c W = rt r' e' x b c W) ↔ pc r e = pc r' e' := by
  obtain ⟨hle, ht⟩ := tail_of_class r e hr he hc
  obtain ⟨hle', ht'⟩ := tail_of_class r' e' hr' he' hc'
  constructor
  · intro heq
    have hfp : decL (gd TailData.clsFPC (pc r e - 1) []) = decL (gd TailData.clsFPC (pc r' e' - 1) []) := by
      have l1 : (decL (gd TailData.clsFPC (pc r e - 1) [])).length = 9 := by
        have hc := classOK_all (pc r e - 1) (by omega); unfold classOK at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.1.1.1.1.2, List.length_map]; exact hc.1.1.1.1.1.2
      have l2 : (decL (gd TailData.clsFPC (pc r' e' - 1) [])).length = 9 := by
        have hc := classOK_all (pc r' e' - 1) (by omega); unfold classOK at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.1.1.1.1.2, List.length_map]; exact hc.1.1.1.1.1.2
      apply List.ext_getElem (by rw [l1, l2])
      intro x h1 h2
      have e1 := fp_ct (pc r e - 1) (by omega) x (by omega)
      have e2 := fp_ct (pc r' e' - 1) (by omega) x (by omega)
      rw [List.getD_eq_getElem _ _ h1] at e1; rw [List.getD_eq_getElem _ _ h2] at e2
      have : ((decL (gd TailData.clsFPC (pc r e - 1) []))[x] : ℝ) = (decL (gd TailData.clsFPC (pc r' e' - 1) []))[x] := by
        rw [e1, e2, ← ht, ← ht', ← (rt_eq r e x hr he (by omega) 7 13 101).1, ← (rt_eq r' e' x hr' he' (by omega) 7 13 101).1]
        exact heq x (by omega) 7 13 101
      exact_mod_cast this
    have := inj_of_sorted _ 2907 _ sorted_cls _ _ (by omega) (by omega) hfp
    omega
  · intro h x hx b c W
    rw [(rt_eq r e x hr he hx b c W).1, (rt_eq r' e' x hr' he' hx b c W).1, ht, ht', h]

/-! ### the U parts -/

/-- the U class of a class (0 = zero U part) and its consequences, read off `classOK` -/
theorem u_facts (k : Nat) (hk : k < 2907) :
    (gd TailData.uOfC k 0 = 0 → ∀ x < 3, (ct k).getD x [] = []) ∧
    (gd TailData.uOfC k 0 ≠ 0 → gd TailData.uOfC k 0 ≤ 1716 ∧
      ∀ x < 3, (((decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) [])).getD x 0 : Int) : ℝ) =
        kEval (tv 7 13 101) ((ct k).getD x [])) := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hU := hc.1.1.2
  have hlen : (ct k).length = 9 := hc.1.1.1.1.1.2
  refine ⟨fun h0 x hx => ?_, fun hne => ?_⟩
  · rw [if_pos (by simp [h0])] at hU
    have hmem : (ct k).getD x [] ∈ (ct k).take 3 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have h3 : x < ((ct k).take 3).length := by simp; omega
      have := List.getElem_mem h3
      rwa [List.getElem_take] at this
    have := List.all_eq_true.1 hU ((ct k).getD x []) hmem
    exact List.isEmpty_iff.1 this
  · rw [if_neg (by simpa using hne)] at hU
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU
    refine ⟨hU.1.1.1.1, fun x hx => ?_⟩
    have hfp := hU.1.2
    rw [← hfp, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_take,
      ← fpP_sound 14 _ ((ct_rep k hk).2 x (by omega)), List.getD_eq_getElem _ _ (by omega)]

theorem getD_take3 (l : List KPoly) (x : Nat) (hx : x < 3) : (l.take 3).getD x [] = l.getD x [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hx]

theorem u_more (k : Nat) (hk : k < 2907) (hne : gd TailData.uOfC k 0 ≠ 0) :
    (∀ x < 3, (ct k).getD x [] = (ct (gd TailData.uRepC (gd TailData.uOfC k 0 - 1) 0)).getD x []) ∧
    ∃ x < 3, ((decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) [])).getD x 0 : Int) ≠ 0 := by
  have hc := classOK_all k hk
  unfold classOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hU := hc.1.1.2
  rw [if_neg (by simpa using hne)] at hU
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU
  have hlen : (ct k).length = 9 := hc.1.1.1.1.1.2
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← getD_take3 _ x hx, hU.1.1.2, getD_take3 _ x hx]
  · have hnz := hU.2
    unfold nz at hnz
    obtain ⟨v, hv, hv0⟩ := List.any_eq_true.1 hnz
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hv
    have hl3 : (decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) [])).length = 3 := by
      rw [← hU.1.2, List.length_map, List.length_take]; omega
    exact ⟨x, by omega, by rw [List.getD_eq_getElem _ _ hx]; simpa using hv0⟩

/-- **U CLASSES**: two classes have the same U part (as functions of b, c, W) iff they have the same U class -/
theorem U_eq_iff (k k' : Nat) (hk : k < 2907) (hk' : k' < 2907) :
    (∀ x < 3, ∀ b c W : ℝ, kEval (tv b c W) ((ct k).getD x []) = kEval (tv b c W) ((ct k').getD x [])) ↔
      gd TailData.uOfC k 0 = gd TailData.uOfC k' 0 := by
  obtain ⟨z1, n1⟩ := u_facts k hk
  obtain ⟨z2, n2⟩ := u_facts k' hk'
  constructor
  · intro heq
    by_cases h1 : gd TailData.uOfC k 0 = 0 <;> by_cases h2 : gd TailData.uOfC k' 0 = 0
    · rw [h1, h2]
    · exfalso
      obtain ⟨x, hx, hne⟩ := (u_more k' hk' h2).2
      apply hne
      have e := (n2 h2).2 x hx
      have := heq x hx 7 13 101
      rw [z1 h1 x hx, kEval_nil] at this
      exact_mod_cast (e.trans this.symm)
    · exfalso
      obtain ⟨x, hx, hne⟩ := (u_more k hk h1).2
      apply hne
      have e := (n1 h1).2 x hx
      have := heq x hx 7 13 101
      rw [z2 h2 x hx, kEval_nil] at this
      exact_mod_cast (e.trans this)
    · have hfp : decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) []) =
          decL (gd TailData.uFPC (gd TailData.uOfC k' 0 - 1) []) := by
        have hc1 := classOK_all k hk; have hc2 := classOK_all k' hk'
        unfold classOK at hc1 hc2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1 hc2
        have hU1 := hc1.1.1.2; have hU2 := hc2.1.1.2
        rw [if_neg (by simpa using h1)] at hU1; rw [if_neg (by simpa using h2)] at hU2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU1 hU2
        have l1 : (decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) [])).length = 3 := by
          rw [← hU1.1.2, List.length_map, List.length_take, hc1.1.1.1.1.1.2]; rfl
        have l2 : (decL (gd TailData.uFPC (gd TailData.uOfC k' 0 - 1) [])).length = 3 := by
          rw [← hU2.1.2, List.length_map, List.length_take, hc2.1.1.1.1.1.2]; rfl
        apply List.ext_getElem (by rw [l1, l2])
        intro x hx1 hx2
        have e1 := (n1 h1).2 x (by omega); have e2 := (n2 h2).2 x (by omega)
        rw [List.getD_eq_getElem _ _ hx1] at e1; rw [List.getD_eq_getElem _ _ hx2] at e2
        have : ((decL (gd TailData.uFPC (gd TailData.uOfC k 0 - 1) []))[x] : ℝ) =
            (decL (gd TailData.uFPC (gd TailData.uOfC k' 0 - 1) []))[x] := by
          rw [e1, e2]; exact heq x (by omega) 7 13 101
        exact_mod_cast this
      have := inj_of_sorted _ 1716 _ sorted_u _ _ (by have := (n1 h1).1; omega) (by have := (n2 h2).1; omega) hfp
      omega
  · intro h x hx b c W
    by_cases h1 : gd TailData.uOfC k 0 = 0
    · rw [z1 h1 x hx, z2 (h ▸ h1) x hx]
    · rw [(u_more k hk h1).1 x hx, (u_more k' hk' (h ▸ h1)).1 x hx, h]

end EL.TailCov
