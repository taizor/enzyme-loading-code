/-
  Phase 44: Lemma S52 without global determinants, part 3: **the local letters as wedge tensors**.

  The real letter `rLetter` (Phase 7, from the column templates) is a sum over the column choices of the extraction `ext`
  of the tensor of the chosen columns, a product of wedge steps (`rLetter_tensor`).
-/
import EnzymeLoadingLean.TierElim

set_option Elab.async false

namespace EL.Mn
open EL EL.LGen

/-- the coordinates of a sparse vector -/
def coe (v : List (ℕ × ℝ)) (b : ℕ) : ℝ := (v.map (fun t => if t.1 = b then t.2 else 0)).sum

theorem wd_ladd (l l' g : ℕ → ℝ) (m : ℕ) : wd (fun b => l b + l' b) g m = wd l g m + wd l' g m := by
  unfold wd; rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro b _; ring
theorem wd_lcongr (l l' g : ℕ → ℝ) (m : ℕ) (h : ∀ b < 4, l b = l' b) : wd l g m = wd l' g m := by
  unfold wd; congr 1; apply List.map_congr_left; intro b hb
  have : b < 4 := by
    unfold bitsOf at hb; have := (List.mem_filter.1 hb).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  rw [h b this]
theorem wd_single (t m : ℕ) (ht : t < 4) (hm : m < 16) (a : ℝ) (g : ℕ → ℝ) :
    wd (fun b => if t = b then a else 0) g m = if m.testBit t then (sgn (m - 2 ^ t) t : ℝ) * g (m - 2 ^ t) * a else 0 := by
  interval_cases t <;> interval_cases m <;> simp [wd, bitsOf, Nat.testBit]

/-- one wedge of `LetterGen` is `wd` -/
theorem wedge_wd (v : List (ℕ × ℝ)) (hv : ∀ t ∈ v, t.1 < 4) (g : ℕ → ℝ) (m : ℕ) (hm : m < 16) :
    v.foldr (fun t acc => if m.testBit t.1 then (sgn (m - 2 ^ t.1) t.1 : ℝ) * g (m - 2 ^ t.1) * t.2 + acc else acc) 0 = wd (coe v) g m := by
  induction v with
  | nil => simp [coe, wd]
  | cons t v ih =>
    have ih := ih (fun t' h => hv t' (List.mem_cons_of_mem _ h))
    have e : coe (t :: v) = fun b => (if t.1 = b then t.2 else 0) + coe v b := by funext b; simp [coe]
    rw [e, wd_ladd, wd_single t.1 m (hv t List.mem_cons_self) hm, List.foldr_cons, ih]
    split_ifs <;> ring

theorem getD_range (f : ℕ → ℝ) (m : ℕ) (hm : m < 16) : ((List.range 16).map f).getD m 0 = f m := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]; simp

theorem rwedge_wd (cur : List ℝ) (v : List (ℕ × ℝ)) (hv : ∀ t ∈ v, t.1 < 4) (m : ℕ) (hm : m < 16) :
    (rwedgeRow cur v).getD m 0 = wd (coe v) (fun a => cur.getD a 0) m := by
  unfold rwedgeRow; rw [getD_range _ m hm]; exact wedge_wd v hv (fun a => cur.getD a 0) m hm

def lawR (v : List (ℕ × Int)) : List (ℕ × ℝ) := v.map (fun t => (t.1, (t.2 : ℝ)))
theorem lwedge_wd (cur : List Int) (v : List (ℕ × Int)) (hv : ∀ t ∈ v, t.1 < 4) (m : ℕ) (hm : m < 16) :
    (((wedgeLaw cur v).getD m 0 : Int) : ℝ) = wd (coe (lawR v)) (fun a => ((cur.getD a 0 : Int) : ℝ)) m := by
  rw [← wedge_wd (lawR v) (by intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact hv u hu) _ m hm]
  unfold wedgeLaw
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp only [List.getElem_map, List.getElem_range, lawR, List.foldr_map]
  clear hv
  induction v with
  | nil => simp
  | cons t v ih =>
    simp only [List.foldr_cons]
    split_ifs
    · push_cast; rw [ih]; ring
    · exact ih

/-! ### the tensor of a list of columns -/

/-- a column over ℝ: law, row, power of W -/
abbrev RCol := (ℕ → ℝ) × (ℕ → ℝ) × ℕ
def tens (cs : List RCol) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := cs.foldl (fun g c => st c.1 c.2.1 g) g
def fcs (cs : List RCol) : ℕ := (cs.map (fun c => c.2.2)).sum

theorem tens_congr (cs : List RCol) (g g' : ℕ → ℕ → ℝ) (h : EqM g g') : EqM (tens cs g) (tens cs g') := by
  induction cs generalizing g g' with
  | nil => exact h
  | cons c cs ih => exact ih _ _ (st_congr _ _ _ _ h)

/-- the real column of a template column at the valuation x -/
noncomputable def rc (x : ℕ → ℝ) (c : Col) : RCol := (coe (lawR c.law), coe (realRow x c.row), c.fac)
def colOK (c : Col) : Prop := (∀ t ∈ c.law, t.1 < 4) ∧ ∀ t ∈ c.row, t.1 < 4

theorem fold_tens (x : ℕ → ℝ) (ch : List Col) (hch : ∀ c ∈ ch, colOK c) : ∀ (a : List Int) (b : List ℝ),
    EqM (fun J J' => (((ch.foldl (fun acc c => wedgeLaw acc c.law) a).getD J 0 : Int) : ℝ) *
      (ch.foldl (fun acc c => rwedgeRow acc (realRow x c.row)) b).getD J' 0)
      (tens (ch.map (rc x)) (fun J J' => ((a.getD J 0 : Int) : ℝ) * b.getD J' 0)) := by
  induction ch with
  | nil => intro a b J _ J' _; rfl
  | cons c ch ih =>
    intro a b
    have hc := hch c List.mem_cons_self
    refine (ih (fun c' h => hch c' (List.mem_cons_of_mem _ h)) _ _).trans (tens_congr _ _ _ (fun J hJ J' hJ' => ?_))
    show _ = st (coe (lawR c.law)) (coe (realRow x c.row)) _ J J'
    rw [lwedge_wd a c.law hc.1 J hJ, rwedge_wd b _ (by
      intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact hc.2 u hu) J' hJ']
    unfold st
    rw [show (fun u => wd (coe (realRow x c.row)) (fun J' => ((a.getD u 0 : Int) : ℝ) * b.getD J' 0) J') =
      fun u => wd (coe (realRow x c.row)) (fun J' => b.getD J' 0) J' * ((a.getD u 0 : Int) : ℝ) by
        funext u; rw [wd_smul]; ring, wd_smul]; ring

theorem unit_tens : EqM (fun J J' => ((unitL.getD J 0 : Int) : ℝ) * runitR.getD J' 0) unit := by
  intro J hJ J' hJ'
  have h1 : unitL.getD J 0 = if J = 0 then 1 else 0 := by
    unfold unitL; rw [List.getD_eq_getElem _ _ (by simpa using hJ)]; simp
  have h2 : runitR.getD J' 0 = if J' = 0 then 1 else 0 := getD_range _ J' hJ'
  show ((unitL.getD J 0 : Int) : ℝ) * runitR.getD J' 0 = _
  rw [h1, h2]; unfold unit; by_cases a : J = 0 <;> by_cases b : J' = 0 <;> simp [a, b]

/-! ### the extraction -/

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℝ) : (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem ext_eq (typ : Nat) (g : ℕ → ℕ → ℝ) (s so : ℕ) : ext typ g s so = ((List.range 16).map (fun J => ((List.range 16).map (fun J' =>
    if cnd typ (inI typ s) so J J' then ((msgn (inI typ s).1 J * msgn (inI typ s).2 J' : Int) : ℝ) * g J J' else 0)).sum)).sum := by
  unfold ext tr
  rw [List.map_flatMap, sum_flatMap']
  congr 1; apply List.map_congr_left; intro J _
  induction (List.range 16) with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    by_cases h : cnd typ (inI typ s) so J a = true
    · simp only [h, ite_true, List.map_cons, List.sum_cons, ih]
    · simp only [h, ite_false, List.map_cons, List.sum_cons, ih, zero_add, Bool.false_eq_true]

theorem ext_congr (typ : Nat) (g g' : ℕ → ℕ → ℝ) (h : EqM g g') (s so : ℕ) : ext typ g s so = ext typ g' s so := by
  rw [ext_eq, ext_eq]
  congr 1; apply List.map_congr_left; intro J hJ
  congr 1; apply List.map_congr_left; intro J' hJ'
  rw [h J (List.mem_range.1 hJ) J' (List.mem_range.1 hJ')]
theorem ext_add (typ : Nat) (g g' : ℕ → ℕ → ℝ) (s so : ℕ) :
    ext typ (fun J J' => g J J' + g' J J') s so = ext typ g s so + ext typ g' s so := by
  unfold ext; rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro q _; ring
theorem ext_smul (typ : Nat) (g : ℕ → ℕ → ℝ) (k : ℝ) (s so : ℕ) : ext typ (fun J J' => k * g J J') s so = k * ext typ g s so := by
  unfold ext; rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro q _; ring

theorem rJr_cnd (typ s : ℕ) (a : Int) (J : ℕ) (wr : List ℝ) (fac : ℝ) (J' so : ℕ) :
    (if J &&& (inI typ s).1 = 0 then rsum so (Option.toList (rJr typ (inI typ s) a J wr fac J')) else 0) =
      if cnd typ (inI typ s) so J J' then ((msgn (inI typ s).1 J * msgn (inI typ s).2 J' : Int) : ℝ) * ((a : ℝ) * wr.getD J' 0 * fac) else 0 := by
  unfold rJr cnd
  generalize inI typ s = I
  have hr : ∀ (k : ℕ) (v : ℝ), rsum so [(k, v)] = if k = so then v else 0 := by
    intro k v; unfold rsum; by_cases h : k = so <;> simp [h]
  have h0 : rsum so [] = 0 := by simp [rsum]
  dsimp only
  by_cases h1 : J &&& I.1 = 0
  swap
  · simp [h1]
  by_cases h2 : J' &&& I.2 = 0
  swap
  · simp [h1, h2, h0]
  by_cases h3 : (bitsOf (I.1 ||| J)).length = (bitsOf (I.2 ||| J')).length
  swap
  · simp [h1, h2, h3, h0]
  rw [ite_eq_left h1]
  simp only [h1, h2, h3, bne_self_eq_false, Bool.false_eq_true, ite_false, BEq.rfl, Bool.true_and]
  cases hq : (if typ = 0 then !(I.1 ||| J).testBit 0 && !(I.2 ||| J').testBit 0 else (I.1 ||| J).testBit 0 && (I.2 ||| J').testBit 0)
  · simp only [Bool.not_false, ite_true, Bool.false_and, Bool.false_eq_true, ite_false, Option.toList, h0]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
  cases ho : outState (if typ = 0 then I.1 ||| J else (I.1 ||| J) - 1) (if typ = 0 then I.2 ||| J' else (I.2 ||| J') - 1) with
  | none =>
    simp only [Option.toList, h0]; rw [ite_eq_right]; simp
  | some k =>
    by_cases h6 : k = so
    · subst h6
      cases h7 : (typ == 2 && k != 19)
      · have h7' : (decide (typ = 2) && k != 19) = false := h7
        simp only [h7', Bool.false_eq_true, ite_false, Option.toList, hr, ite_true, BEq.rfl, Bool.not_false, Bool.and_true]
        push_cast; ring
      · have h7' : (decide (typ = 2) && k != 19) = true := h7
        simp only [h7', ite_true, Option.toList, h0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    · have e : ((some k : Option ℕ) == some so) = false := by simp [h6]
      simp only [e, Bool.false_and, Bool.false_eq_true, ite_false]
      split_ifs
      · exact h0
      · simp only [Option.toList, hr, h6, ite_false]

theorem rsum_filterMap (so : ℕ) (f : ℕ → Option (ℕ × ℝ)) (l : List ℕ) :
    rsum so (l.filterMap f) = (l.map (fun a => rsum so (Option.toList (f a)))).sum := by
  induction l with
  | nil => simp [rsum]
  | cons a l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    cases h : f a with
    | none => simp [rsum]
    | some q => simp only [Option.toList]; rw [← rsum_append]; rfl

theorem rcontrib_ext (typ s : ℕ) (wl : List Int) (wr : List ℝ) (fac : ℝ) (so : ℕ) :
    rsum so (rcontrib typ s wl wr fac) = ext typ (fun J J' => fac * (((wl.getD J 0 : Int) : ℝ) * wr.getD J' 0)) s so := by
  rw [rcontrib_eq, rsum_flatMap, ext_eq]
  congr 1; apply List.map_congr_left; intro J _
  have hc := fun J' => rJr_cnd typ s (wl.getD J 0) J wr fac J' so
  have e : ((List.range 16).map (fun J' => if cnd typ (inI typ s) so J J' then
      ((msgn (inI typ s).1 J * msgn (inI typ s).2 J' : Int) : ℝ) * (fac * (((wl.getD J 0 : Int) : ℝ) * wr.getD J' 0)) else 0)) =
      (List.range 16).map (fun J' => if J &&& (inI typ s).1 = 0 then rsum so (Option.toList (rJr typ (inI typ s) (wl.getD J 0) J wr fac J')) else 0) := by
    apply List.map_congr_left; intro J' _; rw [hc J']; split_ifs <;> ring
  rw [e]
  show rsum so (if (wl.getD J 0 = 0 || J &&& (inI typ s).1 != 0) then [] else (List.range 16).filterMap (rJr typ (inI typ s) (wl.getD J 0) J wr fac)) = _
  by_cases h1 : J &&& (inI typ s).1 = 0
  · by_cases h2 : wl.getD J 0 = 0
    · simp only [h2, decide_true, Bool.true_or, ite_true]
      have : ∀ J', (if J &&& (inI typ s).1 = 0 then rsum so (Option.toList (rJr typ (inI typ s) 0 J wr fac J')) else 0) = 0 := fun J' => by
        rw [rJr_cnd]; simp
      simp only [this]; simp [rsum]
    · simp only [h1, h2, ite_true, bne_self_eq_false, Bool.or_false, decide_false, Bool.false_eq_true, ite_false]
      exact rsum_filterMap so _ _
  · have : (J &&& (inI typ s).1 != 0) = true := by simpa using h1
    simp [this, h1, rsum]

/-- **the real letter from the tensors of its column choices** -/
theorem rLetter_tensor (typ : ℕ) (vl : List (ℕ × ℕ)) (x : ℕ → ℝ) (s so : ℕ) (hs : s ∈ insOf typ)
    (hc : ∀ ch ∈ choices typ vl false, ∀ c ∈ ch, colOK c) :
    rLetter typ vl false x s so =
      ((choices typ vl false).map (fun ch => x 1 ^ fcs (ch.map (rc x)) * ext typ (tens (ch.map (rc x)) unit) s so)).sum := by
  unfold rLetter
  rw [ite_eq_left hs, rsum_flatMap]
  congr 1; apply List.map_congr_left; intro ch hch
  rw [rcontrib_ext, ext_smul]
  have hf : facSum ch = fcs (ch.map (rc x)) := by
    unfold facSum fcs
    clear hch hc
    induction ch with
    | nil => rfl
    | cons c ch ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]; rfl
  rw [hf]; congr 1
  refine ext_congr typ _ _ ?_ s so
  exact (fold_tens x ch (hc ch hch) unitL runitR).trans (tens_congr _ _ _ unit_tens)

end EL.Mn
