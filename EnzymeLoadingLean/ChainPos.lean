/-
  Phase 44: **the state vector of a cascade is positive** (`vec_pos`): at every inner cut the entry of state 0, and at the
  end the entry of the final state.  "≥ 0" is the safe side of the transfer matrices (`safe_transfer`) through the cones of
  Lemma S55; "> 0" comes from one monomial: a form on every tier, and on tier 0 a K complex twice and a P complex.
-/
import EnzymeLoadingLean.ChainInj
import EnzymeLoadingLean.TierCone
import EnzymeLoadingLean.SafePositions

set_option Elab.async false

namespace EL.Mn
open Finset EL EL.LGen EL.TierLink EL.Hull EL.Cone EL.S58 EL.Words EL.GenRed EL.Path EL.Safe

/-! ### the cone of one tier -/

theorem cone_smul {S : Set S58.Mat} (c : ℝ) (hc : 0 ≤ c) (M : S58.Mat) (h : InCone S M) : InCone S (c • M) := by
  have := EL.LGen.inCone_sum S [(c, M)] (by intro q hq; simp at hq; subst hq; exact ⟨hc, h⟩)
  simpa using this
theorem cone_add {S : Set S58.Mat} (M M' : S58.Mat) (h : InCone S M) (h' : InCone S M') : InCone S (M + M') := by
  have := EL.LGen.inCone_sum S [(1, M), (1, M')] (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> exact ⟨zero_le_one, by assumption⟩)
  simpa using this
theorem cone_zero (S : Set S58.Mat) : InCone S 0 := by
  have := EL.LGen.inCone_sum S [] (by simp); simpa using this

/-- κ of a tier: the top form moves with the tier; there is none on the last tier -/
def KOK (typ n : ℕ) (c kap : Row) : Prop := if typ = 2 then kap = 0 else tri n (kap + c)

section
variable {n : ℕ} (hn : 1 ≤ n) (typ : ℕ) (ht : typ < 3) (W : ℝ) (hW : 2 * (n : ℝ) - 1 ≤ W) (c kap : Row) (hP : KOK typ n c kap)
include hn ht hW hP

/-- the matrix of a tensor -/
noncomputable def TT (typ : ℕ) (g : ℕ → ℕ → ℝ) : S58.Mat := fun a b => if a.val ∈ insOf typ then ext typ g a.val b.val else 0

theorem rMat_cone (vl : List (ℕ × ℕ)) (hvl : vl ∈ monomials typ) (σ : ℕ → HP n c) :
    InCone (GS typ (n : ℝ) W) (fun a b => rLetter typ vl false (slotV W σ kap) a.val b.val) :=
  by
  have hx : ∀ s ≤ 3, tri n (slotV W σ kap (2 + 2 * s) + c.1, slotV W σ kap (3 + 2 * s) + c.2) := by
    intro s hs; obtain ⟨e1, e2⟩ := slotV_y W σ kap s hs; rw [e1, e2]; exact (σ s).2
  obtain ⟨k1, k2⟩ := slotV_k W σ kap
  by_cases h : typ = 2
  · subst h
    have hk0 : kap = 0 := by simpa [KOK] using hP
    exact S55_translate_last vl hvl n W (by exact_mod_cast hn) hW _ (by simp [slotV]) (by simp [slotV]) c hx (by simp [slotV, hk0, tri])
  · have hk0 : tri n (kap + c) := by simpa [KOK, h] using hP
    refine S55_translate typ (by omega) vl hvl n W (by exact_mod_cast hn) hW _ (by simp [slotV]) (by simp [slotV]) c (fun s hs => ?_)
    rcases Nat.lt_or_ge s 4 with h4 | h4
    · exact hx s (by omega)
    · obtain rfl : s = 4 := by omega
      rw [k1, k2]; exact hk0

/-- the matrix of a selection -/
theorem sel_cone (sel : List (Sp (HP n c) × ℕ)) (hs : selOK typ sel) :
    InCone (GS typ (n : ℝ) W) (TT typ (sq typ hpos kap W sel unit)) := by
  obtain ⟨d, vl, σ, hc, hvl, he⟩ := sel_cases typ ht W kap sel hs
  have e : TT typ (sq typ hpos kap W sel unit) =
      d • (fun a b => rLetter typ vl false (slotV W σ kap) a.val b.val : S58.Mat) := by
    funext a b
    show (if a.val ∈ insOf typ then _ else _) = d * _
    by_cases h : a.val ∈ insOf typ
    · rw [ite_eq_left h]; exact he a.val h b.val
    · rw [ite_eq_right h]
      show (0 : ℝ) = d * rLetter typ vl false (slotV W σ kap) a.val b.val
      unfold rLetter; rw [ite_eq_right h, mul_zero]
  rw [e]
  exact cone_smul d hc _ (rMat_cone hn typ ht W hW c kap hP vl hvl σ)

/-- the transfer of the tier matrix, with one selection taken out -/
theorem tier_split (Qs : List (Sp (HP n c))) (hk : ∀ q ∈ Qs, q.1 ∈ kindsOf typ) (hw : ∀ q ∈ Qs, 0 ≤ q.2.2)
    (sel0 : List (Sp (HP n c) × ℕ)) (h0 : sel0 ∈ sels Qs) : ∃ R : S58.Mat, InCone (GS typ (n : ℝ) W) R ∧
      TT typ (mn (spA typ hpos kap W Qs)) = selW sel0 • TT typ (sq typ hpos kap W sel0 unit) + R := by
  have key : ∀ S : List (List (Sp (HP n c) × ℕ)), (∀ sel ∈ S, selOK typ sel ∧ 0 ≤ selW sel) →
      InCone (GS typ (n : ℝ) W) ((S.map (fun sel => selW sel • TT typ (sq typ hpos kap W sel unit))).sum) := by
    intro S
    induction S with
    | nil => intro _; exact cone_zero _
    | cons s S ih =>
      intro h
      obtain ⟨h1, h2⟩ := h s List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      exact cone_add _ _ (cone_smul _ h2 _ (sel_cone hn typ ht W hW c kap hP s h1))
        (ih (fun s' h' => h s' (List.mem_cons_of_mem _ h')))
  have hall : ∀ sel ∈ sels Qs, selOK typ sel ∧ 0 ≤ selW sel := fun sel h => ⟨sels_ok typ Qs hk sel h, selW_nonneg Qs hw sel h⟩
  have hsum : TT typ (mn (spA typ hpos kap W Qs)) =
      ((sels Qs).map (fun sel => selW sel • TT typ (sq typ hpos kap W sel unit))).sum := by
    funext a b
    have h1 := mn_expand typ hpos kap W Qs (fun q hq => kinds_le typ _ (hk q hq))
    have h2 : ∀ S : List (List (Sp (HP n c) × ℕ)), ((S.map (fun sel => selW sel • TT typ (sq typ hpos kap W sel unit))).sum : S58.Mat) a b =
        (S.map (fun sel => selW sel * TT typ (sq typ hpos kap W sel unit) a b)).sum := by
      intro S
      induction S with
      | nil => simp
      | cons s S ih => simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]; rfl
    rw [h2]
    unfold TT
    by_cases h : a.val ∈ insOf typ
    · simp only [h, ite_true]
      rw [ext_congr typ _ _ h1, ext_lsum typ _ (fun sel J J' => selW sel * sq typ hpos kap W sel unit J J')]
      congr 1; apply List.map_congr_left; intro sel _; exact ext_smul typ _ _ _ _
    · simp [h]
  obtain ⟨S1, S2, e⟩ := List.append_of_mem h0
  refine ⟨_, key (S1 ++ S2) (fun s h => hall s (by rw [e]; rcases List.mem_append.1 h with h | h; exact List.mem_append_left _ h; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))), ?_⟩
  rw [hsum, e]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; abel
end

/-! ### products -/

theorem prod_slot (f g h : ℕ → S58.Mat) (j : ℕ) (hj : f j = g j + h j) (hg : ∀ c, c ≠ j → g c = f c) (hh : ∀ c, c ≠ j → h c = f c) :
    ∀ k, j < k → prodFrom f 0 k = prodFrom g 0 k + prodFrom h 0 k
  | 0, hk => by omega
  | k + 1, hk => by
    simp only [prodFrom, zero_add]
    rcases Nat.lt_or_ge j k with h1 | h1
    · rw [prod_slot f g h j hj hg hh k h1, hg k (by omega), hh k (by omega), add_mul]
    · obtain rfl : j = k := by omega
      have e1 : prodFrom g 0 j = prodFrom f 0 j := prodFrom_congr _ _ 0 0 j (fun u hu => hg _ (by omega))
      have e2 : prodFrom h 0 j = prodFrom f 0 j := prodFrom_congr _ _ 0 0 j (fun u hu => hh _ (by omega))
      rw [e1, e2, hj, mul_add]

/-- **replacing every factor by a part of it lowers a nonnegative entry** -/
theorem prod_lower (S : ℕ → Set S58.Mat) (k : ℕ) (y : Fin 20) (f M R : ℕ → S58.Mat) (hf : ∀ c < k, f c = M c + R c)
    (h1 : ∀ c < k, InCone (S c) (f c)) (h2 : ∀ c < k, InCone (S c) (M c)) (h3 : ∀ c < k, InCone (S c) (R c))
    (hpos : ∀ g : ℕ → S58.Mat, (∀ c < k, InCone (S c) (g c)) → 0 ≤ prodFrom g 0 k 1 y) :
    prodFrom M 0 k 1 y ≤ prodFrom f 0 k 1 y := by
  let H : ℕ → ℕ → S58.Mat := fun j c => if c < j then M c else f c
  have hH : ∀ j ≤ k, prodFrom (H j) 0 k 1 y ≤ prodFrom f 0 k 1 y := by
    intro j
    induction j with
    | zero => intro _; simp [H]
    | succ j ih =>
      intro hj
      refine le_trans ?_ (ih (by omega))
      let G : ℕ → S58.Mat := fun c => if c = j then R j else H j c
      have e := prod_slot (H j) (H (j + 1)) G j (by simp [H, G, hf j (by omega)])
        (fun c hc => by simp only [H]; split_ifs <;> first | rfl | omega) (fun c hc => by simp [G, hc]) k (by omega)
      have hG := hpos G (fun c hc => by
        simp only [G, H]; split_ifs with a b
        · rw [a]; exact h3 j (by omega)
        · exact h2 c hc
        · exact h1 c hc)
      rw [e, Matrix.add_apply]; linarith
  have := hH k le_rfl
  rwa [show prodFrom (H k) 0 k = prodFrom M 0 k from prodFrom_congr _ _ 0 0 k (fun u hu => by simp [H, hu])] at this

/-! ### the values of single selections -/

theorem one_form (typ : ℕ) (hty : typ < 3) (p kap : Row) : ocol typ 0 p kap = [(dl 1, formV typ p kap, 0)] := by simp [ocol]
theorem formV_one (typ : ℕ) (p kap : Row) : formV typ p kap 1 = 1 := by unfold formV; split_ifs <;> simp [dl]

set_option maxHeartbeats 2000000 in
theorem st_unit (r : ℕ → ℝ) (J : ℕ) (hJ : J < 16) (J' : ℕ) (hJ' : J' < 16) :
    st (dl 1) r unit J J' = if J = 2 then (if J' = 1 then r 0 else if J' = 2 then r 1 else if J' = 4 then r 2 else if J' = 8 then r 3 else 0) else 0 := by
  interval_cases J <;> interval_cases J' <;> simp [st, wd, bitsOf, Nat.testBit, unit, dl, sgn]

theorem sq_form {β : Type} (typ : ℕ) (hty : typ < 3) (pos : β → Row) (kap : Row) (W : ℝ) (q : Sp β) (hq : q.1 = 0) :
    sq typ pos kap W [(q, 1)] unit = st (dl 1) (formV typ (pos q.2.1) kap) unit := by
  funext J J'
  show cht W (chs typ pos kap (q, 1)) unit J J' = _
  simp [cht, chs, hq, one_form typ hty, fcs, tens]

theorem ext1_get (g : ℕ → ℕ → ℝ) (s so : ℕ) (hs : s < 20) (hso : so < 20) :
    ext 1 g s so = (((trL.getD so []).getD s []).map (fun q => (q.1 : ℝ) * g q.2.1 q.2.2)).sum := by
  unfold ext; rw [tr_eq so hso s hs]

theorem form_1 (r : ℕ → ℝ) (h1 : r 1 = 1) (s : ℕ) (hs : s < 20) : ext 1 (st (dl 1) r unit) s 1 = if s = 1 then 1 else 0 := by
  rw [ext1_get _ s 1 hs (by norm_num)]
  interval_cases s <;> simp [trL, st_unit, h1]
theorem form_19 (r : ℕ → ℝ) (h1 : r 1 = 1) (s : ℕ) (hs : s < 20) : ext 1 (st (dl 1) r unit) s 19 = if s = 19 then 1 else 0 := by
  rw [ext1_get _ s 19 hs (by norm_num)]
  interval_cases s <;> simp [trL, st_unit, h1]
theorem empty_0 (s : ℕ) (hs : s < 20) : ext 1 unit s 0 = if s = 1 then 1 else 0 := by
  rw [ext1_get _ s 0 hs (by norm_num)]
  interval_cases s <;> simp [trL, unit]
theorem ext2_19 (g : ℕ → ℕ → ℝ) (s : ℕ) (hs : s < 20) : ext 2 g s 19 = ext 1 g s 19 := by unfold ext; rw [tr2_19 s hs]
theorem ext0_1 (g : ℕ → ℕ → ℝ) : ext 0 g 1 1 = g 2 2 := by unfold ext; rw [tr0_tab 1 (by norm_num)]; simp [inL]
theorem ext0_0 (g : ℕ → ℕ → ℝ) : ext 0 g 1 0 = g 0 0 := by unfold ext; rw [tr0_tab 0 (by norm_num)]; simp [inL]
theorem ext0_19 (g : ℕ → ℕ → ℝ) : ext 0 g 1 19 = g 14 14 := by unfold ext; rw [tr0_tab 19 (by norm_num)]; simp [inL]

/-- the first tier with a K complex (both columns) and a P complex -/
theorem first_val {β : Type} (pos : β → Row) (kap : Row) (W : ℝ) (q q' : Sp β) (hq : q.1 = 1) (hq' : q'.1 = 3) :
    ext 0 (sq 0 pos kap W [(q, 2), (q', 1)] unit) 1 19 = W * (W + 1 + (pos q.2.1).1 - (pos q'.2.1).1) := by
  rw [ext0_19]
  show cht W (chs 0 pos kap (q', 1)) (cht W (chs 0 pos kap (q, 2)) unit) 14 14 = _
  rw [cht_cht]
  have e1 : chs 0 pos kap (q, 2) = [[(fun b => dl 1 b + dl 2 b, fun b => formV 0 (pos q.2.1) kap b + dl 2 b, 0), (dl 2, dl 2, 1)]] := by
    simp [chs, hq, ocol, route]
  have e2 : chs 0 pos kap (q', 1) = [[(fun b => dl 1 b + dl 3 b, fun b => formV 0 (pos q'.2.1) kap b + dl 3 b, 0)], [(dl 3, dl 3, 1)]] := by
    simp [chs, hq', ocol, route]
  rw [e1, e2]
  simp [fcs, tens, st, wd, bitsOf, Nat.testBit, unit, dl, sgn, formV]
  ring

/-! ### the state vector -/

section
variable (L : ℕ) (hL : 1 ≤ L) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
  (hsafe : ∀ w, Valid true (L + 1) w → 0 ≤ val true (L + 1) N W w) (hW0 : ∀ c < L + 1, 2 * (N c : ℝ) - 1 ≤ W)
  (C P : ℕ → Row) (hP : ∀ c ≤ L, KOK (tierType true (L + 1) c) (N c) (C c) (P c)) (Qs : ∀ c, List (Sp (HP (N c) (C c))))
  (hk : ∀ c ≤ L, ∀ q ∈ Qs c, q.1 ∈ kindsOf (tierType true (L + 1) c)) (hw : ∀ c ≤ L, ∀ q ∈ Qs c, 0 ≤ q.2.2)
  (hform : ∀ c ≤ L, ∃ q ∈ Qs c, q.1 = 0 ∧ 0 < q.2.2)
  (hfirst : ∃ q q', [(q, 2), (q', 1)] ∈ sels (Qs 0) ∧ q.1 = 1 ∧ q'.1 = 3 ∧ 0 < q.2.2 ∧ 0 < q'.2.2)

/-- the tier matrices -/
noncomputable def tA (L : ℕ) (N : ℕ → ℕ) {C : ℕ → Row} (W : ℝ) (P : ℕ → Row) (Qs : ∀ c, List (Sp (HP (N c) (C c)))) (c : ℕ) : ℕ → ℕ → ℝ :=
  spA (tierType true (L + 1) c) hpos (P c) W (Qs c)
noncomputable def tM (L : ℕ) (N : ℕ → ℕ) {C : ℕ → Row} (W : ℝ) (P : ℕ → Row) (Qs : ∀ c, List (Sp (HP (N c) (C c)))) (c : ℕ) : S58.Mat :=
  TT (tierType true (L + 1) c) (mn (tA L N W P Qs c))

include hL in
theorem tt_vals : tierType true (L + 1) 0 = 0 ∧ tierType true (L + 1) L = 2 ∧ ∀ c, 1 ≤ c → c < L → tierType true (L + 1) c = 1 := by
  refine ⟨?_, ?_, fun c h1 h2 => ?_⟩
  · unfold tierType; rw [ite_eq_right (by omega)]; simp
  · unfold tierType; simp
  · unfold tierType; rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]

include hL in
theorem vec_prod (t : ℕ) (ht : t ≤ L) (so : ℕ) (hso : so < 20) :
    vec (tA L N W P Qs) L t so = prodFrom (tM L N W P Qs) 0 (t + 1) 1 ⟨so, hso⟩ := by
  obtain ⟨t0, tL, tm⟩ := tt_vals L hL
  induction t generalizing so with
  | zero =>
    simp only [vec, prodFrom, zero_add, one_mul, tM, TT, t0]
    rw [ite_eq_left (by decide)]; rfl
  | succ t ih =>
    rw [prodFrom, Matrix.mul_apply]
    simp only [vec]
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [ih (by omega) s.val s.2, zero_add]
    congr 1
    have hty : (if t + 1 = L then 2 else 1) = tierType true (L + 1) (t + 1) := by
      split_ifs with h
      · rw [h, tL]
      · rw [tm (t + 1) (by omega) (by omega)]
    rw [hty]
    simp only [tM, TT]
    rw [ite_eq_left]
    have : tierType true (L + 1) (t + 1) ≠ 0 := by rw [← hty]; split_ifs <;> norm_num
    unfold insOf; rw [ite_eq_right this]; exact List.mem_range.2 s.2

include hL hN hW0 hsafe in
/-- products of cone members have nonnegative entries in the columns of state 0 and, at the end, of the final state -/
theorem cone_nonneg (k : ℕ) (hk : k ≤ L + 1) (y : Fin 20) (hy : y.val = 0 ∨ (y = 19 ∧ k = L + 1)) (g : ℕ → S58.Mat)
    (hg : ∀ c < k, InCone (GS (tierType true (L + 1) c) (N c : ℝ) W) (g c)) : 0 ≤ prodFrom g 0 k 1 y := by
  refine entry_nonneg_of_inCone _ _ (prodFrom_cone _ _ k hg) _ _ ?_
  rintro G ⟨g', hg', rfl⟩
  have hc : ∀ c, ∃ i, i < EL.LGen.cntOf (tierType true (L + 1) c) ∧ (c < k → g' c = EL.Deriv.mat (letterOf (tierType true (L + 1) c) i) (N c : ℝ) W) := by
    intro c
    by_cases h : c < k
    · obtain ⟨i, hi, he⟩ := hg' c h
      have := List.all_eq_true.1 (gens_lt _ (tierType_lt true (L + 1) c)) _ hi
      exact ⟨i, by simpa using this, fun _ => he⟩
    · refine ⟨0, ?_, fun h' => absurd h' h⟩
      have := tierType_lt true (L + 1) c
      interval_cases tierType true (L + 1) c <;> decide
  choose w hw1 hw2 using hc
  have hv : Valid true (L + 1) w := by
    exact ⟨by omega, fun _ => by omega, fun c _ => hw1 c⟩
  have e : prodFrom g' 0 k = prodFrom (tierMat true (L + 1) N W w) 0 k :=
    prodFrom_congr _ _ 0 0 k (fun u hu => by rw [zero_add, hw2 u hu]; rfl)
  rw [e]
  rcases hy with hy | ⟨rfl, rfl⟩
  · exact lo_nonneg true (L + 1) N W w hv hN hW0 0 k (by omega) 1 y (by rw [hy]; decide)
  · exact hsafe w hv

theorem sels_nil {β : Type} (Qs : List (Sp β)) : [] ∈ sels Qs := by
  induction Qs with
  | nil => simp [sels]
  | cons q qs ih => simp [sels, ih]
theorem sels_one {β : Type} (Qs : List (Sp β)) (q : Sp β) (hq : q ∈ Qs) : [(q, 1)] ∈ sels Qs := by
  induction Qs with
  | nil => simp at hq
  | cons q' qs ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [sels, sels_nil]
    · simp [sels, ih hq]
/-- a K complex twice and a later P complex once -/
theorem sels_two {β : Type} (Qa Qb : List (Sp β)) (q q' : Sp β) (hq : q ∈ Qa) (hq' : q' ∈ Qb) (hc : cpx q.1 = true) :
    [(q, 2), (q', 1)] ∈ sels (Qa ++ Qb) := by
  induction Qa with
  | nil => simp at hq
  | cons a Qa ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · have := sels_one (Qa ++ Qb) q' (List.mem_append_right _ hq')
      simp [sels, hc, this]
    · have := ih hq
      simp [sels, this]

include hL hN hsafe hW0 hP hk hw in
/-- the entry of a product of tiers is at least that of one selection per tier -/
theorem prod_sel (k : ℕ) (hkL : k ≤ L + 1) (y : Fin 20) (hy : y.val = 0 ∨ (y = 19 ∧ k = L + 1)) (sl : ∀ c, List (Sp (HP (N c) (C c)) × ℕ))
    (hsl : ∀ c < k, sl c ∈ sels (Qs c)) :
    prodFrom (fun c => selW (sl c) • TT (tierType true (L + 1) c)
      (sq (tierType true (L + 1) c) hpos (P c) W (sl c) unit)) 0 k 1 y ≤
      prodFrom (tM L N W P Qs) 0 k 1 y := by
  have hsplit : ∀ c, ∃ R : S58.Mat, c < k → InCone (GS (tierType true (L + 1) c) (N c : ℝ) W) R ∧
      tM L N W P Qs c = selW (sl c) • TT (tierType true (L + 1) c)
        (sq (tierType true (L + 1) c) hpos (P c) W (sl c) unit) + R := by
    intro c
    by_cases h : c < k
    · obtain ⟨R, h1, h2⟩ := tier_split (hN c) (tierType true (L + 1) c) (tierType_lt true (L + 1) c) W (hW0 c (by omega)) (C c) (P c) (hP c (by omega))
        (Qs c) (hk c (by omega)) (hw c (by omega)) (sl c) (hsl c h)
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose R hR using hsplit
  have hsel : ∀ c < k, InCone (GS (tierType true (L + 1) c) (N c : ℝ) W) (selW (sl c) • TT (tierType true (L + 1) c)
        (sq (tierType true (L + 1) c) hpos (P c) W (sl c) unit)) := fun c hc =>
    cone_smul _ (selW_nonneg (Qs c) (hw c (by omega)) _ (hsl c hc)) _
      (sel_cone (hN c) _ (tierType_lt true (L + 1) c) W (hW0 c (by omega)) (C c) (P c) (hP c (by omega)) _ (sels_ok _ (Qs c) (hk c (by omega)) _ (hsl c hc)))
  refine prod_lower (fun c => GS (tierType true (L + 1) c) (N c : ℝ) W) k y _ _ R (fun c hc => (hR c hc).2) (fun c hc => ?_) hsel
    (fun c hc => (hR c hc).1) (fun g hg => cone_nonneg L hL N hN W hsafe hW0 k hkL y hy g hg)
  rw [(hR c hc).2]
  exact cone_add _ _ (hsel c hc) (hR c hc).1

theorem mul_col (A B : S58.Mat) (y z : Fin 20) (b : ℝ) (h : ∀ s : Fin 20, B s y = if s = z then b else 0) : (A * B) 1 y = A 1 z * b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single z (fun s _ hs => by rw [h, ite_eq_right hs, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), h,
    ite_eq_left rfl]

theorem pos_diff {n : ℕ} {c : Row} (b b' : HP n c) : -(n : ℝ) ≤ (hpos b).1 - (hpos b').1 := by
  obtain ⟨a1, a2, a3⟩ := b.2; obtain ⟨b1, b2, b3⟩ := b'.2
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2 a3 b1 b2 b3
  simp only [hpos]; linarith

include hL hN hsafe hW0 hP hk hw hform in
/-- **the inner cuts** -/
theorem vec_pos0 (t : ℕ) (ht : t < L) : 0 < vec (tA L N W P Qs) L t 0 := by
  obtain ⟨t0, tL, tm⟩ := tt_vals L hL
  rw [vec_prod L hL N W C P Qs t ht.le 0 (by norm_num)]
  have hq : ∀ c, ∃ q : Sp (HP (N c) (C c)), c ≤ L → q ∈ Qs c ∧ q.1 = 0 ∧ 0 < q.2.2 := by
    intro c; by_cases h : c ≤ L
    · obtain ⟨q, h1, h2, h3⟩ := hform c h; exact ⟨q, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, HP.o _ _, 0), fun h' => absurd h' h⟩
  choose q hq using hq
  let sl : ∀ c, List (Sp (HP (N c) (C c)) × ℕ) := fun c => if c = t then [] else [(q c, 1)]
  refine lt_of_lt_of_le ?_ (prod_sel L hL N hN W hsafe hW0 C P hP Qs hk hw (t + 1) (by omega) ⟨0, by norm_num⟩ (Or.inl rfl) sl (fun c hc => by
    simp only [sl]; split_ifs
    · exact sels_nil _
    · exact sels_one _ _ (hq c (by omega)).1))
  set M : ℕ → S58.Mat := fun c => selW (sl c) • TT (tierType true (L + 1) c)
      (sq (tierType true (L + 1) c) hpos (P c) W (sl c) unit) with hM
  have hsel : ∀ c < t, sl c = [(q c, 1)] := fun c hc => by simp only [sl]; rw [ite_eq_right (by omega)]
  -- forms up to the tier t - 1
  have h1 : ∀ c, c ≤ t → 0 < prodFrom M 0 c 1 1 := by
    intro c
    induction c with
    | zero => intro _; simp [prodFrom]
    | succ c ih =>
      intro hc
      have hqc := hq c (by omega)
      have hs := hsel c (by omega)
      have hwt : selW (sl c) = (q c).2.2 := by rw [hs]; simp [selW]
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        have : prodFrom M 0 1 1 1 = (q 0).2.2 := by
          simp only [prodFrom, one_mul, zero_add, hM]
          show selW (sl 0) * TT _ _ 1 1 = _
          rw [hwt, hs, t0, sq_form 0 (by norm_num) _ _ W (q 0) hqc.2.1]
          simp only [TT]; rw [ite_eq_left (by decide)]
          show _ * ext 0 _ 1 1 = _
          rw [ext0_1, st_unit _ 2 (by norm_num) 2 (by norm_num)]; simp [formV_one]
        rw [this]; exact hqc.2.2
      · rw [prodFrom, zero_add, mul_col _ (M c) 1 1 ((q c).2.2) (fun s => ?_)]
        · exact mul_pos (ih (by omega)) hqc.2.2
        · show selW (sl c) * TT _ _ s 1 = _
          rw [hwt, hs, tm c h0 (by omega), sq_form 1 (by norm_num) _ _ W (q c) hqc.2.1]
          simp only [TT]; rw [ite_eq_left (show s.val ∈ insOf 1 from List.mem_range.2 s.2)]
          show _ * ext 1 _ s.val 1 = _
          rw [form_1 _ (formV_one _ _ _) s.val s.2]
          by_cases h : s = 1
          · subst h; simp
          · have : s.val ≠ 1 := fun h' => h (Fin.ext h')
            simp [h, this]
  have hsl : sl t = [] := by simp [sl]
  have hwt : selW (sl t) = 1 := by rw [hsl]; simp [selW]
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    simp only [prodFrom, one_mul, zero_add, hM]
    show 0 < selW (sl 0) * TT _ _ 1 _
    rw [hwt, hsl, t0]
    simp only [TT]; rw [ite_eq_left (by decide)]
    show 0 < 1 * ext 0 unit 1 0
    rw [ext0_0]; simp [unit]
  · rw [prodFrom, zero_add, mul_col _ (M t) ⟨0, by norm_num⟩ 1 1 (fun s => ?_)]
    · rw [mul_one]; exact h1 t le_rfl
    · show selW (sl t) * TT _ _ s _ = _
      rw [hwt, hsl, tm t h0 ht]
      simp only [TT]; rw [ite_eq_left (show s.val ∈ insOf 1 from List.mem_range.2 s.2)]
      show 1 * ext 1 unit s.val 0 = _
      rw [empty_0 s.val s.2]
      by_cases h : s = 1
      · subst h; simp
      · have : s.val ≠ 1 := fun h' => h (Fin.ext h')
        simp [h, this]

include hL hN hsafe hW0 hP hk hw hform hfirst in
/-- **the final state** -/
theorem vec_pos19 : 0 < vec (tA L N W P Qs) L L 19 := by
  obtain ⟨t0, tL, tm⟩ := tt_vals L hL
  rw [vec_prod L hL N W C P Qs L le_rfl 19 (by norm_num)]
  have hq : ∀ c, ∃ q : Sp (HP (N c) (C c)), c ≤ L → q ∈ Qs c ∧ q.1 = 0 ∧ 0 < q.2.2 := by
    intro c; by_cases h : c ≤ L
    · obtain ⟨q, h1, h2, h3⟩ := hform c h; exact ⟨q, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, HP.o _ _, 0), fun h' => absurd h' h⟩
  choose q hq using hq
  obtain ⟨p, p', hpp, hp1, hp3, hpw, hpw'⟩ := hfirst
  let sl : ∀ c, List (Sp (HP (N c) (C c)) × ℕ) := fun c => if h : c = 0 then h ▸ [(p, 2), (p', 1)] else [(q c, 1)]
  have hs0 : sl 0 = [(p, 2), (p', 1)] := rfl
  have hsc : ∀ c, 1 ≤ c → sl c = [(q c, 1)] := fun c hc => by simp only [sl]; rw [dite_eq_right (by omega)]
  refine lt_of_lt_of_le ?_ (prod_sel L hL N hN W hsafe hW0 C P hP Qs hk hw (L + 1) le_rfl ⟨19, by norm_num⟩ (Or.inr ⟨rfl, rfl⟩) sl (fun c hc => by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; rw [hs0]; exact hpp
    · rw [hsc c h0]; exact sels_one _ _ (hq c (by omega)).1))
  set M : ℕ → S58.Mat := fun c => selW (sl c) • TT (tierType true (L + 1) c)
      (sq (tierType true (L + 1) c) hpos (P c) W (sl c) unit) with hM
  have h1 : ∀ c, 1 ≤ c → c ≤ L + 1 → 0 < prodFrom M 0 c 1 19 := by
    intro c hc1
    induction c, hc1 using Nat.le_induction with
    | base =>
      intro _
      simp only [prodFrom, one_mul, zero_add, hM]
      show 0 < selW (sl 0) * TT _ _ 1 19
      rw [hs0, t0]
      simp only [TT]; rw [ite_eq_left (by decide)]
      show 0 < _ * ext 0 _ 1 19
      rw [first_val _ _ W p p' hp1 hp3]
      have hd := pos_diff p.2.1 p'.2.1
      have hn : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
      have hw00 := hW0 0 (by omega)
      have hW1 : 1 ≤ W := by linarith
      refine mul_pos (by simp only [selW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; positivity) (mul_pos (by linarith) (by linarith))
    | succ c hc1 ih =>
      intro hc
      have hqc := hq c (by omega)
      have hs := hsc c hc1
      have hwt : selW (sl c) = (q c).2.2 := by rw [hs]; simp [selW]
      rw [prodFrom, zero_add, mul_col _ (M c) 19 19 ((q c).2.2) (fun s => ?_)]
      · exact mul_pos (ih (by omega)) hqc.2.2
      · have hval : ∀ ty, ty < 3 → 1 ≤ ty → (selW (sl c) * TT ty (sq ty hpos (P c) W (sl c) unit) s 19 = if s = 19 then (q c).2.2 else 0) := by
          intro ty hty hty1
          rw [hwt, hs, sq_form ty hty _ _ W (q c) hqc.2.1]
          simp only [TT]
          rw [ite_eq_left (show s.val ∈ insOf ty by unfold insOf; rw [ite_eq_right (by omega)]; exact List.mem_range.2 s.2)]
          have h3 : ext ty (st (dl 1) (formV ty (hpos (q c).2.1) (P c)) unit) s.val 19 = if s.val = 19 then 1 else 0 := by
            rcases (show ty = 1 ∨ ty = 2 by omega) with rfl | rfl
            · exact form_19 _ (formV_one _ _ _) s.val s.2
            · rw [ext2_19 _ s.val s.2]; exact form_19 _ (formV_one _ _ _) s.val s.2
          show _ * ext ty _ s.val 19 = _
          rw [h3]
          by_cases h : s = 19
          · subst h; simp
          · have : s.val ≠ 19 := fun h' => h (Fin.ext h')
            simp [h, this]
        show selW (sl c) * TT _ _ s 19 = _
        refine hval _ (tierType_lt true (L + 1) c) ?_
        rcases Nat.lt_or_ge c L with h | h
        · rw [tm c hc1 h]
        · rw [show c = L by omega, tL]; norm_num
  exact h1 (L + 1) (by omega) le_rfl
end

end EL.Mn
