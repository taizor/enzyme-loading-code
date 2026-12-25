/-
  Phase 44: Lemma S52 without global determinants, part 4: **the minors of a tier matrix are nonnegative combinations of
  the local letters at actual positions**.

  The tier matrix is A = Σ_q w_q (own column + W · carrier column), over the species q of the tier (forms, complexes, free
  parts).  Every rank-one term is one wedge step, so mn A is the sum over the selections of species (with multiplicity 1
  or 2) of products of steps (`mn_expand`).  The steps commute, products of more than four steps and products with a
  repeated law vanish, and what is left are the monomials of `EL.LGen.monomials` (one finite check, `words_ok`).
-/
import EnzymeLoadingLean.LetterTensor
import EnzymeLoadingLean.TierLink

set_option Elab.async false

namespace EL.Mn
open EL EL.LGen EL.TierLink

/-! ### the real columns of a species -/

def dl (r b : ℕ) : ℝ := if r = b then 1 else 0
/-- the row of a form at position p (κ = kap) -/
def formV (typ : ℕ) (p kap : Row) (b : ℕ) : ℝ :=
  if typ = 0 then dl 1 b + (p.1 - kap.1) * dl 2 b - (p.1 - kap.1) * dl 3 b
  else if typ = 1 then dl 1 b + (p.1 - kap.1) * dl 0 b + (p.2 - kap.2) * dl 2 b - ((p.1 - kap.1) + (p.2 - kap.2)) * dl 3 b
  else dl 1 b + (p.1 - 1) * dl 0 b + p.2 * dl 2 b - (p.1 + p.2) * dl 3 b
/-- the columns of a species of kind k at position p -/
def ocol (typ k : ℕ) (p kap : Row) : List RCol :=
  if k = 4 then [(dl 2, dl 2, 0)] else if k = 5 then [(dl 3, dl 3, 0)] else if k = 6 then [(dl 1, dl 1, 0)]
  else if k = 0 then [(dl 1, formV typ p kap, 0)]
  else [(fun b => dl 1 b + dl (route typ k) b, fun b => formV typ p kap b + dl (route typ k) b, 0),
    (dl (route typ k), dl (route typ k), 1)]

theorem cols_rc (typ k i : ℕ) (ht : typ < 3) (hi : i ≤ 3) (x : ℕ → ℝ) :
    (cols typ k i false).map (rc x) = ocol typ k (x (2 + 2 * i), x (3 + 2 * i)) (x 10, x 11) := by
  have h0 : kEval x (vP (yv i 0)) = x (2 + 2 * i) := kEval_vP _ _ (by unfold yv NV; omega)
  have h1 : kEval x (vP (yv i 1)) = x (3 + 2 * i) := by
    rw [kEval_vP _ _ (by unfold yv NV; omega)]; congr 1; unfold yv; ring
  have k0 : kEval x (vP (kv 0)) = x 10 := kEval_vP _ _ (by unfold kv NV; omega)
  have k1 : kEval x (vP (kv 1)) = x 11 := kEval_vP _ _ (by unfold kv NV; omega)
  have hm : kEval x [(-1, 0)] = -1 := by
    have := kEval_kneg x one; rw [kEval_one] at this; exact this
  have hf : coe (realRow x (formRow typ i false)) = formV typ (x (2 + 2 * i), x (3 + 2 * i)) (x 10, x 11) := by
    funext b
    interval_cases typ
    · simp only [formRow, dd, realRow, List.map_cons, List.map_nil, coe, List.sum_cons, List.sum_nil, kEval_one, kEval_kneg, kEval_padd,
        h0, k0, formV, dl, ite_true, show ((0 : ℕ) = 2) = False by simp, ite_false]
      generalize x (2 + 2 * i) = a; generalize x 10 = a'
      rcases b with _ | _ | _ | _ | b <;> simp <;> ring
    · simp only [formRow, dd, realRow, List.map_cons, List.map_nil, coe, List.sum_cons, List.sum_nil, kEval_one, kEval_kneg, kEval_padd,
        h0, h1, k0, k1, formV, dl, ite_true, show ((1 : ℕ) = 2) = False by simp, show ((1 : ℕ) = 0) = False by simp, ite_false]
      generalize x (2 + 2 * i) = a; generalize x 10 = a'; generalize x (3 + 2 * i) = c; generalize x 11 = c'
      rcases b with _ | _ | _ | _ | b <;> simp <;> ring
    · simp only [formRow, dd, realRow, List.map_cons, List.map_nil, coe, List.sum_cons, List.sum_nil, kEval_one, kEval_kneg, kEval_padd,
        h0, h1, hm, formV, dl, ite_true, show ((2 : ℕ) = 0) = False by simp, show ((2 : ℕ) = 1) = False by simp, ite_false, Bool.false_eq_true]
      generalize x (2 + 2 * i) = a; generalize x (3 + 2 * i) = c
      rcases b with _ | _ | _ | _ | b <;> simp <;> ring
  have he : ∀ r, coe (realRow x [(r, one)]) = dl r := fun r => by funext b; simp [coe, realRow, kEval_one, dl]
  have hl1 : ∀ r, coe (lawR [(r, 1)]) = dl r := fun r => by funext b; simp [coe, lawR, dl]
  have happ : ∀ u v : List (ℕ × ℝ), coe (u ++ v) = fun b => coe u b + coe v b := fun u v => by funext b; simp [coe]
  unfold cols ocol
  split_ifs
  · simp [rc, he, hl1]
  · simp [rc, he, hl1]
  · simp [rc, he, hl1]
  · simp [rc, hf, hl1]
  · simp only [List.map_cons, List.map_nil, rc, he, hl1]
    congr 1
    · refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · funext b; simp [coe, lawR, dl]
      · show coe (realRow x (formRow typ i false ++ [(route typ k, one)])) = _
        rw [show realRow x (formRow typ i false ++ [(route typ k, one)]) = realRow x (formRow typ i false) ++ realRow x [(route typ k, one)] by
          simp [realRow], happ, hf, he]

/-! ### linearity and commutation of the tensors -/

theorem tens_add (cs : List RCol) (g g' : ℕ → ℕ → ℝ) : tens cs (fun J J' => g J J' + g' J J') = fun J J' => tens cs g J J' + tens cs g' J J' := by
  induction cs generalizing g g' with
  | nil => rfl
  | cons c cs ih => show tens cs (st _ _ _) = _; rw [st_add, ih]; rfl
theorem tens_smul (cs : List RCol) (g : ℕ → ℕ → ℝ) (k : ℝ) : tens cs (fun J J' => k * g J J') = fun J J' => k * tens cs g J J' := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih => show tens cs (st _ _ _) = _; rw [st_smul, ih]; rfl
theorem tens_app (a b : List RCol) (g : ℕ → ℕ → ℝ) : tens (a ++ b) g = tens b (tens a g) := by simp [tens, List.foldl_append]
theorem tens_perm {a b : List RCol} (h : a.Perm b) (g : ℕ → ℕ → ℝ) : EqM (tens a g) (tens b g) := by
  induction h generalizing g with
  | nil => exact fun _ _ _ _ => rfl
  | cons c _ ih => exact ih _
  | swap c d l => exact tens_congr l _ _ (st_comm _ _ _ _ _)
  | trans _ _ ih1 ih2 => exact (ih1 g).trans (ih2 g)
theorem tens_zero (cs : List RCol) (g : ℕ → ℕ → ℝ) (h : EqM g (fun _ _ => 0)) : EqM (tens cs g) (fun _ _ => 0) := by
  refine (tens_congr cs _ _ h).trans (fun J _ J' _ => ?_)
  have := tens_smul cs (fun _ _ => 0) 0
  simp only [zero_mul] at this; rw [this]

/-- a tensor of n steps lives on masks with n bits -/
theorem st_deg (l r : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (d : ℕ) (h : ∀ J < 16, ∀ J' < 16, (bitsOf J).length ≠ d → g J J' = 0) :
    ∀ J < 16, ∀ J' < 16, (bitsOf J).length ≠ d + 1 → st l r g J J' = 0 := by
  intro J hJ J' hJ' hd
  have hb : ∀ J < 16, ∀ b ∈ bitsOf J, (bitsOf (J - 2 ^ b)).length + 1 = (bitsOf J).length := by decide
  unfold st wd
  refine List.sum_eq_zero (fun q hq => ?_)
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hq
  have h1 := hb J hJ b hbm
  have : ((bitsOf J').map (fun b_1 => (sgn (J' - 2 ^ b_1) b_1 : ℝ) * g (J - 2 ^ b) (J' - 2 ^ b_1) * r b_1)).sum = 0 := by
    refine List.sum_eq_zero (fun q hq => ?_)
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hq
    rw [h _ (lt_of_le_of_lt (Nat.sub_le _ _) hJ) _ (lt_of_le_of_lt (Nat.sub_le _ _) hJ') (by omega)]; ring
  show (sgn (J - 2 ^ b) b : ℝ) * ((bitsOf J').map (fun b_1 => (sgn (J' - 2 ^ b_1) b_1 : ℝ) * g (J - 2 ^ b) (J' - 2 ^ b_1) * r b_1)).sum * l b = 0
  rw [this]; ring
theorem tens_deg (cs : List RCol) (g : ℕ → ℕ → ℝ) (d : ℕ) (h : ∀ J < 16, ∀ J' < 16, (bitsOf J).length ≠ d → g J J' = 0) :
    ∀ J < 16, ∀ J' < 16, (bitsOf J).length ≠ d + cs.length → tens cs g J J' = 0 := by
  induction cs generalizing g d with
  | nil => simpa [tens] using h
  | cons c cs ih =>
    intro J hJ J' hJ' hd
    exact ih _ (d + 1) (st_deg _ _ g d h) J hJ J' hJ' (by simp only [List.length_cons] at hd; omega)
theorem tens_big (cs : List RCol) (h : 4 < cs.length) : EqM (tens cs unit) (fun _ _ => 0) := by
  intro J hJ J' hJ'
  have hb : ∀ J < 16, (bitsOf J).length ≤ 4 := by decide
  refine tens_deg cs unit 0 (fun J hJ J' _ hd => ?_) J hJ J' hJ' (by have := hb J hJ; omega)
  unfold unit; rw [ite_eq_right]; rintro ⟨rfl, -⟩; exact hd (by decide)

/-! ### selections -/

/-- a species: kind, position block, weight -/
abbrev Sp (β : Type) := ℕ × β × ℝ
def cpx (k : ℕ) : Bool := 1 ≤ k && k ≤ 3

section
variable {β : Type} (typ : ℕ) (pos : β → Row) (kap : Row) (W : ℝ)

/-- the column choices of a selected species -/
def chs (q : Sp β × ℕ) : List (List RCol) :=
  let cs := ocol typ q.1.1 (pos q.1.2.1) kap
  if q.2 = 2 then [cs] else cs.map (fun c => [c])
/-- Σ over choices of W^fac · tensor -/
def cht (L : List (List RCol)) (g : ℕ → ℕ → ℝ) (J J' : ℕ) : ℝ := (L.map (fun cs => W ^ fcs cs * tens cs g J J')).sum
/-- the tensor of a selection -/
def sq (sel : List (Sp β × ℕ)) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := sel.foldl (fun g q => cht W (chs typ pos kap q) g) g

theorem cht_add (L : List (List RCol)) (g g' : ℕ → ℕ → ℝ) : cht W L (fun J J' => g J J' + g' J J') = fun J J' => cht W L g J J' + cht W L g' J J' := by
  funext J J'; unfold cht; rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro cs _; rw [tens_add]; ring
theorem cht_smul (L : List (List RCol)) (g : ℕ → ℕ → ℝ) (k : ℝ) : cht W L (fun J J' => k * g J J') = fun J J' => k * cht W L g J J' := by
  funext J J'; unfold cht; rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro cs _; rw [tens_smul]; ring
theorem cht_congr (L : List (List RCol)) (g g' : ℕ → ℕ → ℝ) (h : EqM g g') : EqM (cht W L g) (cht W L g') := by
  intro J hJ J' hJ'; unfold cht; congr 1; apply List.map_congr_left; intro cs _; rw [tens_congr cs g g' h J hJ J' hJ']
theorem sq_add (sel : List (Sp β × ℕ)) (g g' : ℕ → ℕ → ℝ) :
    sq typ pos kap W sel (fun J J' => g J J' + g' J J') = fun J J' => sq typ pos kap W sel g J J' + sq typ pos kap W sel g' J J' := by
  induction sel generalizing g g' with
  | nil => rfl
  | cons q sel ih => show sq typ pos kap W sel (cht W _ _) = _; rw [cht_add, ih]; rfl
theorem sq_smul (sel : List (Sp β × ℕ)) (g : ℕ → ℕ → ℝ) (k : ℝ) :
    sq typ pos kap W sel (fun J J' => k * g J J') = fun J J' => k * sq typ pos kap W sel g J J' := by
  induction sel generalizing g with
  | nil => rfl
  | cons q sel ih => show sq typ pos kap W sel (cht W _ _) = _; rw [cht_smul, ih]; rfl
theorem sq_congr (sel : List (Sp β × ℕ)) (g g' : ℕ → ℕ → ℝ) (h : EqM g g') : EqM (sq typ pos kap W sel g) (sq typ pos kap W sel g') := by
  induction sel generalizing g g' with
  | nil => exact h
  | cons q sel ih => exact ih _ _ (cht_congr W _ _ _ h)
theorem sq_zero (sel : List (Sp β × ℕ)) (g : ℕ → ℕ → ℝ) (h : EqM g (fun _ _ => 0)) : EqM (sq typ pos kap W sel g) (fun _ _ => 0) := by
  refine (sq_congr typ pos kap W sel _ _ h).trans (fun J _ J' _ => ?_)
  have := sq_smul typ pos kap W sel (fun _ _ => 0) 0
  simp only [zero_mul] at this; rw [this]

theorem fcs_app (a b : List RCol) : fcs (a ++ b) = fcs a + fcs b := by simp [fcs]
theorem fcs_perm {a b : List RCol} (h : a.Perm b) : fcs a = fcs b := (h.map _).sum_eq

/-- two sums of choices compose to the sum over pairs -/
theorem cht_cht (L M : List (List RCol)) (g : ℕ → ℕ → ℝ) (J J' : ℕ) :
    cht W M (cht W L g) J J' = (L.map (fun a => (M.map (fun b => W ^ fcs (a ++ b) * tens (a ++ b) g J J')).sum)).sum := by
  have h : ∀ L : List (List RCol), cht W M (cht W L g) J J' = (L.map (fun a => (M.map (fun b => W ^ fcs (a ++ b) * tens (a ++ b) g J J')).sum)).sum := by
    intro L
    induction L with
    | nil =>
      have := cht_smul W M (fun _ _ => 0) 0
      simp only [zero_mul] at this
      show cht W M (fun _ _ => 0) J J' = 0
      rw [this]
    | cons a L ih =>
      have e : cht W (a :: L) g = fun J J' => W ^ fcs a * tens a g J J' + cht W L g J J' := by funext J J'; simp [cht]
      rw [e, cht_add, cht_smul]
      simp only [List.map_cons, List.sum_cons, ← ih]
      congr 1
      unfold cht; rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro b _
      rw [fcs_app, pow_add, tens_app]; ring
  exact h L

theorem dsum_comm {α γ : Type} (L : List α) (M : List γ) (f : α → γ → ℝ) :
    (L.map (fun a => (M.map (f a)).sum)).sum = (M.map (fun b => (L.map (fun a => f a b)).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem cht_comm (L M : List (List RCol)) (g : ℕ → ℕ → ℝ) : EqM (cht W M (cht W L g)) (cht W L (cht W M g)) := by
  intro J hJ J' hJ'
  rw [cht_cht, cht_cht, dsum_comm]
  congr 1; apply List.map_congr_left; intro b _
  congr 1; apply List.map_congr_left; intro a _
  rw [fcs_perm (List.perm_append_comm : (a ++ b).Perm (b ++ a)), tens_perm (List.perm_append_comm : (a ++ b).Perm (b ++ a)) g J hJ J' hJ']

theorem sq_perm {a b : List (Sp β × ℕ)} (h : a.Perm b) (g : ℕ → ℕ → ℝ) : EqM (sq typ pos kap W a g) (sq typ pos kap W b g) := by
  induction h generalizing g with
  | nil => exact fun _ _ _ _ => rfl
  | cons c _ ih => exact ih _
  | swap c d l => exact sq_congr typ pos kap W l _ _ (cht_comm W _ _ _)
  | trans _ _ ih1 ih2 => exact (ih1 g).trans (ih2 g)

/-- the tensor of a selection as a sum over the choices of all its species -/
theorem sq_choices (sel : List (Sp β × ℕ)) (g : ℕ → ℕ → ℝ) (J J' : ℕ) :
    sq typ pos kap W sel g J J' = cht W ((prodL (sel.map (chs typ pos kap))).map List.flatten) g J J' := by
  induction sel generalizing g with
  | nil => simp [sq, cht, prodL, tens, fcs]
  | cons q sel ih =>
    show sq typ pos kap W sel (cht W (chs typ pos kap q) g) J J' = _
    rw [ih, cht_cht]
    simp only [List.map_cons, prodL, cht, List.map_flatMap, List.map_map]
    rw [sum_flatMap']
    congr 1

/-- total multiplicity -/
def mult (sel : List (Sp β × ℕ)) : ℕ := (sel.map (fun q => q.2)).sum
/-- multiplicity 1, or 2 for a complex -/
def selOK (sel : List (Sp β × ℕ)) : Prop := ∀ q ∈ sel, q.1.1 ∈ kindsOf typ ∧ (q.2 = 1 ∨ q.2 = 2 ∧ cpx q.1.1 = true)

theorem ocol_len (k : ℕ) (p : Row) (h : cpx k = true) : (ocol typ k p kap).length = 2 := by
  simp only [cpx, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold ocol; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem choice_len (sel : List (Sp β × ℕ)) (hs : selOK typ sel) : ∀ ch ∈ (prodL (sel.map (chs typ pos kap))).map List.flatten,
    ch.length = mult sel := by
  induction sel with
  | nil => simp [prodL, mult]
  | cons q sel ih =>
    intro ch hch
    simp only [List.map_cons, prodL, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map, Function.comp] at hch
    obtain ⟨a, ha, r, hr, rfl⟩ := hch
    have h1 := ih (fun q' h => hs q' (List.mem_cons_of_mem _ h)) r.flatten (List.mem_map.2 ⟨r, hr, rfl⟩)
    simp only [List.flatten_cons, List.length_append, h1, mult, List.map_cons, List.sum_cons, Nat.add_right_cancel_iff]
    unfold chs at ha
    rcases (hs q List.mem_cons_self).2 with h2 | ⟨h2, h3⟩
    · rw [ite_eq_right (by omega)] at ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha; simp [h2]
    · rw [ite_eq_left h2, List.mem_singleton] at ha
      rw [ha, ocol_len typ kap _ _ h3, h2]

theorem sq_big (sel : List (Sp β × ℕ)) (hs : selOK typ sel) (h : 4 < mult sel) : EqM (sq typ pos kap W sel unit) (fun _ _ => 0) := by
  intro J hJ J' hJ'
  rw [sq_choices]
  unfold cht
  refine List.sum_eq_zero (fun q hq => ?_)
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hq
  rw [tens_big ch (by rw [choice_len typ pos kap sel hs ch hch]; exact h) J hJ J' hJ', mul_zero]

theorem perm4 {α : Type} (a b c d : α) : [a, b, c, d].Perm [b, d, a, c] := by
  refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
  exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)

theorem pair_zero (r : ℕ) (c c' : RCol) (g : ℕ → ℕ → ℝ) : EqM (tens [c, (dl r, dl r, 1), c', (dl r, dl r, 1)] g) (fun _ _ => 0) := by
  have h1 : EqM (tens [(dl r, dl r, 1), (dl r, dl r, 1)] g) (fun _ _ => 0) := st_law_same (dl r) (dl r) (dl r) g
  refine (tens_perm (perm4 c _ c' _) g).trans ?_
  rw [show [((dl r, dl r, 1) : RCol), (dl r, dl r, 1), c, c'] = [((dl r, dl r, 1) : RCol), (dl r, dl r, 1)] ++ [c, c'] from rfl, tens_app]
  exact tens_zero [c, c'] _ h1

/-- two species with the same law: the selection vanishes -/
theorem sq_bad (q q' : Sp β × ℕ) (l : List (Sp β × ℕ)) (hk : q.1.1 = q'.1.1) (hm : q.2 = q'.2)
    (hk6 : q.1.1 ≤ 6)
    (h : (uniqK q.1.1 = true ∧ q.2 = 1) ∨ (cpx q.1.1 = true ∧ q.2 = 2)) (g : ℕ → ℕ → ℝ) :
    EqM (sq typ pos kap W (q :: q' :: l) g) (fun _ _ => 0) := by
  refine sq_zero typ pos kap W l _ (fun J hJ J' hJ' => ?_)
  show cht W (chs typ pos kap q') (cht W (chs typ pos kap q) g) J J' = 0
  rw [cht_cht]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ p, ∃ R f, ocol typ q.1.1 p kap = [(L, R, f)] := by
      simp only [uniqK, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      unfold ocol
      split_ifs with a b c d
      · exact ⟨_, fun p => ⟨_, _, rfl⟩⟩
      · exact ⟨_, fun p => ⟨_, _, rfl⟩⟩
      · exact ⟨_, fun p => ⟨_, _, rfl⟩⟩
      · exact ⟨_, fun p => ⟨_, _, rfl⟩⟩
      · omega
    obtain ⟨R, f, e⟩ := hL (pos q.1.2.1); obtain ⟨R', f', e'⟩ := hL (pos q'.1.2.1)
    unfold chs
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hk, e, e']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
    have := st_law_same L R' R g J hJ J' hJ'
    show W ^ _ * st L R' (st L R g) J J' + 0 + 0 = 0
    rw [this]; ring
  · obtain ⟨r, hr⟩ : ∃ r, ∀ p, ∃ c, ocol typ q.1.1 p kap = [c, (dl r, dl r, 1)] := by
      simp only [cpx, Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨route typ q.1.1, fun p => ⟨(fun b' => dl 1 b' + dl (route typ q.1.1) b', fun b' => formV typ p kap b' + dl (route typ q.1.1) b', 0), ?_⟩⟩
      unfold ocol; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨c, e⟩ := hr (pos q.1.2.1); obtain ⟨c', e'⟩ := hr (pos q'.1.2.1)
    have e1 : chs typ pos kap q = [[c, (dl r, dl r, 1)]] := by unfold chs; rw [ite_eq_left h2, e]
    have e2 : chs typ pos kap q' = [[c', (dl r, dl r, 1)]] := by unfold chs; rw [ite_eq_left (by omega), ← hk, e']
    rw [e1, e2]
    have z := pair_zero r c c' g J hJ J' hJ'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append, z]; ring

/-! ### the expansion of the minors -/

/-- the matrix of the species -/
def spA (Qs : List (Sp β)) (i j : ℕ) : ℝ :=
  (Qs.map (fun q => q.2.2 * ((ocol typ q.1 (pos q.2.1) kap).map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 j))).sum)).sum
def sels : List (Sp β) → List (List (Sp β × ℕ))
  | [] => [[]]
  | q :: qs => sels qs ++ (sels qs).map (fun l => (q, 1) :: l) ++ (if cpx q.1 then (sels qs).map (fun l => (q, 2) :: l) else [])
def selW (sel : List (Sp β × ℕ)) : ℝ := (sel.map (fun q => q.1.2.2 ^ q.2)).prod

theorem st_rsmul (l r : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (k : ℝ) (J J' : ℕ) : st l (fun j => k * r j) g J J' = k * st l r g J J' := by
  unfold st
  have h : ∀ a, wd (fun j => k * r j) (g a) J' = k * wd r (g a) J' := fun a => by
    unfold wd; rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro b _; ring
  simp only [h]; exact wd_smul l _ k J

/-- one species -/
theorem mn_species (q : Sp β) (hk : q.1 ≤ 6) (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ) (h : EqM (mn A) g) :
    EqM (mn (fun i j => A i j + q.2.2 * ((ocol typ q.1 (pos q.2.1) kap).map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 j))).sum))
      (fun J J' => g J J' + q.2.2 * cht W (chs typ pos kap (q, 1)) g J J' +
        (if cpx q.1 then q.2.2 ^ 2 * cht W (chs typ pos kap (q, 2)) g J J' else 0)) := by
  obtain ⟨k, b, w⟩ := q
  simp only at hk ⊢
  by_cases hc : cpx k = true
  · obtain ⟨l, r, r', e⟩ : ∃ l r r', ocol typ k (pos b) kap = [(l, r, 0), (dl r', dl r', 1)] := by
      simp only [cpx, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨fun b' => dl 1 b' + dl (route typ k) b', fun b' => formV typ (pos b) kap b' + dl (route typ k) b', route typ k, ?_⟩
      unfold ocol; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    intro J hJ J' hJ'
    have e1 : (fun i j => A i j + w * ((ocol typ k (pos b) kap).map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 j))).sum) =
        fun i j => (fun i j => A i j + l i * (fun j => w * r j) j) i j + dl r' i * (fun j => (w * W) * dl r' j) j := by
      funext i j; rw [e]; simp; ring
    rw [e1, mn_add _ _ _ J hJ J' hJ']
    beta_reduce
    rw [show mn (fun i j => A i j + l i * (w * r j)) J J' = _ from mn_add A l (fun j => w * r j) J hJ J' hJ', st_congr _ _ _ _ (mn_add A l (fun j => w * r j)) J hJ J' hJ', st_add]
    beta_reduce
    have hs : ∀ (l r : ℕ → ℝ), st l r (mn A) J J' = st l r g J J' := fun l r => st_congr l r _ _ h J hJ J' hJ'
    have e2 : st (dl r') (fun j => w * W * dl r' j) (st l (fun j => w * r j) (mn A)) J J' =
        w * W * (w * st (dl r') (dl r') (st l r g) J J') := by
      rw [st_rsmul, show st l (fun j => w * r j) (mn A) = fun J J' => w * st l r (mn A) J J' by funext J J'; exact st_rsmul _ _ _ _ _ _, st_smul]
      beta_reduce
      rw [st_congr _ _ _ _ (st_congr l r _ _ h) J hJ J' hJ']
    rw [e2, st_rsmul, st_rsmul, hs, hs, h J hJ J' hJ']
    simp only [hc, ite_true, chs, e, cht, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fcs, tens, List.foldl_cons, List.foldl_nil,
      show ((1 : ℕ) = 2) = False by simp, ite_false]
    ring
  · obtain ⟨l, r, e⟩ : ∃ l r, ocol typ k (pos b) kap = [(l, r, 0)] := by
      simp only [cpx, Bool.and_eq_true, decide_eq_true_eq] at hc
      unfold ocol
      split_ifs
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · omega
    intro J hJ J' hJ'
    have e1 : (fun i j => A i j + w * ((ocol typ k (pos b) kap).map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 j))).sum) =
        fun i j => A i j + l i * (fun j => w * r j) j := by funext i j; rw [e]; simp; ring
    rw [e1, mn_add _ _ _ J hJ J' hJ']
    beta_reduce
    rw [st_rsmul, st_congr l r _ _ h J hJ J' hJ', h J hJ J' hJ']
    simp only [hc, Bool.false_eq_true, ite_false, chs, e, cht, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fcs, tens, List.foldl_cons, List.foldl_nil,
      show ((1 : ℕ) = 2) = False by simp]
    ring

theorem expand_from (Qs : List (Sp β)) (hk : ∀ q ∈ Qs, q.1 ≤ 6) : ∀ (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ), EqM (mn A) g →
    EqM (mn (fun i j => A i j + spA typ pos kap W Qs i j))
      (fun J J' => ((sels Qs).map (fun sel => selW sel * sq typ pos kap W sel g J J')).sum) := by
  induction Qs with
  | nil => intro A g h J hJ J' hJ'; simp [spA, sels, selW, sq, h J hJ J' hJ']
  | cons q qs ih =>
    intro A g h
    have h1 := mn_species typ pos kap W q (hk q List.mem_cons_self) A g h
    have h2 := ih (fun q' h' => hk q' (List.mem_cons_of_mem _ h')) _ _ h1
    intro J hJ J' hJ'
    have e : (fun i j => A i j + spA typ pos kap W (q :: qs) i j) = fun i j => (fun i j => A i j + q.2.2 *
        ((ocol typ q.1 (pos q.2.1) kap).map (fun c => W ^ c.2.2 * (c.1 i * c.2.1 j))).sum) i j + spA typ pos kap W qs i j := by
      funext i j; simp [spA]; ring
    rw [e, h2 J hJ J' hJ']
    have key : ∀ sel : List (Sp β × ℕ), sq typ pos kap W sel (fun J J' => g J J' + q.2.2 * cht W (chs typ pos kap (q, 1)) g J J' +
        (if cpx q.1 then q.2.2 ^ 2 * cht W (chs typ pos kap (q, 2)) g J J' else 0)) J J' =
        sq typ pos kap W sel g J J' + q.2.2 * sq typ pos kap W ((q, 1) :: sel) g J J' +
          (if cpx q.1 then q.2.2 ^ 2 * sq typ pos kap W ((q, 2) :: sel) g J J' else 0) := by
      intro sel
      by_cases hc : cpx q.1 = true
      · simp only [hc, ite_true]
        rw [sq_add typ pos kap W sel (fun J J' => g J J' + q.2.2 * cht W (chs typ pos kap (q, 1)) g J J') _,
          sq_add typ pos kap W sel g _, sq_smul, sq_smul]; rfl
      · simp only [hc, Bool.false_eq_true, ite_false, add_zero]
        rw [sq_add typ pos kap W sel g _, sq_smul]; rfl
    simp only [key, sels, List.map_append, List.sum_append, List.map_map]
    by_cases hc : cpx q.1 = true
    · simp only [hc, ite_true, List.map_map, ← List.sum_map_add]
      congr 1; apply List.map_congr_left; intro sel _
      simp only [Function.comp, selW, List.map_cons, List.prod_cons, pow_one]; ring
    · simp only [hc, Bool.false_eq_true, ite_false, List.map_nil, List.sum_nil, add_zero, ← List.sum_map_add]
      congr 1; apply List.map_congr_left; intro sel _
      simp only [Function.comp, selW, List.map_cons, List.prod_cons, pow_one]; ring

/-- **the minors of the tier matrix as a sum over selections** -/
theorem mn_expand (Qs : List (Sp β)) (hk : ∀ q ∈ Qs, q.1 ≤ 6) :
    EqM (mn (spA typ pos kap W Qs)) (fun J J' => ((sels Qs).map (fun sel => selW sel * sq typ pos kap W sel unit J J')).sum) := by
  have := expand_from typ pos kap W Qs hk (fun _ _ => 0) unit mn_zero
  simpa using this
end

end EL.Mn
