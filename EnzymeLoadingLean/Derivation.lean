/-
  Phase 06 (B): H₀ and the 37 letter maps derived from the stored 20-state vertex letters of the exterior transfer
  (EL.TierDB, TIER_LETTER_DATABASE.json of v2.31), and the reachable U-ratio sets of the original transfer.

  * first tier: a first letter's row from the initial state f into the U states (f, e1, e2) is zero, or it is
    (1, y₁, y₂) with (y₁, y₂) one of the nine points of H₀, and every point occurs (`first_ok`);
  * middle tier: a middle letter's U → U block is zero, or it is the block of one of the 37 maps of EL.Letters.letterData
    (first row (1, a, b), diagonal g, no other entries) and the letter has no entry from a non-U state into a U state;
    every one of the 37 maps occurs (`mid_ok`);
  * hence, on words of the single-variable class (letters with a nonzero U block), the U part of the initial row of the
    20-state product is (1, y) with y in `Horig`, the U-ratio sets of the original transfer, and `Horig = Ht` (Phase 05).
  All identities are polynomial identities in (n, W), checked by the kernel; they hold for every n, W.
-/
import EnzymeLoadingLean.TierDBData
import EnzymeLoadingLean.Transfer20
import EnzymeLoadingLean.S64
import EnzymeLoadingLean.S88Fast

namespace EL.Deriv
open EL EL.S88 EL.Support EL.Letters EL.S64 Finset

abbrev Ent := List (Nat × Nat × List Nat)

/-! ### polynomial tools -/

/-- the polynomial of the entry (x → y) of a stored letter (sum over its listed entries) -/
def entryP (L : Ent) (x y : Nat) : Poly :=
  L.foldr (fun e acc => if e.1 == x && e.2.1 == y then decodeP e.2.2 ++ acc else acc) []

def pneg (p : Poly) : Poly := p.map (fun t => (-t.1, t.2))
def isZ (p : Poly) : Bool := allZero (norm p)
def same (p q : Poly) : Bool := isZ (p ++ pneg q)
def cst (c : Int) : Poly := [(c, [])]
/-- c₀ + c₁ n -/
def aff (c0 c1 : Int) : Poly := [(c0, []), (c1, [1])]

/-- the point (n, W) as a valuation: variable 0 = n, variable 1 = W (other variables 1; the data use only two) -/
def xs (n W : ℝ) : Nat → ℝ := fun i => if i = 0 then n else if i = 1 then W else 1

theorem eval_pneg (x : Nat → ℝ) (p : Poly) : Poly.eval x (pneg p) = -Poly.eval x p := by
  induction p with
  | nil => simp [pneg, Poly.eval]
  | cons t p ih => obtain ⟨c, e⟩ := t; simp only [pneg, List.map, Poly.eval] at ih ⊢; rw [ih]; push_cast; ring

theorem isZ_sound (x : Nat → ℝ) (p : Poly) (h : isZ p = true) : Poly.eval x p = 0 := by
  rw [← Poly.eval_norm]; exact Poly.eval_zero_of_allZero x _ h

theorem same_sound (x : Nat → ℝ) (p q : Poly) (h : same p q = true) : Poly.eval x p = Poly.eval x q := by
  have := isZ_sound x _ h; rw [Poly.eval_append, eval_pneg] at this; linarith

theorem eval_cst (x : Nat → ℝ) (c : Int) : Poly.eval x (cst c) = c := by simp [cst, Poly.eval, monoEval]
theorem eval_aff (n W : ℝ) (c0 c1 : Int) : Poly.eval (xs n W) (aff c0 c1) = c0 + c1 * n := by
  simp [aff, Poly.eval, monoEval, xs]

/-- the value of an entry -/
noncomputable def ev (L : Ent) (n W : ℝ) (x y : Nat) : ℝ := Poly.eval (xs n W) (entryP L x y)

theorem ev_zero_of (L : Ent) (n W : ℝ) (x y : Nat)
    (h : ∀ e ∈ L, e.1 = x → e.2.1 = y → isZ (decodeP e.2.2) = true) : ev L n W x y = 0 := by
  unfold ev
  induction L with
  | nil => simp [entryP, Poly.eval]
  | cons e L ih =>
    simp only [entryP, List.foldr] at ih ⊢
    split_ifs with he
    · simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [Poly.eval_append, isZ_sound _ _ (h e List.mem_cons_self he.1 he.2),
        ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]; ring
    · exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-! ### the checks on the stored letters -/

/-- the nine points of H₀ as polynomials in n (same order as EL.Support.H0) -/
def ptsP : List (Poly × Poly) :=
  [(aff 0 0, aff 0 0), (aff 0 1, aff 0 (-1)), (aff 0 (-1), aff 0 1), (aff 1 0, aff 0 0), (aff 0 0, aff 1 0),
   (aff 1 1, aff 0 (-1)), (aff 0 (-1), aff 1 1), (aff 1 (-1), aff 0 1), (aff 0 1, aff 1 (-1))]

def rowZero (L : Ent) : Bool := isZ (entryP L 1 1) && isZ (entryP L 1 2) && isZ (entryP L 1 3)
def rowPt (L : Ent) (p : Poly × Poly) : Bool :=
  same (entryP L 1 1) (cst 1) && same (entryP L 1 2) p.1 && same (entryP L 1 3) p.2

/-- **H0-DERIVATION (data)**: every first letter has a zero U row from f, or the row (1, p) with p a point of H₀; every
point occurs -/
def firstOK : Bool :=
  TierDB.firstL.all (fun L => rowZero L || ptsP.any (rowPt L)) && ptsP.all (fun p => TierDB.firstL.any (fun L => rowPt L p))

theorem first_ok : firstOK = true := by decide +kernel

def uuZero (L : Ent) : Bool := [1, 2, 3].all (fun x => [1, 2, 3].all (fun y => isZ (entryP L x y)))

/-- the U block of L is the block of the map d: first row (1, a, b), diagonal (g, g), no other entries -/
def dataMatch (L : Ent) (d : LData) : Bool :=
  same (entryP L 1 1) (cst 1) && isZ (entryP L 2 1) && isZ (entryP L 3 1) && isZ (entryP L 2 3) && isZ (entryP L 3 2) &&
  same (entryP L 2 2) (aff d.gc d.gn) && same (entryP L 3 3) (aff d.gc d.gn) && same (entryP L 1 2) (aff d.ac d.an) &&
  same (entryP L 1 3) (aff d.bc d.bn)

def isUn (y : Nat) : Bool := y == 1 || y == 2 || y == 3

/-- no entry from a non-U state into a U state -/
def noInflow (L : Ent) : Bool := L.all (fun e => !isUn e.2.1 || isUn e.1 || isZ (decodeP e.2.2))

/-- **LETTER37-DERIVATION and LOCAL-TRANSFER-COVERAGE (data)**: every middle letter has a zero U block, or the block of
one of the 37 maps and no inflow into U; every one of the 37 maps occurs -/
def midOK : Bool :=
  TierDB.midL.all (fun L => uuZero L || (letterData.any (dataMatch L) && noInflow L)) &&
    letterData.all (fun d => TierDB.midL.any (fun L => dataMatch L d && noInflow L))

theorem mid_ok : midOK = true := by decide +kernel

/-! ### the U-ratio sets of the original transfer -/

/-- the single-variable class: first letters with a nonzero U row, middle letters with a nonzero U block -/
def classFirst : List Ent := TierDB.firstL.filter (fun L => !rowZero L)
def classMid : List Ent := TierDB.midL.filter (fun L => !uuZero L)

/-- the action of a middle letter on (1, y): the U components e1, e2 of (1, y₁, y₂) · B -/
noncomputable def blockMap (L : Ent) (n W : ℝ) (v : Row) : Row :=
  (ev L n W 1 2 + v.1 * ev L n W 2 2 + v.2 * ev L n W 3 2, ev L n W 1 3 + v.1 * ev L n W 2 3 + v.2 * ev L n W 3 3)

/-- **the U-ratio sets of the original transfer** (sizes n_0, n_1, ..., W arbitrary) -/
noncomputable def Horig (n : ℕ → ℝ) (W : ℝ) : ℕ → Finset Row
  | 0 => (classFirst.map (fun L => (ev L (n 0) W 1 2, ev L (n 0) W 1 3))).toFinset
  | t + 1 => (classMid.map (fun L => (Horig n W t).image (blockMap L (n (t + 1)) W))).foldr (· ∪ ·) ∅

theorem mem_foldr_union {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β) (v : β) :
    v ∈ (l.map f).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, v ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem dataMatch_sound (L : Ent) (d : LData) (h : dataMatch L d = true) (n W : ℝ) :
    blockMap L n W = (letAff d n).app ∧ ev L n W 1 1 = 1 ∧ ev L n W 2 1 = 0 ∧ ev L n W 3 1 = 0 := by
  simp only [dataMatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h11, h21⟩, h31⟩, h23⟩, h32⟩, h22⟩, h33⟩, h12⟩, h13⟩ := h
  have e11 := same_sound (xs n W) _ _ h11; have e22 := same_sound (xs n W) _ _ h22
  have e33 := same_sound (xs n W) _ _ h33; have e12 := same_sound (xs n W) _ _ h12
  have e13 := same_sound (xs n W) _ _ h13
  have z21 := isZ_sound (xs n W) _ h21; have z31 := isZ_sound (xs n W) _ h31
  have z23 := isZ_sound (xs n W) _ h23; have z32 := isZ_sound (xs n W) _ h32
  rw [eval_cst] at e11; rw [eval_aff] at e22 e33 e12 e13
  refine ⟨?_, by unfold ev; rw [e11]; simp, by unfold ev; rw [z21], by unfold ev; rw [z31]⟩
  funext v
  simp only [blockMap, ev, e22, e33, e12, e13, z23, z32, letAff, scal, Aff.app, gR, vR]
  ext <;> simp <;> ring

theorem rowPt_sound (L : Ent) (p : Poly × Poly) (h : rowPt L p = true) (n W : ℝ) :
    ev L n W 1 1 = 1 ∧ ev L n W 1 2 = Poly.eval (xs n W) p.1 ∧ ev L n W 1 3 = Poly.eval (xs n W) p.2 := by
  simp only [rowPt, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := same_sound (xs n W) _ _ h1; rw [eval_cst] at this
  exact ⟨by unfold ev; rw [this]; simp, same_sound _ _ _ h2, same_sound _ _ _ h3⟩

theorem ptsP_H0 (n0 W : ℝ) : ∀ p ∈ ptsP, (Poly.eval (xs n0 W) p.1, Poly.eval (xs n0 W) p.2) ∈ H0 n0 := by
  intro p hp
  simp only [ptsP, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [eval_aff, H0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> push_cast <;> ring_nf <;> simp

theorem H0_ptsP (n0 W : ℝ) : ∀ v ∈ H0 n0, ∃ p ∈ ptsP, v = (Poly.eval (xs n0 W) p.1, Poly.eval (xs n0 W) p.2) := by
  intro v hv
  simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(aff 0 0, aff 0 0), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 0 1, aff 0 (-1)), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 0 (-1), aff 0 1), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 1 0, aff 0 0), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 0 0, aff 1 0), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 1 1, aff 0 (-1)), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 0 (-1), aff 1 1), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 1 (-1), aff 0 1), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩
  · exact ⟨(aff 0 1, aff 1 (-1)), by simp [ptsP], by simp only [eval_aff]; push_cast; ext <;> simp <;> ring⟩

theorem rowPt_not_rowZero (L : Ent) (p : Poly × Poly) (h : rowPt L p = true) : rowZero L = false := by
  by_contra hz
  simp only [Bool.not_eq_false, rowZero, Bool.and_eq_true] at hz
  have z := isZ_sound (xs 1 0) _ hz.1.1
  have := (rowPt_sound L p h 1 0).1; unfold ev at this; rw [z] at this; norm_num at this

theorem dataMatch_not_uuZero (L : Ent) (d : LData) (h : dataMatch L d = true) : uuZero L = false := by
  by_contra hz
  simp only [Bool.not_eq_false] at hz
  have hz' : isZ (entryP L 1 1) = true := by simp [uuZero] at hz; exact hz.1.1
  have z := isZ_sound (xs 1 0) _ hz'
  have := (dataMatch_sound L d h 1 0).2.1; unfold ev at this; rw [z] at this; norm_num at this

/-- the index of a map of letterData -/
theorem exists_index (d : LData) (hd : d ∈ letterData) : ∃ i : Fin 37, L i = d := by
  obtain ⟨j, hj⟩ := List.get_of_mem hd
  exact ⟨j.cast length_letterData, by rw [← hj]; rfl⟩

/-- **REACHABLE-SET-TRANSFER**: the U-ratio sets of the original transfer are the sets of Phase 05, for every t -/
theorem Horig_eq (n : ℕ → ℝ) (W : ℝ) : ∀ t, Horig n W t = Ht n t
  | 0 => by
    have hf := first_ok
    simp only [firstOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hf
    obtain ⟨h1, h2⟩ := hf
    ext v
    simp only [Horig, Ht, List.mem_toFinset, List.mem_map, classFirst, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨L, ⟨hL, hz⟩, rfl⟩
      rcases h1 L hL with h | ⟨p, hp, hpt⟩
      · rw [h] at hz; exact absurd hz (by decide)
      · obtain ⟨-, e2, e3⟩ := rowPt_sound L p hpt (n 0) W
        rw [e2, e3]; exact ptsP_H0 (n 0) W p hp
    · intro hv
      obtain ⟨p, hp, rfl⟩ := H0_ptsP (n 0) W v hv
      obtain ⟨L, hL, hpt⟩ := h2 p hp
      obtain ⟨-, e2, e3⟩ := rowPt_sound L p hpt (n 0) W
      exact ⟨L, ⟨hL, rowPt_not_rowZero L p hpt⟩, by rw [e2, e3]⟩
  | t + 1 => by
    have hm := mid_ok
    simp only [midOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hm
    obtain ⟨h1, h2⟩ := hm
    have ih := Horig_eq n W t
    ext v
    simp only [Horig, Ht, mem_foldr_union, classMid, List.mem_filter, Bool.not_eq_true', mem_biUnion, mem_univ,
      true_and, mem_image, ih]
    constructor
    · rintro ⟨M, ⟨hM, hz⟩, y, hy, rfl⟩
      rcases h1 M hM with h | ⟨⟨d, hd, hdm⟩, -⟩
      · rw [h] at hz; exact absurd hz (by decide)
      · obtain ⟨i, rfl⟩ := exists_index d hd
        exact ⟨i, y, hy, by rw [(dataMatch_sound M (L i) hdm (n (t + 1)) W).1]⟩
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨M, hM, hdm, -⟩ := h2 (L i) (List.get_mem _ _)
      exact ⟨M, ⟨hM, dataMatch_not_uuZero M (L i) hdm⟩, y, hy, by rw [(dataMatch_sound M (L i) hdm (n (t + 1)) W).1]⟩

/-! ### the 20-state products -/

/-- the real 20 × 20 matrix of a stored letter at (n, W) (entry x → y) -/
noncomputable def mat (L : Ent) (n W : ℝ) : Matrix (Fin 20) (Fin 20) ℝ := fun x y => ev L n W x.val y.val

/-- the initial row after the first letter F and the middle letters ws (listed from the last tier back): tier k + 1
uses the size n (k + 1) -/
noncomputable def rowR (n : ℕ → ℝ) (W : ℝ) (F : Ent) : List Ent → (Fin 20 → ℝ)
  | [] => fun y => mat F (n 0) W 1 y
  | M :: ws => Matrix.vecMul (rowR n W F ws) (mat M (n (ws.length + 1)) W)

/-- ... which is the initial row of the matrix product of the word -/
noncomputable def prodR (n : ℕ → ℝ) (W : ℝ) (F : Ent) : List Ent → Matrix (Fin 20) (Fin 20) ℝ
  | [] => mat F (n 0) W
  | M :: ws => prodR n W F ws * mat M (n (ws.length + 1)) W

theorem rowR_eq (n : ℕ → ℝ) (W : ℝ) (F : Ent) : ∀ ws, rowR n W F ws = prodR n W F ws 1
  | [] => rfl
  | M :: ws => by
    simp only [rowR, prodR, rowR_eq n W F ws]
    funext y; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]

theorem noInflow_sound (M : Ent) (h : noInflow M = true) (x W : ℝ) (a b : Fin 20) (hb : isUn b.val = true)
    (ha : isUn a.val = false) : mat M x W a b = 0 := by
  apply ev_zero_of; intro e he h1 h2
  have := List.all_eq_true.1 h e he
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with (h3 | h3) | h3
  · rw [h2] at h3; rw [h3] at hb; exact absurd hb (by decide)
  · rw [h1] at h3; rw [h3] at ha; exact absurd ha (by decide)
  · exact h3

/-- one step on the U part of a row: if r_f = 1 and (r_e1, r_e2) = y, then after a class letter the row has f = 1 and
U ratios blockMap y (non-U states of the row do not enter) -/
theorem row_step (M : Ent) (d : LData) (hdm : dataMatch M d = true) (hin : noInflow M = true) (x W : ℝ)
    (r : Fin 20 → ℝ) (y : Row) (h1 : r 1 = 1) (h2 : r 2 = y.1) (h3 : r 3 = y.2) :
    Matrix.vecMul r (mat M x W) 1 = 1 ∧
      (Matrix.vecMul r (mat M x W) 2, Matrix.vecMul r (mat M x W) 3) = blockMap M x W y := by
  have key : ∀ b : Fin 20, isUn b.val = true →
      Matrix.vecMul r (mat M x W) b = r 1 * mat M x W 1 b + r 2 * mat M x W 2 b + r 3 * mat M x W 3 b := by
    intro b hb
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ ({1, 2, 3} : Finset (Fin 20)))]
    · simp [Finset.sum_insert, Finset.sum_singleton]; ring
    · intro a _ ha
      have : isUn a.val = false := by
        revert ha; revert a; decide
      rw [noInflow_sound M hin x W a b hb this, mul_zero]
  obtain ⟨-, e11, e21, e31⟩ := dataMatch_sound M d hdm x W
  have v1 : ((1 : Fin 20) : Nat) = 1 := rfl
  have v2 : ((2 : Fin 20) : Nat) = 2 := rfl
  have v3 : ((3 : Fin 20) : Nat) = 3 := rfl
  refine ⟨?_, ?_⟩
  · rw [key 1 rfl, h1, h2, h3]; simp only [mat, v1, v2, v3]; rw [e11, e21, e31]; ring
  · rw [key 2 rfl, key 3 rfl, h1, h2, h3]; simp only [mat, blockMap, v1, v2, v3]; ext <;> simp <;> ring

/-- **the U ratios of the 20-state products are the reachable sets**: for a word of the single-variable class, the
initial row of the product has f entry 1 and U ratios in Horig (hence in Ht) -/
theorem word_ratio (n : ℕ → ℝ) (W : ℝ) (F : Ent) (hF : F ∈ classFirst) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ classMid) →
      rowR n W F ws 1 = 1 ∧ (rowR n W F ws 2, rowR n W F ws 3) ∈ Horig n W ws.length
  | [], _ => by
    have hf := first_ok
    simp only [firstOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hf
    simp only [classFirst, List.mem_filter, Bool.not_eq_true'] at hF
    rcases hf.1 F hF.1 with h | ⟨p, hp, hpt⟩
    · rw [h] at hF; exact absurd hF.2 (by decide)
    · obtain ⟨e1, -, -⟩ := rowPt_sound F p hpt (n 0) W
      refine ⟨e1, ?_⟩
      show _ ∈ Horig n W 0
      simp only [Horig, List.mem_toFinset, List.mem_map]
      exact ⟨F, by simp only [classFirst, List.mem_filter]; exact ⟨hF.1, by rw [hF.2]; rfl⟩, rfl⟩
  | M :: ws, hws => by
    obtain ⟨ih1, ih2⟩ := word_ratio n W F hF ws (fun M' h' => hws M' (List.mem_cons_of_mem _ h'))
    have hM := hws M List.mem_cons_self
    have hm := mid_ok
    simp only [midOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hm
    simp only [classMid, List.mem_filter, Bool.not_eq_true'] at hM
    rcases hm.1 M hM.1 with h | ⟨⟨d, -, hdm⟩, hin⟩
    · rw [h] at hM; exact absurd hM.2 (by decide)
    · obtain ⟨s1, s2⟩ := row_step M d hdm hin (n (ws.length + 1)) W (rowR n W F ws)
        (rowR n W F ws 2, rowR n W F ws 3) ih1 rfl rfl
      refine ⟨s1, ?_⟩
      simp only [rowR, List.length_cons]
      rw [s2]
      simp only [Horig, mem_foldr_union, mem_image]
      exact ⟨M, by simp only [classMid, List.mem_filter]; exact ⟨hM.1, by rw [hM.2]; rfl⟩, _, ih2, rfl⟩

end EL.Deriv
