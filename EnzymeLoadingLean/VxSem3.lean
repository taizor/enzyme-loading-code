/-
  Phase 12 (vertex classes, semantics 3): the stop values.

  * `kz_eval`: the U part as an expression evaluates to kEval (tv b c W).
  * `K_le_letB`: the contribution K of a letter at the step s → s + 1 on a direction v = (e₁ A₁, e₂ A₂) with opposite
    signs is at most the value of `letB` (PREM-SIDED at the tier s, `piece_bound`).
  * `K_le_letH0`: at the step 0 → 1 with the exact h₀: K ≤ B as soon as B bounds the value at every point of H₀.
  * domination: a letter with the same multiplier and offsets dominated on the sign pattern has K at most that of the
    dominating letter (`K_dom`); a point of H₀ dominated on the sign pattern has the smaller value (`ip_pt_dom`).
-/
import EnzymeLoadingLean.VxSem2

namespace EL.Vx
open EL EL.Path EL.Chain EL.S64 EL.Support EL.Letters EL.LGen EL.TailCov EL.Tails EL.KPCov Finset

/-! ### the U part -/

theorem kz_eval (x : ℕ → ℝ) (qb qc qz : Expr) (b c W : ℝ) (hb : qb.eval x = b) (hc : qc.eval x = c)
    (hz : qz.eval x = W + 1) (p : KPoly) (hp : PG S3 14 p) : (kz p qb qc (qz - 1)).eval x = kEval (tv b c W) p := by
  induction p with
  | nil => simp [kz, kEval_nil]
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    have ih' := ih hp'
    simp only [kz, List.foldr_cons] at ih' ⊢
    rw [Expr.eval_add', ih', kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    simp only [Expr.eval_mul', Expr.eval_pow, Expr.eval_sub', hb, hc, hz, Expr.eval_const, Expr.eval_ofNat,
      Nat.cast_one]; ring

/-! ### real counterparts -/

def sgnR (s : Bool) (r : ℝ) : ℝ := if s then r else -r

theorem eval_sgn (x : ℕ → ℝ) (s : Bool) (e : Expr) : (sgn s e).eval x = sgnR s (e.eval x) := by
  cases s <;> simp [sgn, sgnR]

def pieceR (M m X Z : ℝ) (larger : Bool) : ℝ := if larger then X * M + Z * m else (X - 1) * M + (Z + 1) * m

theorem eval_piece (x : ℕ → ℝ) (M m X Z : Expr) (larger : Bool) :
    (piece M m X Z larger).eval x = pieceR (M.eval x) (m.eval x) (X.eval x) (Z.eval x) larger := by
  cases larger <;> simp [piece, pieceR]

/-- the letter bound in real terms -/
noncomputable def letBR (l : LData) (nv : ℝ) (e1 e2 : Bool) (A1 A2 : ℝ) (big : Bool) (X Z : ℝ) (pe : Bool) : ℝ :=
  let lin := ((l.ac : ℝ) + l.an * nv) * sgnR e1 A1 + ((l.bc : ℝ) + l.bn * nv) * sgnR e2 A2
  if l.gc = 0 ∧ l.gn = 0 then lin else
    let gp := gpos l
    let f1 := if gp then e1 else !e1
    let f2 := if gp then e2 else !e2
    let fb := if big then f2 else f1
    lin + sgnR gp ((l.gc : ℝ) + l.gn * nv) * pieceR (if big then A2 else A1) (if big then A1 else A2) X Z
      (if pe then fb else !fb)

theorem eval_letB (x : ℕ → ℝ) (l : LData) (nv : Expr) (e1 e2 : Bool) (ad : Expr × Expr) (big : Bool) (X Z : Expr)
    (pe : Bool) : (letB l nv e1 e2 ad big X Z pe).eval x =
      letBR l (nv.eval x) e1 e2 (ad.1.eval x) (ad.2.eval x) big (X.eval x) (Z.eval x) pe := by
  unfold letB letBR
  split_ifs <;> simp only [Expr.eval_add', Expr.eval_mul', eval_sgn, eval_piece, Expr.eval_const] <;>
    cases big <;> simp

/-- the point k of H₀ (real) -/
def ptR (k : ℕ) (n0 : ℝ) : Row :=
  let p := h0pts.getD k ((0, 0), (0, 0))
  ((p.1.1 : ℝ) + p.1.2 * n0, (p.2.1 : ℝ) + p.2.2 * n0)

theorem eval_h0v (x : ℕ → ℝ) (k : ℕ) (n0 : Expr) (e1 e2 : Bool) (ad : Expr × Expr) :
    (h0v k n0 e1 e2 ad).eval x = ip (sgnR e1 (ad.1.eval x), sgnR e2 (ad.2.eval x)) (ptR k (n0.eval x)) := by
  simp only [h0v, ptR, ip, Expr.eval_add', Expr.eval_mul', eval_sgn, Expr.eval_const]; ring

theorem H0_pts (n0 : ℝ) : ∀ p ∈ H0 n0, ∃ k < 9, p = ptR k n0 := by
  intro p hp
  simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num, by simp [ptR, h0pts]⟩
  · exact ⟨1, by norm_num, by simp [ptR, h0pts]⟩
  · exact ⟨2, by norm_num, by simp [ptR, h0pts]⟩
  · exact ⟨3, by norm_num, by simp [ptR, h0pts]⟩
  · exact ⟨4, by norm_num, by simp [ptR, h0pts]⟩
  · exact ⟨5, by norm_num, by simp [ptR, h0pts]; ring⟩
  · exact ⟨6, by norm_num, by simp [ptR, h0pts]; ring⟩
  · exact ⟨7, by norm_num, by simp [ptR, h0pts]; ring⟩
  · exact ⟨8, by norm_num, by simp [ptR, h0pts]; ring⟩

/-- the letter on the tier 1 with the exact h₀ at the point k (real) -/
noncomputable def letH0R (l : LData) (nv n0 : ℝ) (e1 e2 : Bool) (A1 A2 : ℝ) (k : ℕ) : ℝ :=
  let lin := ((l.ac : ℝ) + l.an * nv) * sgnR e1 A1 + ((l.bc : ℝ) + l.bn * nv) * sgnR e2 A2
  if l.gc = 0 ∧ l.gn = 0 then lin else
    let gp := gpos l
    lin + sgnR gp ((l.gc : ℝ) + l.gn * nv) *
      ip (sgnR (if gp then e1 else !e1) A1, sgnR (if gp then e2 else !e2) A2) (ptR k n0)

theorem eval_letH0 (x : ℕ → ℝ) (l : LData) (nv n0 : Expr) (e1 e2 : Bool) (ad : Expr × Expr) (k : ℕ) :
    (letH0 l nv n0 e1 e2 ad k).eval x = letH0R l (nv.eval x) (n0.eval x) e1 e2 (ad.1.eval x) (ad.2.eval x) k := by
  unfold letH0 letH0R
  split_ifs <;> simp only [Expr.eval_add', Expr.eval_mul', eval_sgn, eval_h0v, Expr.eval_const]

/-! ### the sign of the multiplier -/

/-- every letter: g = 0, or g ≥ 0 for n ≥ 1 (gpos), or g < 0 for n ≥ 1 -/
def gsignOK (l : LData) : Bool :=
  (l.gc == 0 && l.gn == 0) || (gpos l && nn1 l.gc l.gn) || (!gpos l && decide (l.gn ≤ 0) && decide (l.gc + l.gn < 0))

theorem gsign_all : (List.range 37).all (fun i => gsignOK (letOf i)) = true := by decide

theorem letOf_L (i : Fin 37) : letOf i.val = L i := by
  unfold letOf L
  have hi : i.val < letterData.length := by rw [length_letterData]; exact i.isLt
  simp [List.getD_eq_getElem?_getD, List.get_eq_getElem, List.getElem?_eq_getElem hi]

theorem gsign_sem (l : LData) (hl : gsignOK l = true) (nv : ℝ) (hnv : 1 ≤ nv) (hz : ¬ (l.gc = 0 ∧ l.gn = 0)) :
    (gpos l = true → 0 ≤ gR l nv) ∧ (gpos l = false → gR l nv < 0) := by
  unfold gsignOK at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hl
  rcases hl with (h | ⟨hg, hn⟩) | ⟨⟨hg, h1⟩, h2⟩
  · exact absurd h hz
  · refine ⟨fun _ => nn1_sound hn hnv, fun h => by rw [h] at hg; exact absurd hg (by simp)⟩
  · refine ⟨fun h => by rw [h] at hg; exact absurd hg (by simp), fun _ => ?_⟩
    unfold gR
    have : (l.gn : ℝ) ≤ 0 := by exact_mod_cast h1
    have : (l.gc : ℝ) + l.gn < 0 := by exact_mod_cast h2
    nlinarith

/-! ### the letter bound -/

/-- the direction on which h acts, and |g| -/
theorem gdir (l : LData) (hl : gsignOK l = true) (nv : ℝ) (hnv : 1 ≤ nv) (hz : ¬ (l.gc = 0 ∧ l.gn = 0))
    (e1 e2 : Bool) (A1 A2 : ℝ) :
    (if 0 ≤ gR l nv then (sgnR e1 A1, sgnR e2 A2) else -(sgnR e1 A1, sgnR e2 A2)) =
        (sgnR (if gpos l then e1 else !e1) A1, sgnR (if gpos l then e2 else !e2) A2) ∧
      |gR l nv| = sgnR (gpos l) ((l.gc : ℝ) + l.gn * nv) := by
  obtain ⟨hp, hneg⟩ := gsign_sem l hl nv hnv hz
  cases hg : gpos l
  · have := hneg hg
    rw [if_neg (not_le.2 this), abs_of_neg this]
    refine ⟨?_, by simp [sgnR, gR]⟩
    cases e1 <;> cases e2 <;> simp [sgnR]
  · have := hp hg
    rw [if_pos this, abs_of_nonneg this]
    exact ⟨by simp, by simp [sgnR, gR]⟩

/-- **K ≤ letB** at the step s → s + 1 (PREM-SIDED at the tier s) on v = (e₁ A₁, e₂ A₂), e₁ ≠ e₂ -/
theorem K_le_letB (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (s : ℕ) (i : Fin 37) (e1 e2 : Bool) (he : e1 ≠ e2) (A1 A2 : ℝ)
    (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (big : Bool) (hbig : 0 ≤ (if big then A2 else A1) - (if big then A1 else A2)) :
    K n s i (sgnR e1 A1, sgnR e2 A2) ≤
      letBR (L i) (n (s + 1)) e1 e2 A1 A2 big (XT n s) (ZT n s) (!decide (Odd s)) := by
  have hl : gsignOK (L i) = true := by
    have := List.all_eq_true.1 gsign_all i.val (List.mem_range.2 i.isLt); rwa [letOf_L] at this
  have hlin : ip (sgnR e1 A1, sgnR e2 A2) (vR (L i) (n (s + 1))) =
      (((L i).ac : ℝ) + (L i).an * n (s + 1)) * sgnR e1 A1 + (((L i).bc : ℝ) + (L i).bn * n (s + 1)) * sgnR e2 A2 := by
    simp only [ip, vR]; ring
  unfold K
  rw [hlin]
  by_cases hz : (L i).gc = 0 ∧ (L i).gn = 0
  · have : gR (L i) (n (s + 1)) = 0 := by simp [gR, hz.1, hz.2]
    simp only [letBR, if_pos hz, this, abs_zero, zero_mul, zero_add, le_refl]
  · obtain ⟨hw, habs⟩ := gdir (L i) hl (n (s + 1)) (hn _) hz e1 e2 A1 A2
    rw [hw, habs]
    simp only [letBR, if_neg hz]
    set gp := gpos (L i)
    set f1 := if gp then e1 else !e1
    set f2 := if gp then e2 else !e2
    have hf : f1 ≠ f2 := by
      simp only [f1, f2]; cases gp <;> cases e1 <;> cases e2 <;> simp_all
    have e1' : (if f1 then sgnR f1 A1 else -sgnR f1 A1) = A1 := by cases f1 <;> simp [sgnR]
    have e2' : (if f2 then sgnR f2 A2 else -sgnR f2 A2) = A2 := by cases f2 <;> simp [sgnR]
    have hc : ∀ x ∈ pieceCons (sgnR f1 A1) (sgnR f2 A2) f1 f2 big, 0 ≤ x := by
      simp only [pieceCons, List.mem_cons, List.mem_nil_iff, or_false, e1', e2']
      rintro x (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact hbig
    have hpb := piece_bound n hn s (sgnR f1 A1) (sgnR f2 A2) f1 f2 big hc
    have hsel : pieceBnd (sgnR f1 A1) (sgnR f2 A2) (XT n s) (ZT n s) (PiT n s) (decide (Odd s)) f1 f2 big =
        pieceR (if big then A2 else A1) (if big then A1 else A2) (XT n s) (ZT n s)
          (if !decide (Odd s) then (if big then f2 else f1) else !(if big then f2 else f1)) := by
      unfold pieceBnd pieceR
      simp only [e1', e2']
      have : (f1 != f2) = true := by simpa using hf
      rw [if_pos this]
      cases decide (Odd s) <;> cases big <;> simp
    rw [hsel] at hpb
    have hg0 : 0 ≤ sgnR gp (((L i).gc : ℝ) + (L i).gn * n (s + 1)) := by rw [← habs]; exact abs_nonneg _
    have := mul_le_mul_of_nonneg_left hpb hg0
    linarith

/-- **K ≤ B** at the step 0 → 1 with the exact h₀: B bounds the value at every point -/
theorem K_le_letH0 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (i : Fin 37) (e1 e2 : Bool) (A1 A2 B : ℝ)
    (hB : ∀ k < 9, letH0R (L i) (n 1) (n 0) e1 e2 A1 A2 k ≤ B) : K n 0 i (sgnR e1 A1, sgnR e2 A2) ≤ B := by
  have hl : gsignOK (L i) = true := by
    have := List.all_eq_true.1 gsign_all i.val (List.mem_range.2 i.isLt); rwa [letOf_L] at this
  have hlin : ip (sgnR e1 A1, sgnR e2 A2) (vR (L i) (n (0 + 1))) =
      (((L i).ac : ℝ) + (L i).an * n 1) * sgnR e1 A1 + (((L i).bc : ℝ) + (L i).bn * n 1) * sgnR e2 A2 := by
    simp only [ip, vR]; ring
  unfold K; rw [hlin]
  by_cases hz : (L i).gc = 0 ∧ (L i).gn = 0
  · have hb := hB 0 (by norm_num)
    simp only [letH0R, if_pos hz] at hb
    have : gR (L i) (n (0 + 1)) = 0 := by simp [gR, hz.1, hz.2]
    simp only [this, abs_zero, zero_mul, zero_add]; exact hb
  · obtain ⟨hw, habs⟩ := gdir (L i) hl (n (0 + 1)) (hn _) hz e1 e2 A1 A2
    rw [hw, habs]
    set gp := gpos (L i)
    set lin := (((L i).ac : ℝ) + (L i).an * n 1) * sgnR e1 A1 + (((L i).bc : ℝ) + (L i).bn * n 1) * sgnR e2 A2
    set gv := sgnR gp (((L i).gc : ℝ) + (L i).gn * n (0 + 1))
    have hg0 : 0 ≤ gv := by rw [← habs]; exact abs_nonneg _
    have hB' : ∀ k < 9, lin + gv * ip (sgnR (if gp then e1 else !e1) A1, sgnR (if gp then e2 else !e2) A2)
        (ptR k (n 0)) ≤ B := by
      intro k hk; have := hB k hk; simpa only [letH0R, if_neg hz] using this
    unfold hT
    show gv * h (H0 (n 0)) (H0_nonempty (n 0)) _ + lin ≤ B
    rcases eq_or_lt_of_le hg0 with h0 | hpos
    · rw [← h0]; have := hB' 0 (by norm_num); rw [← h0] at this; simpa [add_comm] using this
    · have : h (H0 (n 0)) (H0_nonempty (n 0))
          (sgnR (if gp then e1 else !e1) A1, sgnR (if gp then e2 else !e2) A2) ≤ (B - lin) / gv := by
        apply h_le; intro p hp'
        obtain ⟨k, hk, rfl⟩ := H0_pts (n 0) p hp'
        have := hB' k hk
        rw [le_div_iff₀ hpos]; linarith
      have := mul_le_mul_of_nonneg_left this hg0
      rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
      linarith

/-! ### domination -/

def sgnZ (s : Bool) (z : Int) : Int := if s then z else -z

/-- letter i is dominated by letter j on the sign pattern (e₁, e₂) -/
def domBy (e1 e2 : Bool) (i j : Nat) : Bool :=
  let a := letOf i
  let b := letOf j
  (a.gc == b.gc) && (a.gn == b.gn) && nn1 (sgnZ e1 (b.ac - a.ac)) (sgnZ e1 (b.an - a.an)) &&
    nn1 (sgnZ e2 (b.bc - a.bc)) (sgnZ e2 (b.bn - a.bn))

theorem sgnR_mul_nonneg (e : Bool) (A : ℝ) (hA : 0 ≤ A) (c0 c1 : Int) (h : nn1 (sgnZ e c0) (sgnZ e c1) = true) (nv : ℝ)
    (hnv : 1 ≤ nv) : 0 ≤ sgnR e A * ((c0 : ℝ) + c1 * nv) := by
  have := nn1_sound h hnv
  cases e
  · simp only [sgnZ, Bool.false_eq_true, ite_false, Int.cast_neg] at this
    simp only [sgnR, Bool.false_eq_true, ite_false]; nlinarith
  · simp only [sgnZ, ite_true] at this; simp only [sgnR, ite_true]; positivity

theorem K_dom (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (s : ℕ) (i j : Fin 37) (e1 e2 : Bool) (A1 A2 : ℝ) (h1 : 0 ≤ A1)
    (h2 : 0 ≤ A2) (hd : domBy e1 e2 i.val j.val = true) :
    K n s i (sgnR e1 A1, sgnR e2 A2) ≤ K n s j (sgnR e1 A1, sgnR e2 A2) := by
  simp only [domBy, letOf_L, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨hg, hgn⟩, ha⟩, hb⟩ := hd
  have hgR : gR (L i) (n (s + 1)) = gR (L j) (n (s + 1)) := by simp [gR, hg, hgn]
  unfold K; rw [hgR]
  have k1 := sgnR_mul_nonneg e1 A1 h1 _ _ ha (n (s + 1)) (hn _)
  have k2 := sgnR_mul_nonneg e2 A2 h2 _ _ hb (n (s + 1)) (hn _)
  simp only [ip, vR]; push_cast at k1 k2; nlinarith

/-- point k of H₀ dominated by point k' on the sign pattern -/
def pdom (e1 e2 : Bool) (k k' : Nat) : Bool :=
  let p := h0pts.getD k ((0, 0), (0, 0))
  let q := h0pts.getD k' ((0, 0), (0, 0))
  nn1 (sgnZ e1 (q.1.1 - p.1.1)) (sgnZ e1 (q.1.2 - p.1.2)) && nn1 (sgnZ e2 (q.2.1 - p.2.1)) (sgnZ e2 (q.2.2 - p.2.2))

theorem ip_pt_dom (e1 e2 : Bool) (A1 A2 n0 : ℝ) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2) (hn0 : 1 ≤ n0) (k k' : Nat)
    (hd : pdom e1 e2 k k' = true) :
    ip (sgnR e1 A1, sgnR e2 A2) (ptR k n0) ≤ ip (sgnR e1 A1, sgnR e2 A2) (ptR k' n0) := by
  simp only [pdom, Bool.and_eq_true] at hd
  have k1 := sgnR_mul_nonneg e1 A1 h1 _ _ hd.1 n0 hn0
  have k2 := sgnR_mul_nonneg e2 A2 h2 _ _ hd.2 n0 hn0
  simp only [ip, ptR]; push_cast at k1 k2; nlinarith

end EL.Vx
