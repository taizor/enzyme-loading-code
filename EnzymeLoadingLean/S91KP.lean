/-
  Phase 27: Proposition S91, (C2) and (C3): the K and P terms of every word of the class that rises at L - 2 are ≥ 0.

  * `tailR`: the tail of (rise r on tier L - 2, single-variable letter s on tier L - 1, last generator e on tier L) at the
    level-1 state x: Σ_{m, m' ∈ level 2} R[x, m](a) S[m, m'](b) E[m', 19](c), a = n_{L-2}, b = n_{L-1}, c = n_L.
  * `classVal2`: the value of the class for a word (first letter F, middle letters ws on tiers 1..L-3, then r, s, e):
    the sum over the state paths that stay on level 1 up to the cut L - 3 and on level 2 from tier L - 2.
    `classVal2_split`: = U term + K term + P term.
  * `side_test`: for every tail and both sides (K: states 4, 5, 6; P mirrored: 7, 9, 8),
    k₁ Dz - s₁ s_c Ka - s₂ k₂ Q ≥ 0 for the four signs, on a, b, c ≥ 1, w = W + 1 - 2 Ka - b c ≥ 0.  Proof: the row is
    Σ_p B_p u_p over the three parts p of level 2; the block B_p of the rise is zero or that of a representative
    (`rep_all`); u_p is a Cramer combination with nonnegative coefficients of three generator parts (`mem_all`,
    `tri_all`); and the test holds for the representative and the generators (`gen_all`).
  * `S91_KP`: for T = m + 4 ≥ 4, W ≥ W*, every first letter F, every m middle letters and every (r, s, e), the K term
    and the P term of the class value are ≥ 0 (Lemma S89 `S89_all`, `EL.PrefixKP.prefix_K`, `prefix_P`).
-/
import EnzymeLoadingLean.S91KPCheck

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.PrefixKP EL.Path EL.S82

/-! ### the valuation -/

/-- the point (A, B, C, w) = (a - 1, b - 1, c - 1, W + 1 - 2 Ka - b c) -/
noncomputable def xv (a b c W : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then a - 1 else if i = 1 then b - 1 else if i = 2 then c - 1 else
  if i = 3 then W + 1 - 2 * (b * (c + 2) * (a + 1)) - b * c else 0

noncomputable def yv (a b c W : ℝ) : Nat → Nat → ℝ := fun t j => Poly.eval (xv a b c W) ((img t).getD j one)

section vals
variable (a b c W : ℝ)

theorem ev_iA : Poly.eval (xv a b c W) iA = a := by simp [iA, vA, cP, Poly.eval_append, Poly.eval, monoEval, xv]
theorem ev_iB : Poly.eval (xv a b c W) iB = b := by simp [iB, vB, cP, Poly.eval_append, Poly.eval, monoEval, xv]
theorem ev_iC : Poly.eval (xv a b c W) iC = c := by simp [iC, vC, cP, Poly.eval_append, Poly.eval, monoEval, xv]
theorem ev_iW : Poly.eval (xv a b c W) iW = W := by
  simp only [iW, iKa, Poly.eval_append, eval_scaleT, eval_mulF, ev_iA, ev_iB, ev_iC]
  simp [cP, vw, Poly.eval, monoEval, xv]; ring

/-- the valuation of tier 3 (a, b, c, W) and of tier 4 (b, c, W) -/
noncomputable def v3 : Nat → ℝ := fun j => if j = 0 then a else if j = 1 then b else if j = 2 then c else
  if j = 3 then W else 1
noncomputable def v4 : Nat → ℝ := fun j => if j = 0 then b else if j = 1 then c else if j = 2 then W else 1

theorem yv0 : yv a b c W 0 = xs a W := by
  funext j; rcases j with _ | _ | j
  · simp [yv, img, ev_iA, xs]
  · simp [yv, img, ev_iW, xs]
  · simp [yv, img, xs, eval_one]
theorem yv1 : yv a b c W 1 = xs b W := by
  funext j; rcases j with _ | _ | j
  · simp [yv, img, ev_iB, xs]
  · simp [yv, img, ev_iW, xs]
  · simp [yv, img, xs, eval_one]
theorem yv2 : yv a b c W 2 = xs c W := by
  funext j; rcases j with _ | _ | j
  · simp [yv, img, ev_iC, xs]
  · simp [yv, img, ev_iW, xs]
  · simp [yv, img, xs, eval_one]
theorem yv3 : yv a b c W 3 = v3 a b c W := by
  funext j; rcases j with _ | _ | _ | _ | j
  · simp [yv, img, ev_iA, v3]
  · simp [yv, img, ev_iB, v3]
  · simp [yv, img, ev_iC, v3]
  · simp [yv, img, ev_iW, v3]
  · simp [yv, img, v3, eval_one]
theorem yv4 : yv a b c W 4 = v4 b c W := by
  funext j; rcases j with _ | _ | _ | j
  · simp [yv, img, ev_iB, v4]
  · simp [yv, img, ev_iC, v4]
  · simp [yv, img, ev_iW, v4]
  · simp [yv, img, v4, eval_one]

/-- Ka, Dz, Q as real numbers -/
noncomputable def Ka : ℝ := b * (c + 2) * (a + 1)
noncomputable def Dz : ℝ := Ka a b c * (W + 1) - 2 * (W + 1 - b * c)
noncomputable def Qv : ℝ := 2 * (W + 1 - b * c) - Ka a b c

theorem ev_cP (k : Int) (y : Nat → ℝ) : Poly.eval y (cP k) = k := by simp [cP, Poly.eval, monoEval]
theorem ev_kaP : Poly.eval (v3 a b c W) kaP = Ka a b c := by
  simp only [kaP, eval_mulF, Poly.eval_append, ev_cP]; simp [ya, yb, yc, Poly.eval, monoEval, v3, Ka]; ring
theorem ev_zpP : Poly.eval (v3 a b c W) zpP = W + 1 - b * c := by
  simp only [zpP, Poly.eval_append, eval_scaleT, eval_mulF, ev_cP]; simp [yW, yb, yc, Poly.eval, monoEval, v3]; ring
theorem ev_dzP : Poly.eval (v3 a b c W) dzP = Dz a b c W := by
  simp only [dzP, Poly.eval_append, eval_scaleT, eval_mulF, ev_kaP, ev_zpP, ev_cP]
  simp [yW, Poly.eval, monoEval, v3, Dz]; ring
theorem ev_qP : Poly.eval (v3 a b c W) qP = Qv a b c W := by
  simp only [qP, Poly.eval_append, eval_scaleT, ev_kaP, ev_zpP]; simp [Qv]; ring

end vals

/-! ### Cramer's rule (as in `EL.UCone`) -/

def rdet3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

theorem finish3 (D N1 N2 N3 Xu X1 X2 X3 : ℝ) (key : D * Xu = N1 * X1 + N2 * X2 + N3 * X3)
    (H1 : 0 ≤ X1) (H2 : 0 ≤ X2) (H3 : 0 ≤ X3)
    (hs : (0 < D ∧ 0 ≤ N1 ∧ 0 ≤ N2 ∧ 0 ≤ N3) ∨ (D < 0 ∧ N1 ≤ 0 ∧ N2 ≤ 0 ∧ N3 ≤ 0)) : 0 ≤ Xu := by
  rcases le_or_gt 0 Xu with h | hneg
  · exact h
  exfalso
  rcases hs with ⟨hD, h1, h2, h3⟩ | ⟨hD, h1, h2, h3⟩
  · have := mul_neg_of_pos_of_neg hD hneg
    nlinarith [mul_nonneg h1 H1, mul_nonneg h2 H2, mul_nonneg h3 H3]
  · have := mul_pos_of_neg_of_neg hD hneg
    nlinarith [mul_nonneg (neg_nonneg.2 h1) H1, mul_nonneg (neg_nonneg.2 h2) H2, mul_nonneg (neg_nonneg.2 h3) H3]

/-- Cramer's rule for a linear functional (Γ₀, Γ₁, Γ₂) -/
theorem cramerL (G0 G1 G2 u0 u1 u2 a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    rdet3 a0 a1 a2 b0 b1 b2 c0 c1 c2 * (G0 * u0 + G1 * u1 + G2 * u2) =
      rdet3 u0 u1 u2 b0 b1 b2 c0 c1 c2 * (G0 * a0 + G1 * a1 + G2 * a2) +
      rdet3 a0 a1 a2 u0 u1 u2 c0 c1 c2 * (G0 * b0 + G1 * b1 + G2 * b2) +
      rdet3 a0 a1 a2 b0 b1 b2 u0 u1 u2 * (G0 * c0 + G1 * c1 + G2 * c2) := by
  unfold rdet3; ring

/-! ### the trees as real numbers -/

theorem evR_sumE (y : Nat → Nat → ℝ) (l : List Nat) (f : Nat → KE) :
    evR y (sumE l f) = (l.map (fun m => evR y (f m))).sum := by
  induction l with
  | nil => simp [sumE, zeroE, evR, Poly.eval]
  | cons m l ih => simp only [sumE, List.foldr_cons] at ih ⊢; simp only [evR, List.map_cons, List.sum_cons]; rw [ih]

theorem evR_negE (y : Nat → Nat → ℝ) (x : KE) (h3 : ∀ k : Int, Poly.eval (y 3) (cP k) = k) :
    evR y (negE x) = -evR y x := by simp [negE, evR, h3]

/-- the block entry as a real number -/
noncomputable def Bv (r side p i j : Nat) (a W : ℝ) : ℝ := Poly.eval (xs a W) (bE r side p i j)

/-- the coefficient Γ_j of the test -/
noncomputable def Gam (r side p : Nat) (s1 s2 : Int) (j : Nat) (a b c W : ℝ) : ℝ :=
  Bv r side p 1 j a W * Dz a b c W - s1 * (Bv r side p 0 j a W * Ka a b c) - s2 * (Bv r side p 2 j a W * Qv a b c W)

noncomputable def gv (p g j : Nat) (b c W : ℝ) : ℝ := Poly.eval (v4 b c W) (gP p g j)

/-- the level-2 vector -/
noncomputable def v2R (s e m : Nat) (b c W : ℝ) : ℝ :=
  (lev2.map (fun m' => ev (sL s) b W m m' * ev (eL e) c W m' 19)).sum

noncomputable def uv (s e p j : Nat) (b c W : ℝ) : ℝ := v2R s e (10 + 3 * p + j) b c W

section trees
variable (a b c W : ℝ)

theorem evR_linT (r side p : Nat) (s1 s2 : Int) (j : Nat) :
    evR (yv a b c W) (linT r side p s1 s2 j) = Gam r side p s1 s2 j a b c W := by
  simp only [linT, evR, yv0, yv3, ev_dzP, ev_kaP, ev_qP, ev_cP, Gam, Bv]; push_cast; ring

theorem evR_genT (r side p g : Nat) (s1 s2 : Int) :
    evR (yv a b c W) (genT r side p g s1 s2) =
      Gam r side p s1 s2 0 a b c W * gv p g 0 b c W + Gam r side p s1 s2 1 a b c W * gv p g 1 b c W +
        Gam r side p s1 s2 2 a b c W * gv p g 2 b c W := by
  simp only [genT, evR_sumE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evR, evR_linT, yv4, gv]; ring

theorem evR_v2T (s e m : Nat) : evR (yv a b c W) (v2T s e m) = v2R s e m b c W := by
  simp only [v2T, evR_sumE, evR, yv1, yv2, v2R, ev]

theorem evR_uT (s e p j : Nat) : evR (yv a b c W) (uT s e p j) = uv s e p j b c W := by
  simp only [uT, evR_v2T, uv]

theorem evR_gT (p g j : Nat) : evR (yv a b c W) (gT p g j) = gv p g j b c W := by
  simp only [gT, evR, yv4, gv]

theorem evR_det3T (x y z : Nat → KE) :
    evR (yv a b c W) (det3T x y z) = rdet3 (evR (yv a b c W) (x 0)) (evR (yv a b c W) (x 1))
      (evR (yv a b c W) (x 2)) (evR (yv a b c W) (y 0)) (evR (yv a b c W) (y 1)) (evR (yv a b c W) (y 2))
      (evR (yv a b c W) (z 0)) (evR (yv a b c W) (z 1)) (evR (yv a b c W) (z 2)) := by
  have h3 : ∀ k : Int, Poly.eval (yv a b c W 3) (cP k) = k := fun k => ev_cP k _
  simp only [det3T, evR, evR_negE _ _ h3, rdet3]; ring

theorem evR_orE (o : Bool) (x : KE) :
    evR (yv a b c W) (orE o x) = (if o then 1 else -1) * evR (yv a b c W) x := by
  have h3 : ∀ k : Int, Poly.eval (yv a b c W 3) (cP k) = k := fun k => ev_cP k _
  cases o <;> simp [orE, evR_negE _ _ h3]

end trees

/-! ### soundness of the checks -/

theorem lenOK_getD (l : List Poly) (h : l.all lenOK = true) (j : Nat) : lenOK (l.getD j one) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => decide
  | some q => exact List.all_eq_true.1 h q (List.mem_of_getElem? hj)

theorem himg : ∀ t j, lenOK ((img t).getD j one) = true := by
  intro t j
  rcases t with _ | _ | _ | _ | t
  · exact lenOK_getD [iA, iW] (by decide) j
  · exact lenOK_getD [iB, iW] (by decide) j
  · exact lenOK_getD [iC, iW] (by decide) j
  · exact lenOK_getD [iA, iB, iC, iW] (by decide) j
  · exact lenOK_getD [iB, iC, iW] (by decide) j

/-- the domain: a, b, c ≥ 1 and w ≥ 0 -/
def Dom (a b c W : ℝ) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 2 * (b * (c + 2) * (a + 1)) + b * c ≤ W + 1

theorem xv_nonneg (a b c W : ℝ) (h : Dom a b c W) : ∀ i, 0 ≤ xv a b c W i := by
  obtain ⟨ha, hb, hc, hw⟩ := h
  intro i; unfold xv; split_ifs <;> linarith

theorem chkE_sound (e : KE) (h : chkE e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 ≤ evR (yv a b c W) e := by
  simp only [chkE, boundOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV img himg SK wK (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

theorem posE_sound (e : KE) (h : posE e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 < evR (yv a b c W) e := by
  simp only [posE, boundOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_posV img himg SK wK (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

/-- the linear functional of the test at a vector -/
noncomputable def Lf (r side p : Nat) (s1 s2 : Int) (a b c W u0 u1 u2 : ℝ) : ℝ :=
  Gam r side p s1 s2 0 a b c W * u0 + Gam r side p s1 s2 1 a b c W * u1 + Gam r side p s1 s2 2 a b c W * u2

/-- the test of a representative at a generator -/
theorem gen_sound (side p : Nat) (hs : side < 2) (hp : p < 3) (r' : Nat) (hr : r' ∈ S91Data.reps.getD (3 * side + p) [])
    (g : Nat) (hg : g < (S91Data.gens.getD p []).length) (σ : Int × Int) (hσ : σ ∈ signs) (a b c W : ℝ)
    (hD : Dom a b c W) :
    0 ≤ Lf r' side p σ.1 σ.2 a b c W (gv p g 0 b c W) (gv p g 1 b c W) (gv p g 2 b c W) := by
  have h1 := List.all_eq_true.1 (gen_all side p hs hp) r' hr
  have h2 := List.all_eq_true.1 h1 g (List.mem_range.2 hg)
  have h3 := List.all_eq_true.1 h2 σ hσ
  have := chkE_sound _ h3 a b c W hD
  rw [evR_genT] at this; unfold Lf; linarith

/-- the test at a generator index (a generator index beyond the list is the zero vector) -/
theorem gen_sound' (side p : Nat) (hs : side < 2) (hp : p < 3) (r' : Nat) (hr : r' ∈ S91Data.reps.getD (3 * side + p) [])
    (g : Nat) (σ : Int × Int) (hσ : σ ∈ signs) (a b c W : ℝ) (hD : Dom a b c W) :
    0 ≤ Lf r' side p σ.1 σ.2 a b c W (gv p g 0 b c W) (gv p g 1 b c W) (gv p g 2 b c W) := by
  by_cases hg : g < (S91Data.gens.getD p []).length
  · exact gen_sound side p hs hp r' hr g hg σ hσ a b c W hD
  · have hL : (S91Data.gens.getD p []).getD g [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hz : ∀ j, gv p g j b c W = 0 := by
      intro j; unfold gv gP; rw [hL]; simp [Poly.eval]
    simp [Lf, hz]

/-- the cone step: a part of (s, e) is a nonnegative combination of three generators, so the functional of a
representative is ≥ 0 at it -/
theorem part_sound (side p : Nat) (hs : side < 2) (hp : p < 3) (r' : Nat) (hr : r' ∈ S91Data.reps.getD (3 * side + p) [])
    (s e : Nat) (hs' : s < 28) (he : e < 33) (σ : Int × Int) (hσ : σ ∈ signs) (a b c W : ℝ) (hD : Dom a b c W) :
    0 ≤ Lf r' side p σ.1 σ.2 a b c W (uv s e p 0 b c W) (uv s e p 1 b c W) (uv s e p 2 b c W) := by
  have hm := mem_all s e hs' he
  simp only [memOK, List.all_eq_true, List.mem_range] at hm
  have hm1 := hm p hp
  generalize (S91Data.memH.getD (33 * s + e) []).getD p 0 = t at hm1
  simp only [memOK1, Bool.and_eq_true, decide_eq_true_eq] at hm1
  obtain ⟨⟨⟨⟨ht, hq⟩, hN1⟩, hN2⟩, hN3⟩ := hm1
  have hT := List.all_eq_true.1 tri_all t (List.mem_range.2 ht)
  simp only [triOK] at hT
  generalize triT t = q at hq hN1 hN2 hN3 hT
  obtain ⟨p', i, j, k, o⟩ := q
  simp only at hq hN1 hN2 hN3 hT
  subst hq
  have hD0 := posE_sound _ hT a b c W hD
  have h1 := chkE_sound _ hN1 a b c W hD
  have h2 := chkE_sound _ hN2 a b c W hD
  have h3 := chkE_sound _ hN3 a b c W hD
  simp only [evR_orE, evR_det3T, evR_uT, evR_gT] at hD0 h1 h2 h3
  have X1 := gen_sound' side p' hs hp r' hr i σ hσ a b c W hD
  have X2 := gen_sound' side p' hs hp r' hr j σ hσ a b c W hD
  have X3 := gen_sound' side p' hs hp r' hr k σ hσ a b c W hD
  simp only [Lf] at X1 X2 X3 ⊢
  refine finish3 _ _ _ _ _ _ _ _ (cramerL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) X1 X2 X3 ?_
  cases o
  · right; simp at hD0 h1 h2 h3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 h1 h2 h3; exact ⟨hD0, h1, h2, h3⟩

/-- a block part of r is zero or that of a representative, so the functional of r is ≥ 0 at every part -/
theorem part_sound_r (r : Nat) (hr : r < 144) (side p : Nat) (hs : side < 2) (hp : p < 3) (s e : Nat) (hs' : s < 28)
    (he : e < 33) (σ : Int × Int) (hσ : σ ∈ signs) (a b c W : ℝ) (hD : Dom a b c W) :
    0 ≤ Lf r side p σ.1 σ.2 a b c W (uv s e p 0 b c W) (uv s e p 1 b c W) (uv s e p 2 b c W) := by
  have h := List.all_eq_true.1 rep_all r (List.mem_range.2 hr)
  simp only [repOK, List.all_eq_true, List.mem_range] at h
  have h' := h side hs p hp
  cases hq : (S91Data.repH.getD r []).getD (3 * side + p) none with
  | none =>
    rw [hq] at h'
    simp only [List.all_eq_true, List.mem_range] at h'
    have hz : ∀ i < 3, ∀ j < 3, Bv r side p i j a W = 0 := by
      intro i hi j hj; exact isZ_sound _ _ (h' i hi j hj)
    have hG : ∀ j < 3, Gam r side p σ.1 σ.2 j a b c W = 0 := by
      intro j hj; simp [Gam, hz 0 (by norm_num) j hj, hz 1 (by norm_num) j hj, hz 2 (by norm_num) j hj]
    simp [Lf, hG 0 (by norm_num), hG 1 (by norm_num), hG 2 (by norm_num)]
  | some r' =>
    rw [hq] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h'
    obtain ⟨hmem, hsame⟩ := h'
    have hB : ∀ i < 3, ∀ j < 3, Bv r side p i j a W = Bv r' side p i j a W := by
      intro i hi j hj; exact same_sound _ _ _ (hsame i hi j hj)
    have hG : ∀ j < 3, Gam r side p σ.1 σ.2 j a b c W = Gam r' side p σ.1 σ.2 j a b c W := by
      intro j hj; simp only [Gam, hB 0 (by norm_num) j hj, hB 1 (by norm_num) j hj, hB 2 (by norm_num) j hj]
    have := part_sound side p hs hp r' hmem s e hs' he σ hσ a b c W hD
    simp only [Lf] at this ⊢
    rw [hG 0 (by norm_num), hG 1 (by norm_num), hG 2 (by norm_num)]; exact this

/-! ### the tail -/

/-- the tail of (r, s, e) at the level-1 state x -/
noncomputable def tailR (r s e x : Nat) (a b c W : ℝ) : ℝ :=
  (lev2.map (fun m => ev (rL r) a W x m * v2R s e m b c W)).sum

/-- **the test of a side**: k₁ Dz - s₁ s_c Ka - s₂ k₂ Q ≥ 0 for the rows (rowX side 0, 1, 2) of every tail -/
theorem side_test (r s e : Nat) (hr : r < 144) (hs' : s < 28) (he : e < 33) (side : Nat) (hs : side < 2)
    (σ : Int × Int) (hσ : σ ∈ signs) (a b c W : ℝ) (hD : Dom a b c W) :
    0 ≤ tailR r s e (rowX side 1) a b c W * Dz a b c W - σ.1 * (tailR r s e (rowX side 0) a b c W * Ka a b c) -
      σ.2 * (tailR r s e (rowX side 2) a b c W * Qv a b c W) := by
  have h0 := part_sound_r r hr side 0 hs (by norm_num) s e hs' he σ hσ a b c W hD
  have h1 := part_sound_r r hr side 1 hs (by norm_num) s e hs' he σ hσ a b c W hD
  have h2 := part_sound_r r hr side 2 hs (by norm_num) s e hs' he σ hσ a b c W hD
  have key : tailR r s e (rowX side 1) a b c W * Dz a b c W - σ.1 * (tailR r s e (rowX side 0) a b c W * Ka a b c) -
      σ.2 * (tailR r s e (rowX side 2) a b c W * Qv a b c W) =
      Lf r side 0 σ.1 σ.2 a b c W (uv s e 0 0 b c W) (uv s e 0 1 b c W) (uv s e 0 2 b c W) +
      Lf r side 1 σ.1 σ.2 a b c W (uv s e 1 0 b c W) (uv s e 1 1 b c W) (uv s e 1 2 b c W) +
      Lf r side 2 σ.1 σ.2 a b c W (uv s e 2 0 b c W) (uv s e 2 1 b c W) (uv s e 2 2 b c W) := by
    simp only [tailR, lev2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Lf, Gam, Bv, bE, uv, ev]
    norm_num; ring
  rw [key]; linarith

/-- the four signs give the bound of `EL.PrefixKP.prefix_K` at Π' with Ka Π' + b c ≤ W + 1 -/
theorem kp_of_tests (a b c W P sc k1 k2 : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hP : 2 ≤ P)
    (hreg : Ka a b c * P + b * c ≤ W + 1)
    (h : ∀ σ ∈ signs, 0 ≤ k1 * Dz a b c W - σ.1 * (sc * Ka a b c) - σ.2 * (k2 * Qv a b c W)) :
    0 ≤ k1 ∧ |sc| + |k2| * (2 * P - 2 + 1) ≤ k1 * (W - (2 * P - 2) - 1) := by
  have hpp := h (1, 1) (by simp [signs]); have hpm := h (1, -1) (by simp [signs])
  have hmp := h (-1, 1) (by simp [signs]); have hmm := h (-1, -1) (by simp [signs])
  norm_num at hpp hpm hmp hmm
  have hK : 6 ≤ Ka a b c := by unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ c + 2) (by norm_num) (by linarith)]
  set K := Ka a b c with hKdef
  set z := W + 1 - b * c with hz
  have hzP : K * P ≤ z := by rw [hz]; linarith
  have hQ : Qv a b c W = 2 * z - K := by simp [Qv, hz, hKdef]
  have hDz : Dz a b c W = K * (W + 1) - 2 * z := by simp [Dz, hz, hKdef]
  rw [hQ, hDz] at hpp hpm hmp hmm
  have hQ0 : 0 ≤ 2 * z - K := by nlinarith
  have hK0' : 0 < K := by linarith
  have habs : |sc| * K + |k2| * (2 * z - K) ≤ k1 * (K * (W + 1) - 2 * z) := by
    rw [show |sc| * K = |sc * K| by rw [abs_mul, abs_of_pos hK0'],
      show |k2| * (2 * z - K) = |k2 * (2 * z - K)| by rw [abs_mul, abs_of_nonneg hQ0]]
    rcases abs_cases (sc * K) with ⟨hs1, _⟩ | ⟨hs1, _⟩ <;>
      rcases abs_cases (k2 * (2 * z - K)) with ⟨hk1, _⟩ | ⟨hk1, _⟩ <;> rw [hs1, hk1] <;> linarith
  have hbc : 0 ≤ b * c := by nlinarith
  have hW1 : 0 < W + 1 := by nlinarith
  have hDz0 : 0 < K * (W + 1) - 2 * z := by rw [hz]; nlinarith [mul_le_mul_of_nonneg_right hK hW1.le]
  have hk : 0 ≤ k1 := by
    by_contra hneg; push Not at hneg
    have : k1 * (K * (W + 1) - 2 * z) < 0 := mul_neg_of_neg_of_pos hneg hDz0
    nlinarith [abs_nonneg sc, abs_nonneg k2]
  refine ⟨hk, ?_⟩
  have hK0 : 0 < K := by linarith
  have h2 : K * (|sc| + |k2| * (2 * P - 2 + 1)) ≤ K * (k1 * (W - (2 * P - 2) - 1)) := by
    have e1 : |k2| * (2 * (K * P) - K) ≤ |k2| * (2 * z - K) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have e2 : k1 * (K * (W + 1) - 2 * z) ≤ k1 * (K * (W + 1) - 2 * (K * P)) := mul_le_mul_of_nonneg_left (by linarith) hk
    nlinarith
  exact le_of_mul_le_mul_left h2 hK0

/-! ### the class -/

/-- the value of the class that rises at L - 2: level 1 up to the cut L - 3, then r, s, e on level 2 -/
noncomputable def classVal2 (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (r s e : Nat) : ℝ :=
  ((List.range' 1 9).map (fun x => (lev2.map (fun m => (lev2.map (fun m' =>
    pre n W F ws x * ev (rL r) (n (ws.length + 1)) W x m * ev (sL s) (n (ws.length + 2)) W m m' *
      ev (eL e) (n (ws.length + 3)) W m' 19)).sum)).sum)).sum

theorem classVal2_tail (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (r s e : Nat) :
    classVal2 n W F ws r s e = ((List.range' 1 9).map (fun x => pre n W F ws x *
      tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W)).sum := by
  unfold classVal2 tailR v2R
  congr 1; apply List.map_congr_left; intro x _
  rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro m _
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro m' _; ring

/-- **the structure of the class value**: U term + K term + P term -/
theorem classVal2_split (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (r s e : Nat) :
    let t := fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W
    classVal2 n W F ws r s e = Ut (pre n W F ws) t + Kt (pre n W F ws) t + Pt (pre n W F ws) t := by
  intro t; rw [classVal2_tail, sum9]; unfold Ut Kt Pt; ring

/-- **Proposition S91, (C2) and (C3)**: for T = m + 4 ≥ 4 and W ≥ W*, the K term and the P term of every word of the
class that rises at L - 2 (stored first letter, m stored middle letters, rise r, single-variable letter s, last
generator e) are ≥ 0 -/
theorem S91_KP (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) :
    let t := fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2)) (n (ws.length + 3)) W
    0 ≤ Kt (pre n W F ws) t ∧ 0 ≤ Pt (pre n W F ws) t := by
  intro t
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  set a := n (m + 1); set b := n (m + 2); set c := n (m + 3)
  have ha : 1 ≤ a := hn _
  have hb : 1 ≤ b := hn _
  have hc : 1 ≤ c := hn _
  have hP := PiT_pos n hn m
  have hD : Dom a b c W := ⟨ha, hb, hc, by nlinarith⟩
  have hreg : Ka a b c * PiT n m + b * c ≤ W + 1 := by unfold Ka; linarith
  have hWP : 2 * PiT n m - 3 ≤ W := by
    have : 6 ≤ Ka a b c := by unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ c + 2) (by norm_num) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) (by linarith : (0 : ℝ) ≤ c)]
  have hK := kp_of_tests a b c W (PiT n m) _ _ _ ha hb hc hP hreg
    (fun σ hσ => side_test r s e hr hs he 0 (by norm_num) σ hσ a b c W hD)
  have hPr := kp_of_tests a b c W (PiT n m) _ _ _ ha hb hc hP hreg
    (fun σ hσ => side_test r s e hr hs he 1 (by norm_num) σ hσ a b c W hD)
  simp only [rowX] at hK hPr
  norm_num at hK hPr
  constructor
  · have := prefix_K n hn W F hF ws hws (by rw [hlen]; exact hWP) _ _ _ hK.1 (by rw [hlen]; exact hK.2)
    unfold Kt; simp only [t, hlen]; linarith
  · have := prefix_P n hn W F hF ws hws (by rw [hlen]; exact hWP) _ _ _ hPr.1 (by rw [hlen]; exact hPr.2)
    unfold Pt; simp only [t, hlen]; linarith

end EL.S91
