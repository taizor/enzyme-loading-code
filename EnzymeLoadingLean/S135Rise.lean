/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, soundness of the rise checks, part 1.

  A condition of `gOK`, `sOK`, `kOK` is a linear form in the new row, hence a linear form Σ r x · w x in the row r before
  the rise.  `all_ok`: it is ≥ 0 when it is ≥ 0 at the vertices of the three parts; `alive_ok`: the same with the U
  vertices replaced by U + K and U + P vertices when a K or P part is alive.
-/
import EnzymeLoadingLean.S135Chain
import EnzymeLoadingLean.S140

set_option Elab.async false

namespace EL.S135
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98 EL.S140 EL.Support EL.S64 EL.Path EL.PrefixKP EL.KPStep

/-! ### the domain -/

def er (e : Bool) : ℝ := if e then 1 else 0
/-- X_j, Z_j for the size a and X = X_{j-1}, Z = Z_{j-1} -/
def Xj (e : Bool) (a X : ℝ) : ℝ := (a + 1) * X + a * er e
def Zj (e : Bool) (a Z : ℝ) : ℝ := (a + 1) * Z + a * (1 - er e)

/-- the domain of the rise checks -/
def DomR (e : Bool) (a X Z W : ℝ) : Prop := 1 ≤ a ∧ 1 ≤ Z ∧ Z + 1 ≤ X ∧ 4 * Xj e a X + 2 * Zj e a Z ≤ W + 1

noncomputable def yR (e : Bool) (x : Nat → ℝ) : Nat → Nat → ℝ := fun t j => Poly.eval x ((imgR e t).getD j one)

theorem himgR (e : Bool) : ∀ t j, lenOK ((imgR e t).getD j one) = true := by
  have o : lenOK one = true := by decide
  have a : lenOK iA = true := by decide
  have b : lenOK pX = true := by decide
  have c : lenOK iC = true := by decide
  have w : lenOK (pW e) = true := by cases e <;> decide
  intro t j
  rcases t with _ | t <;> rcases j with _ | _ | _ | _ | j <;> simp [imgR, a, b, c, w, o]

theorem chkR_sound (e : Bool) (k : KE) (h : chkR e k = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ evR (yR e x) k := by
  simp only [chkR, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV (imgR e) (himgR e) SR wR (by decide) k (by decide) hdg hH hk x hx

/-- the valuation of the point (a, X, Z, W) -/
noncomputable def yq (a X Z W : ℝ) : Nat → Nat → ℝ := fun t => if t = 0 then xs a W else v3 a X Z W

theorem yR_eq (e : Bool) (a X Z W : ℝ) :
    yR e (xG a (X - Z) Z (W + 1 - (4 * Xj e a X + 2 * Zj e a Z))) = yq a X Z W := by
  set r := W + 1 - (4 * Xj e a X + 2 * Zj e a Z) with hr
  have hX : Poly.eval (xG a (X - Z) Z r) pX = X := by simp only [pX, Poly.eval_append, gB, gC]; ring
  have hW : Poly.eval (xG a (X - Z) Z r) (pW e) = W := by
    have h : Poly.eval (xG a (X - Z) Z r) (pW e) = 4 * Xj e a X + 2 * Zj e a Z + r - 1 := by
      cases e <;> simp only [pW, pXj, pZj, Poly.eval_append, eval_scaleT, eval_mulF, gA, gC, hX, Xj, Zj, er, ite_true, ite_false,
        Bool.false_eq_true] <;> simp [cP, vw, Poly.eval, monoEval, xG] <;> ring
    rw [h, hr]; ring
  funext t j
  rcases t with _ | t
  · rcases j with _ | _ | j
    · simp [yR, yq, imgR, gA, xs]
    · simp [yR, yq, imgR, hW, xs]
    · simp [yR, yq, imgR, eval_one, xs]
  · rcases j with _ | _ | _ | _ | j
    · simp [yR, yq, imgR, gA, v3]
    · simp [yR, yq, imgR, hX, v3]
    · simp [yR, yq, imgR, gC, v3]
    · simp [yR, yq, imgR, hW, v3]
    · simp [yR, yq, imgR, eval_one, v3]

theorem chkR_ok (e : Bool) (k : KE) (h : chkR e k = true) (a X Z W : ℝ) (hD : DomR e a X Z W) : 0 ≤ evR (yq a X Z W) k := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  rw [← yR_eq e]
  exact chkR_sound e k h _ (fun i => by unfold xG; split_ifs <;> linarith)

section
variable (a X Z W : ℝ)
theorem q3 (k : Int) : Poly.eval (yq a X Z W 3) (cP k) = k := by simp only [yq]; exact cP_v3 a X Z W k
theorem q_sub (p q : KE) : evR (yq a X Z W) (subE p q) = evR (yq a X Z W) p - evR (yq a X Z W) q := ev_sub_g _ (q3 a X Z W) p q
theorem q_neg (p : KE) : evR (yq a X Z W) (negE p) = -evR (yq a X Z W) p := evR_negE _ _ (q3 a X Z W)
theorem q_c (k : Int) : evR (yq a X Z W) (cE k) = k := ev_cE_g _ (q3 a X Z W) k
theorem q_X : evR (yq a X Z W) kX = X := by simp [kX, evR, yq, Poly.eval, monoEval, v3]
theorem q_Z : evR (yq a X Z W) kZ = Z := by simp [kZ, evR, yq, Poly.eval, monoEval, v3]
theorem q_W : evR (yq a X Z W) kW = W := by simp [kW, evR, yq, Poly.eval, monoEval, v3]
theorem q_1 : evR (yq a X Z W) k1 = 1 := by rw [k1, q_c]; simp
theorem q_Xj (e : Bool) : evR (yq a X Z W) (kXj e) = Xj e a X := by
  cases e <;> simp [kXj, evR, yq, Poly.eval, monoEval, v3, Xj, er] <;> ring
theorem q_Zj (e : Bool) : evR (yq a X Z W) (kZj e) = Zj e a Z := by
  cases e <;> simp [kZj, evR, yq, Poly.eval, monoEval, v3, Zj, er] <;> ring
theorem q_V (e : Bool) : evR (yq a X Z W) (kV e) = W - Xj e a X := by rw [kV, q_sub, q_W, q_Xj]
theorem q_S (e : Bool) : evR (yq a X Z W) (kS e) = a * (X + er e) := by
  cases e <;> simp [kS, evR, yq, Poly.eval, monoEval, v3, er] <;> ring
theorem q_Hi (e : Bool) : evR (yq a X Z W) (kHi e) = Xj e a X - er e := by
  cases e <;> simp [kHi, q_sub, q_Xj, q_1, er]
theorem q_Lo (e : Bool) : evR (yq a X Z W) (kLo e) = Xj e a X - 1 + er e := by
  cases e <;> simp [kLo, q_sub, q_Xj, q_1, er]
end

/-! ### the conditions as linear forms of a block (L, p, y, q) -/

abbrev R4 := ℝ × ℝ × ℝ × ℝ
def dot (κ b : R4) : ℝ := κ.1 * b.1 + κ.2.1 * b.2.1 + κ.2.2.1 * b.2.2.1 + κ.2.2.2 * b.2.2.2

noncomputable def gC (e : Bool) (a X Z W : ℝ) : List R4 :=
  let V := W - Xj e a X
  let R := Xj e a X * (Zj e a Z + 2)
  let H := V * (Xj e a X - er e) + R
  let K := V * (Xj e a X - 1 + er e) + R
  [(1, 0, 0, 0), (Xj e a X, -V, 0, 0), (Xj e a X, V, 0, 0), (H, -V, -V, 0), (H, V, -V, 0), (K, -V, V, 0), (K, V, V, 0)]
noncomputable def sC (e : Bool) (a X Z W : ℝ) : List R4 :=
  let V := W - Xj e a X
  let H := V * (a * (X + er e)) + Xj e a X * (Zj e a Z + 1)
  [(H, -V, -V, V), (H, V, -V, V), (H, -V, V, V), (H, V, V, V)]
def qC : List R4 := [(1, -1, 0, 0), (1, 1, 0, 0), (1, 0, -1, 0), (1, 0, 1, 0)]

noncomputable def evB (y : Nat → Nat → ℝ) (b : Bl) : R4 := (evR y b.L, evR y b.p, evR y b.y, evR y b.q)

section
variable (e : Bool) (a X Z W : ℝ) (hD : DomR e a X Z W)
include hD

theorem gOK_ok (b : Bl) (h : gOK e b = true) : ∀ κ ∈ gC e a X Z W, 0 ≤ dot κ (evB (yq a X Z W) b) := by
  simp only [gOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have E := fun k (h : chkR e k = true) => chkR_ok e k h a X Z W hD
  have h1 := E _ h1; have h2 := E _ h2; have h3 := E _ h3; have h4 := E _ h4; have h5 := E _ h5; have h6 := E _ h6
  have h7 := E _ h7
  simp only [q_sub, evR, q_Xj, q_Zj, q_V, q_Hi, q_Lo, q_c, Int.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7
  intro κ hκ
  simp only [gC, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot, evB]
  · linarith
  · linarith
  · linarith
  · refine le_of_le_of_eq h4 ?_; ring
  · refine le_of_le_of_eq h5 ?_; ring
  · refine le_of_le_of_eq h6 ?_; ring
  · refine le_of_le_of_eq h7 ?_; ring

theorem sOK_ok (b : Bl) (h : sOK e b = true) : ∀ κ ∈ sC e a X Z W, 0 ≤ dot κ (evB (yq a X Z W) b) := by
  simp only [sOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have E := fun k (h : chkR e k = true) => chkR_ok e k h a X Z W hD
  have h1 := E _ h1; have h2 := E _ h2; have h3 := E _ h3; have h4 := E _ h4
  simp only [q_sub, evR, q_Xj, q_Zj, q_V, q_S, q_1] at h1 h2 h3 h4
  intro κ hκ
  simp only [sC, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl | rfl | rfl <;> simp only [dot, evB]
  · refine le_of_le_of_eq h1 ?_; ring
  · refine le_of_le_of_eq h2 ?_; ring
  · refine le_of_le_of_eq h3 ?_; ring
  · refine le_of_le_of_eq h4 ?_; ring
end

/-! ### from the row before the rise to the block -/

def bK (π : ℕ → ℝ) : R4 := (π 10, π 11, -π 12, π 18)
def bP (π : ℕ → ℝ) : R4 := (π 14, π 13, π 15, π 18)
def bQ (π : ℕ → ℝ) : R4 := (π 18, π 16, π 17, 0)
/-- the form Σ r x · w x at a vertex -/
noncomputable def sV (y : Nat → Nat → ℝ) (w : ℕ → ℝ) (v : Vec) : ℝ := (v.map (fun q => evR y q.2 * w q.1)).sum

theorem newR_ev (a X Z W : ℝ) (M : Ent) (v : Vec) (y : ℕ) :
    evR (yq a X Z W) (newR M v y) = sV (yq a X Z W) (fun x => ev M a W x y) v := by
  induction v with
  | nil => simp [newR, sV, q_c]
  | cons q v ih =>
    simp only [newR, List.foldr_cons, evR, sV, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp [yq, ev]

theorem sV_lin (y : Nat → Nat → ℝ) (w1 w2 w3 w4 : ℕ → ℝ) (c1 c2 c3 c4 : ℝ) (v : Vec) :
    c1 * sV y w1 v + c2 * sV y w2 v + c3 * sV y w3 v + c4 * sV y w4 v =
      sV y (fun x => c1 * w1 x + c2 * w2 x + c3 * w3 x + c4 * w4 x) v := by
  induction v with
  | nil => simp [sV]
  | cons q v ih => simp only [sV, List.map_cons, List.sum_cons] at ih ⊢; linear_combination ih

theorem dotK (a X Z W : ℝ) (M : Ent) (v : Vec) (κ : R4) :
    dot κ (evB (yq a X Z W) (blK M v)) = sV (yq a X Z W) (fun x => dot κ (bK (ev M a W x))) v := by
  simp only [dot, evB, blK, q_neg, newR_ev, bK]
  rw [← sV_lin]
  have : sV (yq a X Z W) (fun x => -ev M a W x 12) v = -sV (yq a X Z W) (fun x => ev M a W x 12) v := by
    have := sV_lin (yq a X Z W) (fun x => ev M a W x 12) (fun _ => 0) (fun _ => 0) (fun _ => 0) (-1) 0 0 0 v
    simp only [mul_zero, zero_mul, add_zero, neg_mul, one_mul] at this; exact this.symm
  rw [this]
theorem dotP (a X Z W : ℝ) (M : Ent) (v : Vec) (κ : R4) :
    dot κ (evB (yq a X Z W) (blP M v)) = sV (yq a X Z W) (fun x => dot κ (bP (ev M a W x))) v := by
  simp only [dot, evB, blP, newR_ev, bP]
  rw [← sV_lin]

theorem dot_add (a X Z W : ℝ) (b b' : Bl) (κ : R4) :
    dot κ (evB (yq a X Z W) (b.add b')) = dot κ (evB (yq a X Z W) b) + dot κ (evB (yq a X Z W) b') := by
  simp only [dot, evB, Bl.add, evR]; ring

/-- the new row -/
noncomputable def nv (M : Ent) (a W : ℝ) (r : ℕ → ℝ) (y : ℕ) : ℝ := ((List.range' 1 9).map (fun x => r x * ev M a W x y)).sum
def lin (r w : ℕ → ℝ) : ℝ := r 1 * w 1 + r 2 * w 2 + r 3 * w 3 + r 4 * w 4 + r 5 * w 5 + r 6 * w 6 + r 7 * w 7 + r 8 * w 8 + r 9 * w 9

theorem nvK (M : Ent) (a W : ℝ) (r : ℕ → ℝ) (κ : R4) : dot κ (bK (nv M a W r)) = lin r (fun x => dot κ (bK (ev M a W x))) := by
  simp only [dot, bK, nv, sum9, lin]; ring
theorem nvP (M : Ent) (a W : ℝ) (r : ℕ → ℝ) (κ : R4) : dot κ (bP (nv M a W r)) = lin r (fun x => dot κ (bP (ev M a W x))) := by
  simp only [dot, bP, nv, sum9, lin]; ring
theorem nvQ (M : Ent) (a W : ℝ) (r : ℕ → ℝ) (κ : R4) : dot κ (bQ (nv M a W r)) = lin r (fun x => dot κ (bQ (ev M a W x))) := by
  simp only [dot, bQ, nv, sum9, lin]; ring

/-! ### the vertices -/

/-- a row before the rise: the U part in the polygon or zero, the K and P parts quantified -/
def RowOK (e : Bool) (X Z W : ℝ) (r : ℕ → ℝ) : Prop :=
  ((r 1 = 1 ∧ ∀ u, ip u (r 2, r 3) ≤ Fs (!e) X Z u) ∨ (r 1 = 0 ∧ r 2 = 0 ∧ r 3 = 0)) ∧
    Kq X W (r 1) (kT r) ∧ Kq X W (r 1) (pT r)

theorem poly_dual (X Z b c u w : ℝ) (h1 : 0 ≤ u + X * b - Z * c) (h2 : 0 ≤ u + (Z + 1) * b - (X - 1) * c) (h3 : 0 ≤ u + X * b)
    (h4 : 0 ≤ u + X * c) (h5 : 0 ≤ u - Z * b + X * c) (h6 : 0 ≤ u - (X - 1) * b + (Z + 1) * c) (h7 : 0 ≤ u - (X - 1) * b)
    (h8 : 0 ≤ u - (X - 1) * c) (hw : w ≤ FsE X Z (-b, -c)) : 0 ≤ u - w := by
  have : FsE X Z (-b, -c) ≤ u := by
    unfold FsE; simp only
    split_ifs
    · linarith
    · linarith
    · rcases max_cases (-b) (-c) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · linarith
    · linarith
    · rcases max_cases (- -b) (- -c) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  linarith

section
variable (e : Bool) (a X Z W : ℝ) (w : ℕ → ℝ)

theorem u_ok (h : ∀ v ∈ vU e, 0 ≤ sV (yq a X Z W) w v) (y : Row) (hy : ∀ u, ip u y ≤ Fs (!e) X Z u) :
    0 ≤ w 1 + y.1 * w 2 + y.2 * w 3 := by
  simp only [vU, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sV,
    List.sum_cons, List.sum_nil] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hy := hy (-w 2, -w 3)
  cases e
  · simp only [Bool.false_eq_true, ite_false, evR, q_1, q_neg, q_sub, q_X, q_Z, q_c, Int.cast_zero] at h1 h2 h3 h4 h5 h6 h7 h8
    simp only [ip, Fs, Bool.not_false, ite_true] at hy
    have := poly_dual X Z (-w 2) (-w 3) (w 1) _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (le_of_le_of_eq hy (by simp))
    linarith
  · simp only [ite_true, evR, q_1, q_neg, q_sub, q_X, q_Z, q_c, Int.cast_zero] at h1 h2 h3 h4 h5 h6 h7 h8
    simp only [ip, Fs, Bool.not_true, Bool.false_eq_true, ite_false] at hy
    have := poly_dual X Z (w 2) (w 3) (w 1) _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hy
    linarith

/-- a K or P row: scaled by D₁ / (W - X) -/
theorem kq_vert (V X c D1 D2 A B C u : ℝ) (hV : 0 < V) (h2 : |D2| * V ≤ X * D1) (h1 : |c| * V ≤ D1) (hD : 0 ≤ D1)
    (g1 : 0 ≤ u + (A + V * B + X * C)) (g2 : 0 ≤ u + (A + V * B - X * C)) (g3 : 0 ≤ u + (-A + V * B + X * C))
    (g4 : 0 ≤ u + (-A + V * B - X * C)) : 0 ≤ D1 * u + V * (c * A + D1 * B + D2 * C) := by
  have k1 : -(D1 * |A|) ≤ V * (c * A) := by
    have := neg_abs_le (c * A); rw [abs_mul] at this
    have q := mul_le_mul_of_nonneg_right h1 (abs_nonneg A)
    have q2 := mul_le_mul_of_nonneg_left this hV.le
    linarith
  have k2 : -(X * D1 * |C|) ≤ V * (D2 * C) := by
    have := neg_abs_le (D2 * C); rw [abs_mul] at this
    have q := mul_le_mul_of_nonneg_right h2 (abs_nonneg C)
    have q2 := mul_le_mul_of_nonneg_left this hV.le
    linarith
  have k3 : 0 ≤ u + (V * B - |A| - X * |C|) := by
    rcases abs_cases A with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases C with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith
  have := mul_nonneg hD k3
  linarith

theorem k_verts (u : ℝ) (h : ∀ v ∈ vK, 0 ≤ u + sV (yq a X Z W) w v) :
    0 ≤ u + (w 4 + (W - X) * w 5 + X * w 6) ∧ 0 ≤ u + (w 4 + (W - X) * w 5 - X * w 6) ∧
      0 ≤ u + (-w 4 + (W - X) * w 5 + X * w 6) ∧ 0 ≤ u + (-w 4 + (W - X) * w 5 - X * w 6) := by
  simp only [vK, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sV,
    List.sum_cons, List.sum_nil, q_1, q_neg, q_sub, q_X, q_W] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem p_verts (u : ℝ) (h : ∀ v ∈ vP, 0 ≤ u + sV (yq a X Z W) w v) :
    0 ≤ u + (w 7 + (W - X) * w 9 + X * w 8) ∧ 0 ≤ u + (w 7 + (W - X) * w 9 - X * w 8) ∧
      0 ≤ u + (-w 7 + (W - X) * w 9 + X * w 8) ∧ 0 ≤ u + (-w 7 + (W - X) * w 9 - X * w 8) := by
  simp only [vP, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sV,
    List.sum_cons, List.sum_nil, q_1, q_neg, q_sub, q_X, q_W] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable (r : ℕ → ℝ) (hr : RowOK e X Z W r) (hV : 0 < W - X)
include hr hV

/-- the K and P parts -/
theorem kp_ok (hk : ∀ v ∈ vK, 0 ≤ sV (yq a X Z W) w v) (hp : ∀ v ∈ vP, 0 ≤ sV (yq a X Z W) w v) :
    0 ≤ r 4 * w 4 + r 5 * w 5 + r 6 * w 6 ∧ 0 ≤ r 7 * w 7 + r 9 * w 9 + r 8 * w 8 := by
  obtain ⟨-, ⟨k0, k1, k2, -⟩, ⟨p0, p1, p2, -⟩⟩ := hr
  obtain ⟨a1, a2, a3, a4⟩ := k_verts a X Z W w 0 (fun v hv => by rw [zero_add]; exact hk v hv)
  obtain ⟨b1, b2, b3, b4⟩ := p_verts a X Z W w 0 (fun v hv => by rw [zero_add]; exact hp v hv)
  have q1 := kq_vert _ X _ _ _ (w 4) (w 5) (w 6) 0 hV k1 k2 k0 a1 a2 a3 a4
  have q2 := kq_vert _ X _ _ _ (w 7) (w 9) (w 8) 0 hV p1 p2 p0 b1 b2 b3 b4
  rw [mul_zero, zero_add] at q1 q2
  exact ⟨(mul_nonneg_iff_of_pos_left hV).1 q1, (mul_nonneg_iff_of_pos_left hV).1 q2⟩

theorem all_ok (h : ∀ v ∈ vU e ++ vK ++ vP, 0 ≤ sV (yq a X Z W) w v) : 0 ≤ lin r w := by
  simp only [List.mem_append] at h
  obtain ⟨h1, h2⟩ := kp_ok e a X Z W w r hr hV (fun v hv => h v (Or.inl (Or.inr hv))) (fun v hv => h v (Or.inr hv))
  have h3 : 0 ≤ r 1 * w 1 + r 2 * w 2 + r 3 * w 3 := by
    rcases hr.1 with ⟨e1, hy⟩ | ⟨e1, e2, e3⟩
    · have := u_ok e a X Z W w (fun v hv => h v (Or.inl (Or.inl hv))) _ hy
      rw [e1]; linarith
    · rw [e1, e2, e3]; simp
  unfold lin; linarith

/-- the K and P parts, with a dead U part or with the pairs -/
theorem alive_ok (hk : ∀ v ∈ vK ++ vP, 0 ≤ sV (yq a X Z W) w v)
    (hp : ∀ v ∈ vU e, ∀ u ∈ vK ++ vP, 0 ≤ sV (yq a X Z W) w v + sV (yq a X Z W) w u)
    (ha : r 1 = 0 ∨ kT r ≠ (0, 0, 0) ∨ pT r ≠ (0, 0, 0)) : 0 ≤ lin r w := by
  simp only [List.mem_append] at hk
  obtain ⟨h1, h2⟩ := kp_ok e a X Z W w r hr hV (fun v hv => hk v (Or.inl hv)) (fun v hv => hk v (Or.inr hv))
  rcases hr.1 with ⟨e1, hy⟩ | ⟨e1, e2, e3⟩
  swap
  · unfold lin; rw [e1, e2, e3]; linarith
  -- the U value plus a K vertex (or a P vertex) is ≥ 0
  have hu : ∀ u ∈ vK ++ vP, 0 ≤ (w 1 + r 2 * w 2 + r 3 * w 3) + sV (yq a X Z W) w u := by
    intro u hu
    have := u_ok e a X Z W (fun x => w x + if x = 1 then sV (yq a X Z W) w u else 0) (fun v hv => ?_) _ hy
    · simp only [ite_true, OfNat.ofNat_ne_one, ite_false, add_zero] at this; linarith
    · refine le_of_le_of_eq (hp v hv u hu) ?_
      simp only [vU, List.mem_map] at hv
      obtain ⟨q, -, rfl⟩ := hv
      simp only [sV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true, OfNat.ofNat_ne_one, ite_false, q_1]; ring
  simp only [List.mem_append] at hu
  set U := w 1 + r 2 * w 2 + r 3 * w 3 with hU
  obtain ⟨-, ⟨k0, k1, k2, k3⟩, ⟨p0, p1, p2, p3⟩⟩ := hr
  rw [e1] at k3 p3
  -- U ≥ 0, or it is paid by a part with D₁ ≥ W - X
  have pay : ∀ D S : ℝ, W - X ≤ D → 0 ≤ D * U + (W - X) * S → 0 ≤ S → 0 ≤ U + S := by
    intro D S hD h hS
    rcases le_total 0 U with h' | h'
    · linarith
    · have : D * U ≤ (W - X) * U := mul_le_mul_of_nonpos_right hD h'
      have : 0 ≤ (W - X) * (U + S) := by linarith
      exact (mul_nonneg_iff_of_pos_left hV).1 this
  have hf : lin r w = U + (r 4 * w 4 + r 5 * w 5 + r 6 * w 6) + (r 7 * w 7 + r 9 * w 9 + r 8 * w 8) := by
    unfold lin; rw [e1, hU]; ring
  rw [hf]
  rcases ha with h | h | h
  · rw [e1] at h; norm_num at h
  · obtain ⟨a1, a2, a3, a4⟩ := k_verts a X Z W w U (fun v hv => hu v (Or.inl hv))
    have q1 := kq_vert _ X _ _ _ (w 4) (w 5) (w 6) U hV k1 k2 k0 a1 a2 a3 a4
    have := pay _ _ (k3.resolve_left h |>.resolve_left one_ne_zero) q1 h1
    simp only [kT] at this; linarith
  · obtain ⟨a1, a2, a3, a4⟩ := p_verts a X Z W w U (fun v hv => hu v (Or.inr hv))
    have q1 := kq_vert _ X _ _ _ (w 7) (w 9) (w 8) U hV p1 p2 p0 a1 a2 a3 a4
    have := pay _ _ (p3.resolve_left h |>.resolve_left one_ne_zero) q1 h2
    simp only [pT] at this; linarith
end

end EL.S135
