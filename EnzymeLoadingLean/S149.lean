/-
  Phase 41: **the open-start paths (Propositions S140 to S149)**: every connected word of an open-start path has value
  ≥ 0.  `S149_raw`: without a bounce, every T ≥ 2, for W + 1 ≥ n₀ M (3 n_L + 4) + M.  `open_all`: every connected word,
  T = m + 4 ≥ 4 and W ≥ W*(n', n₀, …, n_L) (the threshold of Proposition S60); bounces are Theorem S98.
-/
import EnzymeLoadingLean.S149CheckRise
import EnzymeLoadingLean.S140

set_option Elab.async false

namespace EL.S149
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Words EL.Path EL.S58 EL.S98 EL.S140

theorem chkH_sound (w : Poly) (hw : lenOK w = true) (e : KE) (h : chkH w e = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evR (yG w x) e := by
  simp only [chkH, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV (imgOf w) (himgG w hw) 6 48 (by decide) e (by decide) hdg hH hk x hx

theorem gWo (a b c r : ℝ) : Poly.eval (xG a b c r) iWo = 7 * (a * b * (c + 1)) - 1 + r := by
  simp only [iWo, Poly.eval_append, eval_scaleT, eval_mulF, gA, gB, gC]
  simp [cP, vw, Poly.eval, monoEval, xG]; ring
theorem gWl (a b c r : ℝ) : Poly.eval (xG a b c r) iWl = a * b * (3 * c + 4) + b - 1 + r := by
  simp only [iWl, Poly.eval_append, eval_scaleT, eval_mulF, gA, gB, gC]
  simp [cP, vw, Poly.eval, monoEval, xG]; ring

/-! ### the two cones -/

/-- level 1: the hexagon |y₁|, |y₂|, |y₁ + y₂| ≤ B, |y₁ - y₂| ≤ D, and the two blocks -/
def CLH (B D : ℝ) (l : ℕ → ℝ) : Prop :=
  |l 2| ≤ B * l 1 ∧ |l 3| ≤ B * l 1 ∧ |l 2 + l 3| ≤ B * l 1 ∧ |l 2 - l 3| ≤ D * l 1 ∧
    |l 6| + |l 4| ≤ l 5 ∧ |l 8| + |l 7| ≤ l 9
/-- level 2 -/
def CLO (D : ℝ) (l : ℕ → ℝ) : Prop :=
  |l 11| ≤ l 10 ∧ |l 12| ≤ D * l 10 ∧ |l 13| ≤ l 14 ∧ |l 15| ≤ D * l 14 ∧ |l 16| ≤ l 18 ∧ |l 17| ≤ l 18

theorem CLH_zero (B D : ℝ) (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 1 → l y = 0) : CLH B D l := by
  unfold CLH
  rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide), h 3 (by decide) (by decide), h 4 (by decide) (by decide),
    h 5 (by decide) (by decide), h 6 (by decide) (by decide), h 7 (by decide) (by decide), h 8 (by decide) (by decide),
    h 9 (by decide) (by decide)]; simp
theorem CLO_zero (D : ℝ) (l : ℕ → ℝ) (h : ∀ y < 20, levN y = 2 → l y = 0) : CLO D l := by
  unfold CLO
  rw [h 10 (by decide) (by decide), h 11 (by decide) (by decide), h 12 (by decide) (by decide),
    h 13 (by decide) (by decide), h 14 (by decide) (by decide), h 15 (by decide) (by decide),
    h 16 (by decide) (by decide), h 17 (by decide) (by decide), h 18 (by decide) (by decide)]; simp

/-- p u + q v ≥ - α f on the hexagon, from the eight vertices (±B, 0), (0, ±B), ±(B, -E), ±(E, -B) -/
theorem hex (α p q f u v B E : ℝ) (hu : |u| ≤ B * f) (hv : |v| ≤ B * f) (hs : |u + v| ≤ B * f)
    (hd : |u - v| ≤ (B + E) * f) (hf : 0 ≤ f) (h1 : |B * p| ≤ α) (h2 : |B * q| ≤ α) (h3 : |B * p - E * q| ≤ α)
    (h4 : |E * p - B * q| ≤ α) : 0 ≤ f * α + u * p + v * q := by
  rw [abs_le] at *
  obtain ⟨u1, u2⟩ := hu; obtain ⟨v1, v2⟩ := hv; obtain ⟨s1, s2⟩ := hs; obtain ⟨d1, d2⟩ := hd
  have A1 := mul_le_mul_of_nonneg_left h1.1 hf; have A2 := mul_le_mul_of_nonneg_left h1.2 hf
  have B1 := mul_le_mul_of_nonneg_left h2.1 hf; have B2 := mul_le_mul_of_nonneg_left h2.2 hf
  have C1 := mul_le_mul_of_nonneg_left h3.1 hf; have C2 := mul_le_mul_of_nonneg_left h3.2 hf
  have D1 := mul_le_mul_of_nonneg_left h4.1 hf; have D2 := mul_le_mul_of_nonneg_left h4.2 hf
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · rcases le_total p q with h | h
    · have a := mul_le_mul_of_nonneg_left s1 hp
      have b := mul_le_mul_of_nonneg_left v1 (sub_nonneg.2 h); linarith
    · have a := mul_le_mul_of_nonneg_left s1 hq
      have b := mul_le_mul_of_nonneg_left u1 (sub_nonneg.2 h); linarith
  · rcases le_total p (-q) with h | h
    · have a := mul_le_mul_of_nonneg_left d1 hp
      have b := mul_le_mul_of_nonneg_left v2 (by linarith : 0 ≤ -q - p); linarith
    · have a := mul_le_mul_of_nonneg_left d1 (neg_nonneg.2 hq)
      have b := mul_le_mul_of_nonneg_left u1 (by linarith : 0 ≤ p + q); linarith
  · rcases le_total (-p) q with h | h
    · have a := mul_le_mul_of_nonneg_left d2 (neg_nonneg.2 hp)
      have b := mul_le_mul_of_nonneg_left v1 (by linarith : 0 ≤ q + p); linarith
    · have a := mul_le_mul_of_nonneg_left d2 hq
      have b := mul_le_mul_of_nonneg_left u2 (by linarith : 0 ≤ -p - q); linarith
  · rcases le_total p q with h | h
    · have a := mul_le_mul_of_nonneg_left s2 (neg_nonneg.2 hq)
      have b := mul_le_mul_of_nonneg_left u2 (sub_nonneg.2 h); linarith
    · have a := mul_le_mul_of_nonneg_left s2 (neg_nonneg.2 hp)
      have b := mul_le_mul_of_nonneg_left v2 (sub_nonneg.2 h); linarith

/-- a left row in `CLO D` against a right column in `CR2 D` -/
theorem pair2 (D : ℝ) (l r : ℕ → ℝ) (hs : Supp 2 l) (hl : CLO D l) (hr : CR2 D r) :
    0 ≤ ∑ x ∈ range 20, l x * r x := by
  rw [sum_lev2 _ (fun x hx hn => by rw [hs x hx hn, zero_mul])]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hl
  obtain ⟨c1, c2, c3⟩ := hr
  have key : ∀ m u v M U V D : ℝ, |u| ≤ m → |v| ≤ D * m → |U| + D * |V| ≤ M → 0 ≤ m * M + u * U + v * V := by
    intro m u v M U V D h1 h2 h3
    have h0 : 0 ≤ m := (abs_nonneg _).trans h1
    have b1 := neg_abs_le (u * U); have b2 := neg_abs_le (v * V)
    rw [abs_mul] at b1 b2
    have d1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg U)
    have d2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg V)
    have d3 := mul_le_mul_of_nonneg_left h3 h0
    nlinarith
  have e1 := key _ _ _ _ _ _ _ a1 a2 c1
  have e2 := key _ _ _ _ _ _ _ a3 a4 c2
  have e3 := key _ _ _ _ _ _ 1 a5 (by rwa [one_mul]) (by rwa [one_mul] : _ ≤ r 18)
  linarith

/-! ### soundness for a general valuation -/

section
variable (y : Nat → Nat → ℝ) (h3 : ∀ k : Int, Poly.eval (y 3) (cP k) = k)
include h3

theorem absC_g (chk : KE → Bool) (S : ∀ e, chk e = true → 0 ≤ evR y e) (u v : KE) (h : absC chk u v = true) :
    |evR y v| ≤ evR y u := by
  simp only [absC, Bool.and_eq_true] at h
  have h1 := S _ h.1; have h2 := S _ h.2
  rw [ev_sub_g y h3] at h1; simp only [evR] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem scl_g (D S : KE) (m u : Nat) (l : ℕ → ℝ) (h : ∀ ψ ∈ scl D S m u, 0 ≤ evF y ψ l) :
    |evR y S * l u| ≤ evR y D * l m := by
  simp only [scl, sgs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, evF, List.sum_cons, List.sum_nil, evR, one', mone, ev_cE_g y h3] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dia_g (D : KE) (s : Int) (l : ℕ → ℝ) (h : ∀ ψ ∈ dia D (cE s), 0 ≤ evF y ψ l) :
    |l 2 + s * l 3| ≤ evR y D * l 1 := by
  simp only [dia, sgs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, evF, List.sum_cons, List.sum_nil, evR, one', mone, ev_cE_g y h3] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem H1_g (B D : KE) (l : ℕ → ℝ) (h : ∀ ψ ∈ H1 B D, 0 ≤ evF y ψ l) : CLH (evR y B) (evR y D) l := by
  simp only [H1, List.mem_append, or_imp, forall_and] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩ := h
  have o : evR y one' = 1 := by simp [one', ev_cE_g y h3]
  have e1 := scl_g y h3 _ _ _ _ l h1; have e2 := scl_g y h3 _ _ _ _ l h2
  have e3 := dia_g y h3 _ 1 l h3'; have e4 := dia_g y h3 _ (-1) l h4
  have e5 := tri_g y h3 _ _ _ _ _ _ l h5; have e6 := tri_g y h3 _ _ _ _ _ _ l h6
  rw [o] at e1 e2 e5 e6
  rw [one_mul] at e1 e2
  push_cast at e3 e4
  exact ⟨e1, e2, by rwa [one_mul] at e3, by rwa [neg_one_mul, ← sub_eq_add_neg] at e4, by linarith, by linarith⟩

theorem duo_g (m u : Nat) (l : ℕ → ℝ) (h : ∀ ψ ∈ duo m u, 0 ≤ evF y ψ l) : |l u| ≤ l m := by
  simp only [duo, sgs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, evF, List.sum_cons, List.sum_nil, one', mone, ev_cE_g y h3] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the functionals of the level-2 cone, for every D' with D ≤ S D', S > 0 -/
theorem O2_g (D S : KE) (D' : ℝ) (hS : 0 < evR y S) (hD : evR y D ≤ evR y S * D') (l : ℕ → ℝ)
    (h : ∀ ψ ∈ O2, 0 ≤ evF y ψ l) (h' : ∀ ψ ∈ O2k D S, 0 ≤ evF y ψ l) : CLO D' l := by
  simp only [O2, O2k, List.mem_append, or_imp, forall_and] at h h'
  obtain ⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩ := h
  obtain ⟨h5, h6⟩ := h'
  have e1 := duo_g y h3 _ _ l h1; have e2 := duo_g y h3 _ _ l h2
  have key : ∀ m u : ℝ, 0 ≤ m → |evR y S * u| ≤ evR y D * m → |u| ≤ D' * m := by
    intro m u hm hu
    rw [abs_mul, abs_of_pos hS] at hu
    have := mul_le_mul_of_nonneg_right hD hm
    exact le_of_mul_le_mul_left (by linarith : evR y S * |u| ≤ evR y S * (D' * m)) hS
  exact ⟨e1, key _ _ ((abs_nonneg _).trans e1) (scl_g y h3 _ _ _ _ l h5), e2,
    key _ _ ((abs_nonneg _).trans e2) (scl_g y h3 _ _ _ _ l h6), duo_g y h3 _ _ l h3', duo_g y h3 _ _ l h4⟩

/-- a functional on the level-1 cone -/
theorem onH_g (chk : KE → Bool) (S : ∀ e, chk e = true → 0 ≤ evR y e) (B E : KE) (hB : 0 < evR y B) (φ : Nat → KE)
    (h : onH chk B E φ = true) (l : ℕ → ℝ) (hs : Supp 1 l) (hl : CLH (evR y B) (evR y B + evR y E) l) :
    0 ≤ ∑ x ∈ range 20, l x * evR y (φ x) := by
  simp only [onH, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have A := absC_g y h3 chk S
  have k1 := A _ _ h1; have k2 := A _ _ h2; have k3 := A _ _ h3'; have k4 := A _ _ h4
  have k5 := A _ _ h5; have k6 := A _ _ h6; have k7 := A _ _ h7; have k8 := A _ _ h8
  rw [ev_sub_g y h3] at k3 k4
  simp only [evR] at k1 k2 k3 k4
  rw [sum_lev1 _ (fun x hx hn => by rw [hs x hx hn, zero_mul])]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hl
  have hf : 0 ≤ l 1 := (mul_nonneg_iff_of_pos_left hB).1 ((abs_nonneg _).trans c1)
  have e1 := hex _ _ _ _ _ _ _ _ c1 c2 c3 c4 hf k1 k2 k3 k4
  have e2 := lin_cone1 _ _ _ _ _ _ c5 k5 k6
  have e3 := lin_cone1 _ _ _ _ _ _ c6 k7 k8
  linarith

/-- the next left row, k = 0, 1, 2 the slot of the tier size n -/
theorem pullL_g (k : ℕ) (n W : ℝ) (hk : y k = xs n W) (M : Ent) (l l' : ℕ → ℝ)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M n W x y) (ψ : Fnl) (hψ : ∀ q ∈ ψ, q.1 < 20) :
    evF y ψ l' = ∑ x ∈ range 20, l x * evR y (pullL k M ψ x) :=
  pull_sum _ (fun x y => ev M n W x y) (pullL k M) (fun x => by simp [pullL, ev_cE_g y h3])
    (fun q ψ x => by simp only [pullL, List.foldr_cons, evR, hk, ev]) l l' ψ (fun q hq => hl' _ (hψ q hq))

/-- the functionals of a first row -/
theorem pullL0_g (n W : ℝ) (hk : y 0 = xs n W) (M : Ent) (l : ℕ → ℝ) (hl : ∀ y < 20, l y = ev M n W 0 y) (ψ : Fnl)
    (hψ : ∀ q ∈ ψ, q.1 < 20) : evF y ψ l = evR y (pullL 0 M ψ 0) := by
  induction ψ with
  | nil => simp [evF, pullL, ev_cE_g y h3]
  | cons q ψ ih =>
    have e : evF y (q :: ψ) l = evR y q.2 * l q.1 + evF y ψ l := by simp [evF]
    rw [e, ih (fun q' hq' => hψ q' (List.mem_cons_of_mem _ hq')), hl _ (hψ q List.mem_cons_self)]
    simp only [pullL, List.foldr_cons, evR, hk, ev]

theorem pullR2_g (n W : ℝ) (hk : y 2 = xs n W) (M : Ent) (r : ℕ → ℝ) (hr : ∀ x < 20, r x = ev M n W x 19) (ψ : Fnl)
    (hψ : ∀ q ∈ ψ, q.1 < 20) : evF y ψ r = evR y (pullR 2 M ψ 19) := by
  induction ψ with
  | nil => simp [evF, pullR, ev_cE_g y h3]
  | cons q ψ ih =>
    have e : evF y (q :: ψ) r = evR y q.2 * r q.1 + evF y ψ r := by simp [evF]
    rw [e, ih (fun q' hq' => hψ q' (List.mem_cons_of_mem _ hq')), hr _ (hψ q List.mem_cons_self)]
    simp only [pullR, List.foldr_cons, evR, hk, ev]

/-- a functional pulled back into the dual cone of `CLO D` -/
theorem dual_g (chk : KE → Bool) (S : ∀ e, chk e = true → 0 ≤ evR y e) (D : KE) (φ : Nat → KE)
    (h : (R2 D).all (fun ψ => chk (ψ.foldr (fun q acc => .add (.mul q.2 (φ q.1)) acc) (cE 0))) = true) :
    CR2 (evR y D) (fun x => evR y (φ x)) := by
  refine R2_g y h3 D _ (fun ψ hψ => ?_)
  have := S _ (List.all_eq_true.1 h ψ hψ)
  refine le_of_le_of_eq this ?_
  clear hψ this
  induction ψ with
  | nil => simp [evF, ev_cE_g y h3]
  | cons q ψ ih =>
    have e : ∀ l : ℕ → ℝ, evF y (q :: ψ) l = evR y q.2 * l q.1 + evF y ψ l := fun l => by simp [evF]
    rw [e, ← ih]; simp only [List.foldr_cons, evR]

end

/-! ### one letter -/

theorem st_H1 (B D : KE) : (H1 B D).all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 1)) = true := rfl
theorem st_O2 : O2.all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 2)) = true := rfl
theorem st_O2k (D S : KE) : (O2k D S).all (fun ψ => ψ.all (fun q => decide (q.1 < 20) && levN q.1 == 2)) = true := rfl

/-- a start 0 → 1 -/
theorem st1_step (M : Ent) (hM : st1W M = true) (a W : ℝ) (ha : 1 ≤ a) (hW : 7 * a ≤ W + 1) (l : ℕ → ℝ)
    (hl : ∀ y < 20, l y = ev M a W 0 y) : CLH (2 * a) (2 * a + 1) l := by
  simp only [st1W, Bool.or_eq_true] at hM
  rcases hM with h | h
  · exact CLH_zero _ _ _ (fun y hy hq => by rw [hl y hy]; exact blk_ev M 0 1 h a W 0 y (by decide) hq)
  · set ρ := W + 1 - a * 1 * (3 * 1 + 4) with hρ
    have hw : Poly.eval (xG a 1 1 ρ) iWe = W := by rw [gWe, hρ]; ring
    have hx : ∀ i, 0 ≤ xG a 1 1 ρ i := by intro i; unfold xG; split_ifs <;> linarith
    have S := fun e he => chkG_sound iWe (by decide) e he _ hx
    have h3 : ∀ k : Int, Poly.eval (yG iWe (xG a 1 1 ρ) 3) (cP k) = k := fun k => by
      rw [yG3 a 1 1 ρ iWe W hw, cP_v3]
    have eB : evR (yG iWe (xG a 1 1 ρ)) Ds = 2 * a := by simp [Ds, evR, yG3 a 1 1 ρ iWe W hw, Poly.eval, monoEval, v3]
    have eD : evR (yG iWe (xG a 1 1 ρ)) (.add Ds one') = 2 * a + 1 := by
      simp only [evR] at eB ⊢; rw [eB]; simp [one', cE, evR, h3]
    rw [← eD, ← eB]
    refine H1_g _ h3 _ _ l (fun ψ hψ => ?_)
    rw [pullL0_g _ h3 a W (yG0 a 1 1 ρ iWe W hw) M l hl ψ (fun q hq => (st_get (st_H1 _ _) ψ hψ q hq).1)]
    exact S _ (List.all_eq_true.1 h ψ hψ)

section
variable (a b c W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hW : 7 * (a * b * (c + 1)) ≤ W + 1)
include ha hb hc hW

/-- the valuation of the middle letters from level 1 -/
theorem mid1_val : ∃ y : Nat → Nat → ℝ, (∀ k : Int, Poly.eval (y 3) (cP k) = k) ∧ y 2 = xs c W ∧
    (∀ e, chkG iWo e = true → 0 ≤ evR y e) ∧ (∀ e, chkH iWo e = true → 0 ≤ evR y e) ∧
    evR y Bo = (2 * a + 1) * b - 1 ∧ evR y Eo = b ∧ evR y Bo' = (2 * a + 1) * (b * (c + 1)) - 1 ∧
    evR y Eo' = b * (c + 1) ∧ evR y Wo = W ∧
    evR y WD = W * ((2 * a + 1) * (b * (c + 1)) - 1) + 4 * a * (b * (c + 1)) ^ 2 := by
  set ρ := W + 1 - 7 * (a * b * (c + 1)) with hρ
  have hw : Poly.eval (xG a b c ρ) iWo = W := by rw [gWo, hρ]; ring
  have hx : ∀ i, 0 ≤ xG a b c ρ i := by intro i; unfold xG; split_ifs <;> linarith
  have e3 := yG3 a b c ρ iWo W hw
  refine ⟨yG iWo (xG a b c ρ), fun k => by rw [e3, cP_v3], yG2 a b c ρ iWo W hw,
    fun e he => chkG_sound iWo (by decide) e he _ hx, fun e he => chkH_sound iWo (by decide) e he _ hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Bo, De, evR, e3, Poly.eval, monoEval, v3]; ring
  · simp [Eo, evR, e3, Poly.eval, monoEval, v3]
  · simp [Bo', evR, e3, Poly.eval, monoEval, v3]; ring
  · simp [Eo', evR, e3, Poly.eval, monoEval, v3]; ring
  · simp [Wo, evR, e3, Poly.eval, monoEval, v3]
  · simp [WD, Wo, Bo', Eo', evR, e3, Poly.eval, monoEval, v3]; ring

variable (M : Ent) (l l' : ℕ → ℝ) (hs : Supp 1 l) (hl : CLH ((2 * a + 1) * b - 1) ((2 * a + 1) * b - 1 + b) l)
  (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M c W x y)
include hs hl hl'

theorem m11_step (hM : m11W M = true) :
    CLH ((2 * a + 1) * (b * (c + 1)) - 1) ((2 * a + 1) * (b * (c + 1)) - 1 + b * (c + 1)) l' := by
  simp only [m11W, Bool.or_eq_true] at hM
  rcases hM with h | h
  · exact CLH_zero _ _ _ (left_zero M c W 1 1 h l l' hs hl')
  · obtain ⟨y, h3, y2, S, -, e1, e2, e3, e4, -, -⟩ := mid1_val a b c W ha hb hc hW
    have eD : evR y (.add Bo' Eo') = (2 * a + 1) * (b * (c + 1)) - 1 + b * (c + 1) := by
      simp only [evR] at e3 e4 ⊢; rw [e3, e4]
    rw [← eD, ← e3]
    refine H1_g y h3 _ _ l' (fun ψ hψ => ?_)
    rw [pullL_g y h3 2 c W y2 M l l' hl' ψ (fun q hq => (st_get (st_H1 _ _) ψ hψ q hq).1)]
    exact onH_g y h3 _ S Bo Eo (by rw [e1]; nlinarith) _ (List.all_eq_true.1 h ψ hψ) l hs (by rw [e1, e2]; exact hl)

/-- a rise 1 → 2: the ratio |kp| / kt is at most D' as soon as W D' ≥ W B' + 4 a Π'² -/
theorem m12_step (hM : m12W M = true) (D' : ℝ)
    (hD : W * ((2 * a + 1) * (b * (c + 1)) - 1) + 4 * a * (b * (c + 1)) ^ 2 ≤ W * D') : CLO D' l' := by
  simp only [m12W, Bool.or_eq_true, Bool.and_eq_true] at hM
  rcases hM with h | ⟨h, h'⟩
  · exact CLO_zero _ _ (left_zero M c W 1 2 h l l' hs hl')
  · obtain ⟨y, h3, y2, S, S', e1, e2, -, -, e5, e6⟩ := mid1_val a b c W ha hb hc hW
    have hWp : 0 < W := by nlinarith [mul_le_mul ha hb zero_le_one (by linarith)]
    have hB : 0 < evR y Bo := by rw [e1]; nlinarith
    refine O2_g y h3 WD Wo D' (by rw [e5]; exact hWp) (by rw [e5, e6]; exact hD) l' (fun ψ hψ => ?_) (fun ψ hψ => ?_)
    · rw [pullL_g y h3 2 c W y2 M l l' hl' ψ (fun q hq => (st_get st_O2 ψ hψ q hq).1)]
      exact onH_g y h3 _ S Bo Eo hB _ (List.all_eq_true.1 h ψ hψ) l hs (by rw [e1, e2]; exact hl)
    · rw [pullL_g y h3 2 c W y2 M l l' hl' ψ (fun q hq => (st_get (st_O2k _ _) ψ hψ q hq).1)]
      exact onH_g y h3 _ S' Bo Eo hB _ (List.all_eq_true.1 h' ψ hψ) l hs (by rw [e1, e2]; exact hl)
end

/-- a middle letter at level 2 -/
theorem m22_step (M : Ent) (hM : m22W M = true) (a b W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hW : 2 * ((a + 2) * (b + 1)) ≤ W + 1) (l l' : ℕ → ℝ) (hs : Supp 2 l) (hl : CLO (a + 1) l)
    (hl' : ∀ y < 20, l' y = ∑ x ∈ range 20, l x * ev M b W x y) : CLO ((b + 1) * (a + 2) - 1) l' := by
  simp only [m22W, Bool.or_eq_true] at hM
  rcases hM with h | h
  · exact CLO_zero _ _ (left_zero M b W 2 2 h l l' hs hl')
  · set ρ := W + 1 - 2 * ((a + 2) * (b + 1)) with hρ
    have hw : Poly.eval (xG a b 1 ρ) iWm = W := by rw [gWm, hρ]; ring
    have hx : ∀ i, 0 ≤ xG a b 1 ρ i := by intro i; unfold xG; split_ifs <;> linarith
    have S := fun e he => chkG_sound iWm (by decide) e he _ hx
    have h3 : ∀ k : Int, Poly.eval (yG iWm (xG a b 1 ρ) 3) (cP k) = k := fun k => by rw [yG3 a b 1 ρ iWm W hw, cP_v3]
    have eD : evR (yG iWm (xG a b 1 ρ)) Dm = a + 1 := by
      simp [Dm, evR, yG3 a b 1 ρ iWm W hw, Poly.eval, monoEval, v3]
    have eD' : evR (yG iWm (xG a b 1 ρ)) Dm' = (b + 1) * (a + 2) - 1 := by
      simp [Dm', evR, yG3 a b 1 ρ iWm W hw, Poly.eval, monoEval, v3]; ring
    have o : evR (yG iWm (xG a b 1 ρ)) one' = 1 := by simp [one', ev_cE_g _ h3]
    have key : ∀ ψ ∈ O2 ++ O2k Dm' one', (∀ q ∈ ψ, q.1 < 20) → 0 ≤ evF (yG iWm (xG a b 1 ρ)) ψ l' := by
      intro ψ hψ hq
      rw [pullL_g _ h3 1 b W (yG1 a b 1 ρ iWm W hw) M l l' hl' ψ hq]
      have := dual_g _ h3 _ S Dm (pullL 1 M ψ) (List.all_eq_true.1 h ψ hψ)
      rw [eD] at this
      exact pair2 _ l _ hs hl this
    refine O2_g _ h3 Dm' one' _ (by rw [o]; norm_num) (by rw [o, eD', one_mul]) l'
      (fun ψ hψ => key ψ (List.mem_append_left _ hψ) (fun q hq => (st_get st_O2 ψ hψ q hq).1))
      (fun ψ hψ => key ψ (List.mem_append_right _ hψ) (fun q hq => (st_get (st_O2k _ _) ψ hψ q hq).1))

/-- a last letter from level 1 -/
theorem l1_step (M : Ent) (hM : l1W M = true) (a b c W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hW : a * b * (3 * c + 4) ≤ W + 1) (l : ℕ → ℝ) (hs : Supp 1 l)
    (hl : CLH ((2 * a + 1) * b - 1) ((2 * a + 1) * b - 1 + b) l) : 0 ≤ ∑ x ∈ range 20, l x * ev M c W x 19 := by
  set ρ := W + 1 - a * b * (3 * c + 4) with hρ
  have hw : Poly.eval (xG a b c ρ) iWe = W := by rw [gWe, hρ]; ring
  have hx : ∀ i, 0 ≤ xG a b c ρ i := by intro i; unfold xG; split_ifs <;> linarith
  have S := fun e he => chkG_sound iWe (by decide) e he _ hx
  have e3 := yG3 a b c ρ iWe W hw
  have h3 : ∀ k : Int, Poly.eval (yG iWe (xG a b c ρ) 3) (cP k) = k := fun k => by rw [e3, cP_v3]
  have e1 : evR (yG iWe (xG a b c ρ)) Bo = (2 * a + 1) * b - 1 := by simp [Bo, De, evR, e3, Poly.eval, monoEval, v3]; ring
  have e2 : evR (yG iWe (xG a b c ρ)) Eo = b := by simp [Eo, evR, e3, Poly.eval, monoEval, v3]
  have := onH_g _ h3 _ S Bo Eo (by rw [e1]; nlinarith) _ hM l hs (by rw [e1, e2]; exact hl)
  simpa only [evR, yG2 a b c ρ iWe W hw, ev] using this

/-- a last letter from level 2, D = B + 4 Π / (3 n_L + 4) -/
theorem l2_step (M : Ent) (hM : l2W M = true) (a b c W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hW : a * b * (3 * c + 4) + b ≤ W + 1) (l : ℕ → ℝ) (hs : Supp 2 l)
    (hl : CLO ((2 * a + 1) * b - 1 + 4 * b / (3 * c + 4)) l) : 0 ≤ ∑ x ∈ range 20, l x * ev M c W x 19 := by
  set ρ := W + 1 - (a * b * (3 * c + 4) + b) with hρ
  have hw : Poly.eval (xG a b c ρ) iWl = W := by rw [gWl, hρ]; ring
  have hx : ∀ i, 0 ≤ xG a b c ρ i := by intro i; unfold xG; split_ifs <;> linarith
  have S := fun e he => chkH_sound iWl (by decide) e he _ hx
  have e3 := yG3 a b c ρ iWl W hw
  have h3 : ∀ k : Int, Poly.eval (yG iWl (xG a b c ρ) 3) (cP k) = k := fun k => by rw [e3, cP_v3]
  have eC : evR (yG iWl (xG a b c ρ)) Cc = 3 * c + 4 := by simp [Cc, evR, e3, Poly.eval, monoEval, v3]
  have eD : evR (yG iWl (xG a b c ρ)) DL = (3 * c + 4) * ((2 * a + 1) * b - 1) + 4 * b := by
    have eB : evR (yG iWl (xG a b c ρ)) Bo = (2 * a + 1) * b - 1 := by
      simp [Bo, De, evR, e3, Poly.eval, monoEval, v3]; ring
    simp only [DL, evR]; rw [eC, eB]; simp [e3, Poly.eval, monoEval, v3]
  have o : evR (yG iWl (xG a b c ρ)) one' = 1 := by simp [one', ev_cE_g _ h3]
  have hC : (0 : ℝ) < 3 * c + 4 := by linarith
  set r : ℕ → ℝ := fun x => ev M c W x 19 with hr
  have key : ∀ ψ ∈ tri 10 11 12 Cc Cc DL ++ tri 14 13 15 Cc Cc DL ++ tri 18 16 17 one' one' one', (∀ q ∈ ψ, q.1 < 20) →
      0 ≤ evF (yG iWl (xG a b c ρ)) ψ r := fun ψ hψ hq => by
    rw [pullR2_g _ h3 c W (yG2 a b c ρ iWl W hw) M r (fun x _ => rfl) ψ hq]
    exact S _ (List.all_eq_true.1 hM ψ hψ)
  have st : ∀ m u v, m < 20 → u < 20 → v < 20 → ∀ α β γ : KE, ∀ ψ ∈ tri m u v α β γ, ∀ q ∈ ψ, q.1 < 20 := by
    intro m u v hm hu hv α β γ ψ hψ q hq
    simp only [tri, sgs, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
  have t1 := tri_g _ h3 10 11 12 Cc Cc DL r (fun ψ hψ => key ψ (List.mem_append_left _ (List.mem_append_left _ hψ))
    (st _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _ _ ψ hψ))
  have t2 := tri_g _ h3 14 13 15 Cc Cc DL r (fun ψ hψ => key ψ (List.mem_append_left _ (List.mem_append_right _ hψ))
    (st _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _ _ ψ hψ))
  have t3 := tri_g _ h3 18 16 17 one' one' one' r (fun ψ hψ => key ψ (List.mem_append_right _ hψ)
    (st _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _ _ ψ hψ))
  rw [eC, eD] at t1 t2; rw [o] at t3
  have dv : ∀ u v m : ℝ, (3 * c + 4) * u + ((3 * c + 4) * ((2 * a + 1) * b - 1) + 4 * b) * v ≤ (3 * c + 4) * m →
      u + ((2 * a + 1) * b - 1 + 4 * b / (3 * c + 4)) * v ≤ m := by
    intro u v m h
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h) hC
    field_simp
  exact pair2 _ l r hs hl ⟨dv _ _ _ t1, dv _ _ _ t2, by linarith⟩

/-! ### the words -/

theorem last_mem' (T : ℕ) (hT : 2 ≤ T) (w : ℕ → ℕ) (hv : Valid false T w) :
    l1W (letAt false T w (T - 1)) = true ∧ l2W (letAt false T w (T - 1)) = true := by
  have hm := letAt_mem hv (show T - 1 < T by omega)
  have ht : tierType false T (T - 1) = 2 := by unfold tierType; rw [if_pos (by omega)]
  rw [ht] at hm
  exact ⟨List.all_eq_true.1 l1_ok _ hm, List.all_eq_true.1 l2_ok _ hm⟩

theorem mids (T : ℕ) (w : ℕ → ℕ) (hv : Valid false T w) (s : ℕ) (hs : s + 1 < T) :
    st1W (letAt false T w s) = true ∧ m11W (letAt false T w s) = true ∧ m12W (letAt false T w s) = true ∧
      m22W (letAt false T w s) = true := by
  obtain ⟨i, hi, he⟩ := mid_idx T w hv s hs
  rw [he]; exact ⟨st1_ok i hi, m11_ok i hi, m12_ok i hi, m22_ok i hi⟩

section
variable (T : ℕ) (hT : 2 ≤ T) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ)
  (hv : Valid false T w) (hc : Connected false T w) (hnb : ¬ Bounce false T w)
  (hW : (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * (3 * N (T - 1) + 4) + prI (fun u => (N u : ℝ)) 1 (T - 1) ≤ W + 1)
include hT hN hv hc hnb hW

/-- the left rows of a word whose first letter goes to level 1 -/
theorem left_inv2 (h1 : lvl false T w 1 = 1) (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ T - 1) :
    (lvl false T w s = 1 → CLH ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 1)
      ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 1 + prI (fun u => (N u : ℝ)) 1 s) (lv false T N W w s)) ∧
    (lvl false T w s = 2 → CLO ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 1 +
      4 * prI (fun u => (N u : ℝ)) 1 s / (3 * N (T - 1) + 4)) (lv false T N W w s)) := by
  have hn : ∀ u, 1 ≤ (N u : ℝ) := fun u => Nat.one_le_cast.2 (hN u)
  have h0 : ∀ u, 0 ≤ (N u : ℝ) := fun u => by linarith [hn u]
  have n0 := hn 0; have nL := hn (T - 1)
  have hM1 := prI_ge_one (fun u => (N u : ℝ)) h0 1 (T - 1)
  induction s, hs1 using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ?_, fun h => absurd (h1.symm.trans h) (by norm_num)⟩
    have hW7 : 7 * (N 0 : ℝ) ≤ W + 1 := by
      have : (N 0 : ℝ) * 1 * 7 ≤ (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * (3 * N (T - 1) + 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by linarith)) (by linarith) (by norm_num) (by nlinarith)
      linarith
    have := st1_step _ (mids T w hv 0 (by omega)).1 (N 0) W n0 hW7 (lv false T N W w 1) (fun y hy => by
      simp [lv, hy, prodFrom, tierMat, mat, startSt])
    rw [prI_self]; convert this using 1 <;> ring
  | succ s hs1 ih =>
    have ih := ih (by omega)
    obtain ⟨-, k11, k12, k22⟩ := mids T w hv s (by omega)
    have hl := fun y hy => lv_succ false T N W w s y hy
    have hP := prI_ge_one (fun u => (N u : ℝ)) h0 1 s
    have hns := hn s
    have es : prI (fun u => (N u : ℝ)) 1 (s + 1) = prI (fun u => (N u : ℝ)) 1 s * ((N s : ℝ) + 1) := prI_succ _ _ _ hs1
    have e1 : prI (fun u => (N u : ℝ)) 1 (s + 1) ≤ prI (fun u => (N u : ℝ)) 1 (T - 1) := by
      rw [prI_split' _ 1 (s + 1) (T - 1) (by omega) (by omega)]
      have := prI_ge_one (fun u => (N u : ℝ)) h0 (s + 1) (T - 1)
      have := prI_ge_one (fun u => (N u : ℝ)) h0 1 (s + 1); nlinarith
    rw [es] at e1 ⊢
    set p := prI (fun u => (N u : ℝ)) 1 s with hp
    set Q := prI (fun u => (N u : ℝ)) 1 (T - 1) with hQ
    set C : ℝ := 3 * N (T - 1) + 4 with hC
    have hC7 : 7 ≤ C := by linarith
    -- n₀ Π' C ≤ W
    have e2 : (N 0 : ℝ) * (p * ((N s : ℝ) + 1)) * C ≤ (N 0 : ℝ) * Q * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (by linarith)) (by linarith)
    have hP' : 1 ≤ p * ((N s : ℝ) + 1) := by nlinarith
    have hW1 : (N 0 : ℝ) * (p * ((N s : ℝ) + 1)) * C ≤ W := by linarith
    have hnP : 1 ≤ (N 0 : ℝ) * (p * ((N s : ℝ) + 1)) := by nlinarith
    have hW2 : 7 * ((N 0 : ℝ) * p * ((N s : ℝ) + 1)) ≤ W + 1 := by nlinarith
    have hsup := fun x hx => lv_supp false T N W w hv s (by omega) x hx
    have hD : W * ((2 * (N 0 : ℝ) + 1) * (p * ((N s : ℝ) + 1)) - 1) + 4 * (N 0 : ℝ) * (p * ((N s : ℝ) + 1)) ^ 2 ≤
        W * ((2 * (N 0 : ℝ) + 1) * (p * ((N s : ℝ) + 1)) - 1 + 4 * (p * ((N s : ℝ) + 1)) / C) := by
      have hCp : 0 < C := by linarith
      have := mul_le_mul_of_nonneg_left hW1 (by linarith : (0 : ℝ) ≤ 4 * (p * ((N s : ℝ) + 1)))
      have k : 4 * (N 0 : ℝ) * (p * ((N s : ℝ) + 1)) ^ 2 ≤ W * (4 * (p * ((N s : ℝ) + 1)) / C) := by
        rw [mul_div_assoc', le_div_iff₀ hCp]; nlinarith
      rw [mul_add W]; linarith
    by_cases a1 : lvl false T w s = 1
    · have S : Supp 1 (lv false T N W w s) := fun x hx h => hsup x hx (by rw [a1]; exact_mod_cast h)
      exact ⟨fun _ => m11_step _ _ _ W n0 hP hns hW2 _ _ _ S (ih.1 a1) hl k11,
        fun _ => m12_step _ _ _ W n0 hP hns hW2 _ _ _ S (ih.1 a1) hl k12 _ hD⟩
    by_cases a2 : lvl false T w s = 2
    · have S : Supp 2 (lv false T N W w s) := fun x hx h => hsup x hx (by rw [a2]; exact_mod_cast h)
      constructor
      · intro h
        by_cases hlt : s + 1 < T
        · exact absurd ⟨s, hs1, hlt, a2, h⟩ hnb
        · omega
      · intro _
        have hf : 0 ≤ 4 * p / C := by positivity
        have hf2 : 4 * p / C * ((N s : ℝ) + 1) ≤ 4 / 7 * (p * ((N s : ℝ) + 1)) := by
          have : 4 * p / C ≤ 4 * p / 7 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hC7
          nlinarith
        have := m22_step _ k22 ((2 * (N 0 : ℝ) + 1) * p + 4 * p / C - 2) (N s) W (by nlinarith) hns (by nlinarith) _ _ S
          (by convert ih.2 a2 using 1; ring) hl
        convert this using 1; ring
    · have hne := hc s hs1 (by omega)
      have z : ∀ y < 20, lv false T N W w (s + 1) y = 0 := fun y hy => by
        rw [hl y hy]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        rw [hsup x (Finset.mem_range.1 hx) (by have := levN_le x; omega), zero_mul]
      exact ⟨fun _ => CLH_zero _ _ _ (fun y hy _ => z y hy), fun _ => CLO_zero _ _ (fun y hy _ => z y hy)⟩

/-- **every connected word without a bounce of an open-start path of T ≥ 2 tiers is ≥ 0** -/
theorem S149_raw : 0 ≤ EL.S58.val false T N W w := by
  have hn : ∀ u, 1 ≤ (N u : ℝ) := fun u => Nat.one_le_cast.2 (hN u)
  have h0 : ∀ u, 0 ≤ (N u : ℝ) := fun u => by linarith [hn u]
  have hM1 := prI_ge_one (fun u => (N u : ℝ)) h0 1 (T - 1)
  by_cases h2 : lvl false T w 1 = 2
  · exact S140_raw T hT N hN W w hv hc hnb (by linarith) h2
  by_cases h1 : lvl false T w 1 = 1
  · have I := left_inv2 T hT N hN W w hv hc hnb hW h1 (T - 1) (by omega) le_rfl
    have hsup := fun x hx => lv_supp false T N W w hv (T - 1) (by omega) x hx
    obtain ⟨k1, k2⟩ := last_mem' T hT w hv
    have e : EL.S58.val false T N W w = lv false T N W w (T - 1 + 1) 19 := by
      rw [show T - 1 + 1 = T by omega]; simp [EL.S58.val, lv]
    rw [e, lv_succ false T N W w (T - 1) 19 (by norm_num)]
    by_cases a1 : lvl false T w (T - 1) = 1
    · exact l1_step _ k1 _ _ _ W (hn 0) hM1 (hn (T - 1)) (by linarith) _
        (fun x hx h => hsup x hx (by rw [a1]; exact_mod_cast h)) (I.1 a1)
    by_cases a2 : lvl false T w (T - 1) = 2
    · exact l2_step _ k2 _ _ _ W (hn 0) hM1 (hn (T - 1)) hW _
        (fun x hx h => hsup x hx (by rw [a2]; exact_mod_cast h)) (I.2 a2)
    · have hne := hc (T - 1) (by omega) (by omega)
      refine le_of_eq (Finset.sum_eq_zero (fun x hx => ?_)).symm
      rw [hsup x (Finset.mem_range.1 hx) (by have := levN_le x; omega), zero_mul]
  · have hne := hc 1 le_rfl (by omega)
    rw [EL.S98.val_split false T N W w 1 (by omega)]
    refine le_of_eq (Finset.sum_eq_zero (fun x hx => ?_)).symm
    rw [lv_supp false T N W w hv 1 (by omega) x (Finset.mem_range.1 hx) (by have := levN_le x; omega), zero_mul]

end

/-! ### the threshold -/

/-- Σ_{i ≤ j < b} n_j Π_{j < u < b} (n_u + 1) = Π_{i ≤ u < b} (n_u + 1) - 1 -/
theorem tele (n : ℕ → ℝ) (i b : ℕ) (h : i ≤ b) : ∑ j ∈ Ico i b, n j * prI n (j + 1) b = prI n i b - 1 := by
  have : WSI n n i b = prI n i b - 1 := by
    induction b, h using Nat.le_induction with
    | base => rw [WSI_empty, prI_self]; ring
    | succ b hb ih => rw [WSI_succ n _ _ _ hb, ih, prI_succ n _ _ hb]; ring
  exact this

/-- the lower bound of β_i with its tail: the terms j > i sum up to at least M_i -/
theorem beta_lb' (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (L i : ℕ) (hi : i + 1 < L) :
    n i * M n L i * (c n i * (n L + 2) + 2 * d n i * (n L + 1)) + M n L i ≤ beta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP : P n L (i + 1) = M n L i * (n L + 1) := by rw [P_eq n L (i + 1) (by omega)]; rfl
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have hS : M n (K + 1) i ≤ ∑ j ∈ Ico (i + 1) (K + 1), n j *
      (if j % 2 = (K + 1 - 1) % 2 then P n (K + 1) (j + 1) else M n (K + 1) j) := by
    have t := tele n (i + 1) (K + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega)] at t ⊢
    rw [prI_self] at t
    have h1 : ∑ j ∈ Ico (i + 1) K, n j * prI n (j + 1) (K + 1) ≤ ∑ j ∈ Ico (i + 1) K, n j *
        (if j % 2 = (K + 1 - 1) % 2 then P n (K + 1) (j + 1) else M n (K + 1) j) := by
      refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (h0 j))
      have hj' : j + 1 ≤ K + 1 := by have := (Finset.mem_Ico.1 hj).2; omega
      split_ifs
      · rw [P_eq n (K + 1) (j + 1) hj']
        have := prI_ge_one n h0 (j + 1) (K + 1); have := hn (K + 1); nlinarith
      · exact le_rfl
    have h2 : P n (K + 1) (K + 1) = n (K + 1) + 1 := by rw [P_eq n (K + 1) (K + 1) le_rfl, prI_self]; ring
    rw [if_pos (by simp), h2]
    have := hn K; have := hn (K + 1)
    unfold M; unfold M at h1; nlinarith
  unfold beta; rw [hP]; linarith

/-- **Propositions S140 to S149** (T = m + 4 ≥ 4): every connected word of the open-start path
(n₀, …, n_L) = (N 1, …, N (m + 4)) is ≥ 0 for W ≥ W*(N 0, N 1, …, N (m + 4)), the threshold of Proposition S60 -/
theorem open_all (m : ℕ) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ) (hv : Valid false (m + 4) w)
    (hc : Connected false (m + 4) w) (hW : WstarT (fun u => (N u : ℝ)) (m + 5) ≤ W) :
    0 ≤ EL.S58.val false (m + 4) (fun u => N (u + 1)) W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  by_cases hb : Bounce false (m + 4) w
  · exact S98_bounce false m (fun u => N (u + 1)) (fun u => hN _) W w hv hc
      (le_trans (EL.H1.S59_first _ hn (m + 5) (by omega)) hW) hb
  · refine S149_raw (m + 4) (by omega) (fun u => N (u + 1)) (fun u => hN _) W w hv hc hb ?_
    have hb1 := EL.S92.beta_le_W (fun u => (N u : ℝ)) hn (m + 1) W hW 1 (by omega)
    have hl := beta_lb' (fun u => (N u : ℝ)) hn (m + 4) 1 (by omega)
    have hd : d (fun u => (N u : ℝ)) 1 = 1 := by simp [d]
    have hcc : c (fun u => (N u : ℝ)) 1 = N 0 := by
      unfold c Pi; rw [hd, show (1 : ℕ) = 0 + 1 from rfl, prI_succ _ _ _ le_rfl, prI_self]; ring
    have e : M (fun u => (N u : ℝ)) (m + 4) 1 = prI (fun u => ((N (u + 1) : ℕ) : ℝ)) 1 (m + 3) :=
      (EL.H1.prI_sh (fun u => (N u : ℝ)) 1 (m + 3)).symm
    rw [hd, hcc, e] at hl
    have a0 := hn 0; have a1 := hn 1; have aL := hn (m + 4)
    have aM := prI_ge_one (fun u => ((N (u + 1) : ℕ) : ℝ)) (fun u => by positivity) 1 (m + 3)
    simp only at a0 a1 aL hl hb1
    have k : 3 * (N (m + 4) : ℝ) + 4 ≤ N 0 * (N (m + 4) + 2) + 2 * 1 * (N (m + 4) + 1) := by nlinarith
    have k2 := mul_le_mul_of_nonneg_left k (by nlinarith : (0 : ℝ) ≤ N 1 * prI (fun u => ((N (u + 1) : ℕ) : ℝ)) 1 (m + 3))
    show ((N 1 : ℕ) : ℝ) * prI (fun u => ((N (u + 1) : ℕ) : ℝ)) 1 (m + 3) * (3 * ((N (m + 4) : ℕ) : ℝ) + 4) +
      prI (fun u => ((N (u + 1) : ℕ) : ℝ)) 1 (m + 3) ≤ W + 1
    linarith

end EL.S149
