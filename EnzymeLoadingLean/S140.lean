/-
  Phase 41: **Proposition S140** (open start, three-variable first letter): every connected word of an open-start path
  whose first letter goes to level 2 has value ≥ 0.  `S140_raw`: without a bounce, every T ≥ 2, for
  W + 1 ≥ n₀ M (3 n_L + 4).  `S140_open`: T = m + 4 ≥ 4 and W ≥ W*(n', n₀, …, n_L) (the threshold of Proposition S60);
  the words with a bounce are Theorem S98.
-/
import EnzymeLoadingLean.S140Check
import EnzymeLoadingLean.S98

set_option Elab.async false

namespace EL.S140
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Words EL.Path EL.S58 EL.S98

/-! ### soundness of the checks on the two domains -/

/-- the point (a - 1, b - 1, c - 1, r) -/
noncomputable def xG (a b c r : ℝ) : Nat → ℝ := fun i =>
  if i = 0 then a - 1 else if i = 1 then b - 1 else if i = 2 then c - 1 else if i = 3 then r else 0
noncomputable def yG (w : Poly) (x : Nat → ℝ) : Nat → Nat → ℝ := fun t j => Poly.eval x ((imgOf w t).getD j one)

theorem himgG (w : Poly) (hw : lenOK w = true) : ∀ t j, lenOK ((imgOf w t).getD j one) = true := by
  have o : lenOK one = true := by decide
  have a : lenOK iA = true := by decide
  have b : lenOK iB = true := by decide
  have c : lenOK iC = true := by decide
  intro t j
  rcases t with _ | _ | _ | t <;> rcases j with _ | _ | _ | _ | j <;> simp [imgOf, a, b, c, hw, o]

theorem chkG_sound (w : Poly) (hw : lenOK w = true) (e : KE) (h : chkG w e = true) (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evR (yG w x) e := by
  simp only [chkG, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV (imgOf w) (himgG w hw) SB wB (by decide) e (by decide) hdg hH hk x hx

section
variable (a b c r : ℝ)
theorem gA : Poly.eval (xG a b c r) iA = a := by simp [iA, vA, cP, Poly.eval_append, Poly.eval, monoEval, xG]
theorem gB : Poly.eval (xG a b c r) iB = b := by simp [iB, vB, cP, Poly.eval_append, Poly.eval, monoEval, xG]
theorem gC : Poly.eval (xG a b c r) iC = c := by simp [iC, vC, cP, Poly.eval_append, Poly.eval, monoEval, xG]
theorem gWm : Poly.eval (xG a b c r) iWm = 2 * ((a + 2) * (b + 1)) - 1 + r := by
  simp only [iWm, Poly.eval_append, eval_scaleT, eval_mulF, gA, gB]
  simp [cP, vw, Poly.eval, monoEval, xG]; ring
theorem gWe : Poly.eval (xG a b c r) iWe = a * b * (3 * c + 4) - 1 + r := by
  simp only [iWe, Poly.eval_append, eval_scaleT, eval_mulF, gA, gB, gC]
  simp [cP, vw, Poly.eval, monoEval, xG]; ring

variable (w : Poly) (W : ℝ) (hw : Poly.eval (xG a b c r) w = W)
include hw
theorem yG0 : yG w (xG a b c r) 0 = xs a W := by
  funext j; rcases j with _ | _ | j
  · simp [yG, imgOf, gA, xs]
  · simp [yG, imgOf, hw, xs]
  · simp [yG, imgOf, eval_one, xs]
theorem yG1 : yG w (xG a b c r) 1 = xs b W := by
  funext j; rcases j with _ | _ | j
  · simp [yG, imgOf, gB, xs]
  · simp [yG, imgOf, hw, xs]
  · simp [yG, imgOf, eval_one, xs]
theorem yG2 : yG w (xG a b c r) 2 = xs c W := by
  funext j; rcases j with _ | _ | j
  · simp [yG, imgOf, gC, xs]
  · simp [yG, imgOf, hw, xs]
  · simp [yG, imgOf, eval_one, xs]
theorem yG3 : yG w (xG a b c r) 3 = v3 a b c W := by
  funext j; rcases j with _ | _ | _ | _ | j
  · simp [yG, imgOf, gA, v3]
  · simp [yG, imgOf, gB, v3]
  · simp [yG, imgOf, gC, v3]
  · simp [yG, imgOf, hw, v3]
  · simp [yG, imgOf, eval_one, v3]
end

/-! ### the cone `CR2` for a general valuation -/

section
variable (y : Nat → Nat → ℝ) (h3 : ∀ k : Int, Poly.eval (y 3) (cP k) = k)
include h3

theorem ev_cE_g (k : Int) : evR y (cE k) = k := by simp [cE, evR, h3]
theorem ev_sub_g (p q : KE) : evR y (subE p q) = evR y p - evR y q := by
  simp only [subE, evR, evR_negE y _ h3]; ring

theorem tri_g (m u v : Nat) (α β γ : KE) (l : ℕ → ℝ) (h : ∀ ψ ∈ tri m u v α β γ, 0 ≤ evF y ψ l) :
    evR y β * |l u| + evR y γ * |l v| ≤ evR y α * l m := by
  simp only [tri, sgs, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF,
    List.sum_cons, List.sum_nil, evR, one', mone, ev_cE_g y h3] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  push_cast at h1 h2 h3 h4
  rcases abs_cases (l u) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases (l v) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2] <;> linarith

theorem R2_g (D : KE) (l : ℕ → ℝ) (h : ∀ ψ ∈ R2 D, 0 ≤ evF y ψ l) : CR2 (evR y D) l := by
  simp only [R2, List.mem_append] at h
  have o : evR y one' = 1 := by simp [one', ev_cE_g y h3]
  have e1 := tri_g y h3 10 11 12 one' one' D l (fun ψ hψ => h ψ (Or.inl (Or.inl hψ)))
  have e2 := tri_g y h3 14 13 15 one' one' D l (fun ψ hψ => h ψ (Or.inl (Or.inr hψ)))
  have e3 := tri_g y h3 18 16 17 one' one' one' l (fun ψ hψ => h ψ (Or.inr hψ))
  rw [o] at e1 e2 e3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem absLeG_g (w : Poly) (S : ∀ e, chkG w e = true → 0 ≤ evR y e) (u v : KE) (h : absLeG w u v = true) :
    |evR y v| ≤ evR y u := by
  simp only [absLeG, Bool.and_eq_true] at h
  have h1 := S _ h.1; have h2 := S _ h.2
  rw [ev_sub_g y h3] at h1; simp only [evR] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem onR2_g (w : Poly) (S : ∀ e, chkG w e = true → 0 ≤ evR y e) (D : KE) (hD : 0 ≤ evR y D) (φ : Nat → KE)
    (h : onR2G w D φ = true) (r : ℕ → ℝ) (hs : ∀ x < 20, levN x ≠ 2 → r x * evR y (φ x) = 0)
    (hr : CR2 (evR y D) r) : 0 ≤ ∑ x ∈ range 20, r x * evR y (φ x) := by
  simp only [onR2G, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩ := h
  have A := absLeG_g y h3 w S
  have k1 := A _ _ h1; have k2 := A _ _ h2; have k3 := A _ _ h3'; have k4 := A _ _ h4
  have k5 := A _ _ h5; have k6 := A _ _ h6
  simp only [evR] at k2 k4
  rw [sum_lev2 _ hs]
  obtain ⟨c1, c2, c3⟩ := hr
  have e1 := lin_cone _ _ _ _ _ _ _ hD c1 k1 k2
  have e2 := lin_cone _ _ _ _ _ _ _ hD c2 k3 k4
  have e3 := lin_cone1 _ _ _ _ _ _ c3 k5 k6
  linarith

end

theorem cP_v3 (a b c W : ℝ) (k : Int) : Poly.eval (v3 a b c W) (cP k) = k := ev_cP k _

/-! ### one letter -/

/-- a middle letter keeps the cone: D = a + 1 before, D' = (b + 1)(a + 2) - 1 after the tier of size b -/
theorem mid_step (M : Ent) (hM : mid2W M = true) (a b W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hW : 2 * ((a + 2) * (b + 1)) ≤ W + 1) (r r' : ℕ → ℝ) (hs : Supp 2 r') (h' : CR2 ((b + 1) * (a + 2) - 1) r')
    (hr : ∀ x < 20, levN x = 2 → r x = ∑ y ∈ range 20, r' y * ev M b W x y) : CR2 (a + 1) r := by
  simp only [mid2W, Bool.or_eq_true] at hM
  rcases hM with h | h
  · exact CR2_zero _ _ (right_zero M b W 2 2 h r r' hs hr)
  · set ρ := W + 1 - 2 * ((a + 2) * (b + 1)) with hρ
    have hw : Poly.eval (xG a b 1 ρ) iWm = W := by rw [gWm, hρ]; ring
    have hx : ∀ i, 0 ≤ xG a b 1 ρ i := by intro i; unfold xG; split_ifs <;> linarith
    have S := fun e he => chkG_sound iWm (by decide) e he _ hx
    have h3 : ∀ k : Int, Poly.eval (yG iWm (xG a b 1 ρ) 3) (cP k) = k := fun k => by rw [yG3 a b 1 ρ iWm W hw, cP_v3]
    have eD : evR (yG iWm (xG a b 1 ρ)) Dm = a + 1 := by
      simp [Dm, evR, yG3 a b 1 ρ iWm W hw, Poly.eval, monoEval, v3]
    have eD' : evR (yG iWm (xG a b 1 ρ)) Dm' = (b + 1) * (a + 2) - 1 := by
      simp [Dm', evR, yG3 a b 1 ρ iWm W hw, Poly.eval, monoEval, v3]; ring
    rw [← eD]
    refine R2_g _ h3 Dm r (fun ψ hψ => ?_)
    have st := st_get (st_R2 Dm) ψ hψ
    rw [pull_sum _ (fun y x => ev M b W x y) (pullR 1 M) (fun x => by simp [pullR, ev_cE_g _ h3])
      (fun q ψ x => by simp only [pullR, List.foldr_cons, evR, yG1 a b 1 ρ iWm W hw, ev]) r' r ψ
      (fun q hq => hr _ (st q hq).1 (st q hq).2)]
    exact onR2_g _ h3 iWm S Dm' (by rw [eD']; nlinarith) _ (List.all_eq_true.1 h ψ hψ) r'
      (fun x hx hn => by rw [hs x hx hn, zero_mul]) (by rw [eD']; exact h')

/-- a last letter: D = (2 a + 1) b - 1 -/
theorem last_step (M : Ent) (hM : last2W M = true) (a b c W : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hW : a * b * (3 * c + 4) ≤ W + 1) (r : ℕ → ℝ) (hr : ∀ x < 20, r x = ev M c W x 19) :
    CR2 ((2 * a + 1) * b - 1) r := by
  set ρ := W + 1 - a * b * (3 * c + 4) with hρ
  have hw : Poly.eval (xG a b c ρ) iWe = W := by rw [gWe, hρ]; ring
  have hx : ∀ i, 0 ≤ xG a b c ρ i := by intro i; unfold xG; split_ifs <;> linarith
  have S := fun e he => chkG_sound iWe (by decide) e he _ hx
  have h3 : ∀ k : Int, Poly.eval (yG iWe (xG a b c ρ) 3) (cP k) = k := fun k => by rw [yG3 a b c ρ iWe W hw, cP_v3]
  have eD : evR (yG iWe (xG a b c ρ)) De = (2 * a + 1) * b - 1 := by
    simp [De, evR, yG3 a b c ρ iWe W hw, Poly.eval, monoEval, v3]; ring
  rw [← eD]
  refine R2_g _ h3 De r (fun ψ hψ => ?_)
  have st := st_get (st_R2 De) ψ hψ
  have key : ∀ ψ : Fnl, (∀ q ∈ ψ, q.1 < 20) → evF (yG iWe (xG a b c ρ)) ψ r = evR (yG iWe (xG a b c ρ)) (pullR 2 M ψ 19) := by
    intro ψ hψ
    induction ψ with
    | nil => simp [evF, pullR, ev_cE_g _ h3]
    | cons q ψ ih =>
      have e : evF (yG iWe (xG a b c ρ)) (q :: ψ) r = evR (yG iWe (xG a b c ρ)) q.2 * r q.1 +
        evF (yG iWe (xG a b c ρ)) ψ r := by simp [evF]
      rw [e, ih (fun q' hq' => hψ q' (List.mem_cons_of_mem _ hq')), hr _ (hψ q List.mem_cons_self)]
      simp only [pullR, List.foldr_cons, evR, yG2 a b c ρ iWe W hw, ev]
  rw [key ψ (fun q hq => (st q hq).1)]
  exact S _ (List.all_eq_true.1 hM ψ hψ)

/-- the first letter 0 → 2 on the cone D = 2 a -/
theorem start_step (M : Ent) (hM : start2W M = true) (a W : ℝ) (ha : 1 ≤ a) (hW : 7 * a ≤ W + 1) (r : ℕ → ℝ)
    (hs : Supp 2 r) (h : CR2 (2 * a) r) : 0 ≤ ∑ y ∈ range 20, r y * ev M a W 0 y := by
  simp only [start2W, Bool.or_eq_true] at hM
  rcases hM with hz | hM
  · refine le_of_eq (Finset.sum_eq_zero (fun y hy => ?_)).symm
    by_cases hq : levN y = 2
    · rw [blk_ev M 0 2 hz a W 0 y (by decide) hq, mul_zero]
    · rw [hs y (Finset.mem_range.1 hy) hq, zero_mul]
  · set ρ := W + 1 - a * 1 * (3 * 1 + 4) with hρ
    have hw : Poly.eval (xG a 1 1 ρ) iWe = W := by rw [gWe, hρ]; ring
    have hx : ∀ i, 0 ≤ xG a 1 1 ρ i := by intro i; unfold xG; split_ifs <;> linarith
    have S := fun e he => chkG_sound iWe (by decide) e he _ hx
    have h3 : ∀ k : Int, Poly.eval (yG iWe (xG a 1 1 ρ) 3) (cP k) = k := fun k => by
      rw [yG3 a 1 1 ρ iWe W hw, cP_v3]
    have eD : evR (yG iWe (xG a 1 1 ρ)) Ds = 2 * a := by
      simp [Ds, evR, yG3 a 1 1 ρ iWe W hw, Poly.eval, monoEval, v3]
    have := onR2_g _ h3 iWe S Ds (by rw [eD]; linarith) _ hM r
      (fun x hx hn => by rw [hs x hx hn, zero_mul]) (by rw [eD]; exact h)
    simpa only [evR, yG0 a 1 1 ρ iWe W hw, ev] using this

/-! ### the words -/

/-- a middle tier of an open-start path carries a stored middle letter -/
theorem mid_idx (T : ℕ) (w : ℕ → ℕ) (hv : Valid false T w) (s : ℕ) (hs : s + 1 < T) :
    ∃ i < 728, letAt false T w s = TierDB.midL.getD i [] := by
  have hm := letAt_mem hv (show s < T by omega)
  have ht : tierType false T s = 1 := by unfold tierType; rw [if_neg (by omega), if_neg (by simp)]
  rw [ht] at hm
  obtain ⟨i, hi, he⟩ := EL.PrefixKP.mem_getD _ _ hm
  have h7 : (dbOf 1).length = 728 := EL.PrefixKP.midL_len
  exact ⟨i, by rw [h7] at hi; exact hi, he⟩

theorem last_mem (T : ℕ) (hT : 2 ≤ T) (w : ℕ → ℕ) (hv : Valid false T w) :
    last2W (letAt false T w (T - 1)) = true := by
  have hm := letAt_mem hv (show T - 1 < T by omega)
  have ht : tierType false T (T - 1) = 2 := by unfold tierType; rw [if_pos (by omega)]
  rw [ht] at hm
  exact List.all_eq_true.1 last2_ok _ hm

section
variable (T : ℕ) (hT : 2 ≤ T) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ)
  (hv : Valid false T w) (hc : Connected false T w) (hnb : ¬ Bounce false T w)
  (hW : (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * (3 * N (T - 1) + 4) ≤ W + 1)
include hT hN hv hc hnb hW

theorem right_inv2 (k : ℕ) : ∀ s, s + k = T - 1 → 1 ≤ s → lvl false T w s = 2 →
    CR2 ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 1) (rv false T N W w s) := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have h0 : ∀ u, 0 ≤ (fun u => (N u : ℝ)) u := fun u => by linarith [hn u]
  have n0 := hn 0
  induction k with
  | zero =>
    intro s hs h1 _
    obtain rfl : s = T - 1 := by omega
    refine last_step _ (last_mem T hT w hv) _ _ _ W n0 (prI_ge_one _ h0 1 (T - 1)) (hn (T - 1)) hW _
      (fun x hx => ?_)
    simp [rv, hx, show T - (T - 1) = 1 by omega, prodFrom, tierMat, mat]
  | succ k ih =>
    intro s hs h1 hl
    have ih := ih (s + 1) (by omega) (by omega)
    have hM : mid2W (letAt false T w s) = true := by
      obtain ⟨i, hi, he⟩ := mid_idx T w hv s (by omega)
      rw [he]; exact mid2_ok' i hi
    have hP := prI_ge_one _ h0 1 s
    have hns := hn s
    have es : prI (fun u => (N u : ℝ)) 1 (s + 1) = prI (fun u => (N u : ℝ)) 1 s * ((N s : ℝ) + 1) := prI_succ _ _ _ h1
    -- the size bound of the tier
    have hb : 2 * (((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 2 + 2) * ((N s : ℝ) + 1)) ≤ W + 1 := by
      have e1 : prI (fun u => (N u : ℝ)) 1 (s + 1) ≤ prI (fun u => (N u : ℝ)) 1 (T - 1) := by
        rw [prI_split' _ 1 (s + 1) (T - 1) (by omega) (by omega)]
        have := prI_ge_one _ h0 (s + 1) (T - 1); have := prI_ge_one _ h0 1 (s + 1); nlinarith
      have hL := hn (T - 1)
      have a1 : 1 ≤ prI (fun u => (N u : ℝ)) 1 (T - 1) := prI_ge_one _ h0 _ _
      have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 2 * (N 0 : ℝ) + 1)
      have e3 : (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * 7 ≤
          (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * (3 * N (T - 1) + 4) :=
        mul_le_mul_of_nonneg_left (by simp only at hL; linarith) (by simp only at n0; nlinarith)
      have e4 : prI (fun u => (N u : ℝ)) 1 (T - 1) ≤ (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) := by
        simp only at n0; nlinarith
      rw [es] at e2
      nlinarith
    set r' : ℕ → ℝ := fun y => if (levN y : ℤ) = lvl false T w (s + 1) then rv false T N W w (s + 1) y else 0 with hr'
    have hr : ∀ x < 20, levN x = 2 → rv false T N W w s x = ∑ y ∈ range 20, r' y * ev (letAt false T w s) (N s) W x y := by
      intro x hx hlx
      rw [rv_succ false T N W w s (by omega) x hx]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      by_cases hy' : (levN y : ℤ) = lvl false T w (s + 1)
      · simp only [hr', if_pos hy']
      · rw [ev_supp false T W w hv s (by omega) _ x y hx (Finset.mem_range.1 hy)
          (by rw [hlx]; rw [lvl_succ false T w hv s, hl] at hy'; exact hy')]; simp
    have hne := hc (s + 1) (by omega) (by omega)
    have h1' : lvl false T w (s + 1) ≠ 1 := fun h => hnb ⟨s, h1, by omega, hl, h⟩
    by_cases h2 : lvl false T w (s + 1) = 2
    · have S : Supp 2 r' := fun x hx h => by simp only [hr']; rw [if_neg (by rw [h2]; exact_mod_cast h)]
      have hC := ih h2
      have hC' : CR2 (((N s : ℝ) + 1) * ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 2 + 2) - 1) r' := by
        rw [es] at hC
        have e : ((N s : ℝ) + 1) * ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 2 + 2) - 1 =
          (2 * (N 0 : ℝ) + 1) * (prI (fun u => (N u : ℝ)) 1 s * ((N s : ℝ) + 1)) - 1 := by ring
        rw [e]
        simpa [CR2, hr', h2, show levN 10 = 2 by decide, show levN 11 = 2 by decide, show levN 12 = 2 by decide,
          show levN 13 = 2 by decide, show levN 14 = 2 by decide, show levN 15 = 2 by decide,
          show levN 16 = 2 by decide, show levN 17 = 2 by decide, show levN 18 = 2 by decide] using hC
      have := mid_step _ hM ((2 * (N 0 : ℝ) + 1) * prI (fun u => (N u : ℝ)) 1 s - 2) (N s) W
        (by simp only at n0; nlinarith) hns hb _ r' S hC' hr
      convert this using 1; ring
    · refine CR2_zero _ _ (fun x hx h => ?_)
      rw [hr x hx h]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have := levN_le y
      simp only [hr']; rw [if_neg (by omega), zero_mul]

/-- **Proposition S140 without a bounce**, every open-start path of T ≥ 2 tiers -/
theorem S140_raw (h2 : lvl false T w 1 = 2) : 0 ≤ EL.S58.val false T N W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  have h0 : ∀ u, 0 ≤ (fun u => (N u : ℝ)) u := fun u => by linarith [hn u]
  have hC := right_inv2 T hT N hN W w hv hc hnb hW (T - 2) 1 (by omega) le_rfl h2
  rw [prI_self, show (2 * (N 0 : ℝ) + 1) * 1 - 1 = 2 * N 0 by ring] at hC
  have hM : start2W (letAt false T w 0) = true := by
    obtain ⟨i, hi, he⟩ := mid_idx T w hv 0 (by omega)
    rw [he]; exact start2_ok i hi
  have hW7 : 7 * (N 0 : ℝ) ≤ W + 1 := by
    have a1 := prI_ge_one _ h0 1 (T - 1); have a2 := hn (T - 1); have a3 := hn 0
    simp only at a2 a3
    have : (N 0 : ℝ) * 1 * 7 ≤ (N 0 : ℝ) * prI (fun u => (N u : ℝ)) 1 (T - 1) * (3 * N (T - 1) + 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a1 (by linarith)) (by linarith) (by norm_num) (by nlinarith)
    linarith
  set r : ℕ → ℝ := fun y => if levN y = 2 then rv false T N W w 1 y else 0 with hr
  have S : Supp 2 r := fun x _ h => by simp only [hr]; rw [if_neg h]
  have hC' : CR2 (2 * (N 0 : ℝ)) r := by
    simpa [CR2, hr, show levN 10 = 2 by decide, show levN 11 = 2 by decide, show levN 12 = 2 by decide,
      show levN 13 = 2 by decide, show levN 14 = 2 by decide, show levN 15 = 2 by decide,
      show levN 16 = 2 by decide, show levN 17 = 2 by decide, show levN 18 = 2 by decide] using hC
  have key := start_step _ hM (N 0) W (hn 0) hW7 r S hC'
  have e : EL.S58.val false T N W w = rv false T N W w 0 0 := by simp [EL.S58.val, rv, startSt]
  rw [e, rv_succ false T N W w 0 (by omega) 0 (by norm_num)]
  refine le_of_le_of_eq key (Finset.sum_congr rfl (fun y hy => ?_))
  by_cases hy' : levN y = 2
  · simp only [hr, if_pos hy', zero_add]
  · have hl0 : shOf (letAt false T w 0) = 2 := by
      have := lvl_succ false T w hv 0
      rw [zero_add, h2] at this
      have h00 : lvl false T w 0 = 0 := by simp [lvl, startSt]; decide
      rw [h00] at this; linarith
    rw [ev_supp false T W w hv 0 (by omega) _ 0 y (by norm_num) (Finset.mem_range.1 hy)
      (by rw [hl0]; have : levN 0 = 0 := by decide
          rw [this]; push_cast; intro h; exact hy' (by omega))]
    simp

end

/-- **Proposition S140**: T = m + 4 ≥ 4, the open-start path (n₀, …, n_L) = (N 1, …, N (m + 4)) and the threshold
W*(n', n₀, …, n_L), n' = N 0 (Proposition S60): every connected word whose first letter goes to level 2 is ≥ 0 -/
theorem S140_open (m : ℕ) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ) (w : ℕ → ℕ) (hv : Valid false (m + 4) w)
    (hc : Connected false (m + 4) w) (hW : WstarT (fun u => (N u : ℝ)) (m + 5) ≤ W)
    (h2 : lvl false (m + 4) w 1 = 2) : 0 ≤ EL.S58.val false (m + 4) (fun u => N (u + 1)) W w := by
  have hn : ∀ u, 1 ≤ (fun u => (N u : ℝ)) u := fun u => Nat.one_le_cast.2 (hN u)
  by_cases hb : Bounce false (m + 4) w
  · exact S98_bounce false m (fun u => N (u + 1)) (fun u => hN _) W w hv hc
      (le_trans (EL.H1.S59_first _ hn (m + 5) (by omega)) hW) hb
  · refine S140_raw (m + 4) (by omega) (fun u => N (u + 1)) (fun u => hN _) W w hv hc hb ?_ h2
    have hb1 := EL.S92.beta_le_W (fun u => (N u : ℝ)) hn (m + 1) W hW 1 (by omega)
    have hl := beta_lb (fun u => (N u : ℝ)) hn (m + 4) 1 (by omega)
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
    show ((N 1 : ℕ) : ℝ) * prI (fun u => ((N (u + 1) : ℕ) : ℝ)) 1 (m + 3) * (3 * ((N (m + 4) : ℕ) : ℝ) + 4) ≤ W + 1
    linarith

end EL.S140
