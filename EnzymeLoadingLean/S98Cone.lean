/-
  Phase 40: Theorem S98, the four cones and the soundness of the pulled-back functionals.
-/
import EnzymeLoadingLean.S98Def

namespace EL.S98
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139

theorem chkB_sound (e : KE) (h : chkB e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 ≤ evR (yv a b c W) e := by
  simp only [chkB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV img himg SB wB (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

/-! ### the cones -/

def CL1 (D : ℝ) (l : ℕ → ℝ) : Prop := |l 2| + |l 3| ≤ D * l 1 ∧ |l 6| + |l 4| ≤ l 5 ∧ |l 8| + |l 7| ≤ l 9
def CL2 (l : ℕ → ℝ) : Prop := |l 11| ≤ l 10 ∧ |l 13| ≤ l 14
def CR1 (r : ℕ → ℝ) : Prop := |r 6| ≤ r 5 ∧ |r 8| ≤ r 9
def CR2 (D : ℝ) (r : ℕ → ℝ) : Prop :=
  |r 11| + D * |r 12| ≤ r 10 ∧ |r 13| + D * |r 15| ≤ r 14 ∧ |r 16| + |r 17| ≤ r 18

/-- the value of a functional -/
noncomputable def evF (y : Nat → Nat → ℝ) (ψ : Fnl) (l : ℕ → ℝ) : ℝ := (ψ.map (fun q => evR y q.2 * l q.1)).sum

section
variable (a b c W : ℝ)

theorem evR_cE' (k : Int) : evR (yv a b c W) (cE k) = k := by simp [cE, evR, yv3, ev_cP]
theorem evR_neg'' (x : KE) : evR (yv a b c W) (negE x) = -evR (yv a b c W) x :=
  evR_negE _ x (fun k => by rw [yv3, ev_cP])
theorem evR_sub' (p q : KE) : evR (yv a b c W) (subE p q) = evR (yv a b c W) p - evR (yv a b c W) q := by
  simp only [subE, evR, evR_neg'']; ring
theorem evR_Da : evR (yv a b c W) Da = 2 * a + 1 := by
  simp [Da, evR, yv3, Poly.eval, monoEval, v3]
theorem evR_Db : evR (yv a b c W) Db = 2 * b + 1 := by
  simp [Db, evR, yv3, Poly.eval, monoEval, v3]
theorem evR_Dab : evR (yv a b c W) Dab = 2 * ((b + 1) * (a + 1)) - 1 := by
  simp [Dab, evR, yv3, Poly.eval, monoEval, v3]; ring

theorem tri_sound (m u v : Nat) (α β γ : KE) (l : ℕ → ℝ) (hβ : 0 ≤ evR (yv a b c W) β) (hγ : 0 ≤ evR (yv a b c W) γ)
    (h : ∀ ψ ∈ tri m u v α β γ, 0 ≤ evF (yv a b c W) ψ l) :
    evR (yv a b c W) β * |l u| + evR (yv a b c W) γ * |l v| ≤ evR (yv a b c W) α * l m := by
  simp only [tri, sgs, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evF,
    List.sum_cons, List.sum_nil, evR, one', mone, evR_cE'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  push_cast at h1 h2 h3 h4
  rcases abs_cases (l u) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases (l v) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2] <;> linarith

theorem duo_sound (m u : Nat) (l : ℕ → ℝ) (h : ∀ ψ ∈ duo m u, 0 ≤ evF (yv a b c W) ψ l) : |l u| ≤ l m := by
  simp only [duo, sgs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, evF, List.sum_cons, List.sum_nil, one', mone, evR_cE'] at h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem L1_sound (D : KE) (l : ℕ → ℝ) (h : ∀ ψ ∈ L1 D, 0 ≤ evF (yv a b c W) ψ l) :
    CL1 (evR (yv a b c W) D) l := by
  simp only [L1, List.mem_append] at h
  have o : evR (yv a b c W) one' = 1 := by simp [one', evR_cE']
  have e1 := tri_sound a b c W 1 2 3 D one' one' l (by rw [o]; norm_num) (by rw [o]; norm_num) (fun ψ hψ => h ψ (Or.inl (Or.inl hψ)))
  have e2 := tri_sound a b c W 5 6 4 one' one' one' l (by rw [o]; norm_num) (by rw [o]; norm_num) (fun ψ hψ => h ψ (Or.inl (Or.inr hψ)))
  have e3 := tri_sound a b c W 9 8 7 one' one' one' l (by rw [o]; norm_num) (by rw [o]; norm_num) (fun ψ hψ => h ψ (Or.inr hψ))
  rw [o] at e1 e2 e3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem L2_sound (l : ℕ → ℝ) (h : ∀ ψ ∈ L2, 0 ≤ evF (yv a b c W) ψ l) : CL2 l := by
  simp only [L2, List.mem_append] at h
  exact ⟨duo_sound a b c W 10 11 l (fun ψ hψ => h ψ (Or.inl hψ)), duo_sound a b c W 14 13 l (fun ψ hψ => h ψ (Or.inr hψ))⟩

theorem R1_sound (l : ℕ → ℝ) (h : ∀ ψ ∈ R1, 0 ≤ evF (yv a b c W) ψ l) : CR1 l := by
  simp only [R1, List.mem_append] at h
  exact ⟨duo_sound a b c W 5 6 l (fun ψ hψ => h ψ (Or.inl hψ)), duo_sound a b c W 9 8 l (fun ψ hψ => h ψ (Or.inr hψ))⟩

theorem R2_sound (D : KE) (hD : 0 ≤ evR (yv a b c W) D) (l : ℕ → ℝ) (h : ∀ ψ ∈ R2 D, 0 ≤ evF (yv a b c W) ψ l) :
    CR2 (evR (yv a b c W) D) l := by
  simp only [R2, List.mem_append] at h
  have o : evR (yv a b c W) one' = 1 := by simp [one', evR_cE']
  have e1 := tri_sound a b c W 10 11 12 one' one' D l (by rw [o]; norm_num) hD (fun ψ hψ => h ψ (Or.inl (Or.inl hψ)))
  have e2 := tri_sound a b c W 14 13 15 one' one' D l (by rw [o]; norm_num) hD (fun ψ hψ => h ψ (Or.inl (Or.inr hψ)))
  have e3 := tri_sound a b c W 18 16 17 one' one' one' l (by rw [o]; norm_num) (by rw [o]; norm_num) (fun ψ hψ => h ψ (Or.inr hψ))
  rw [o] at e1 e2 e3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem CR2_mono (D D' : ℝ) (h : D ≤ D') (r : ℕ → ℝ) (hr : CR2 D' r) : CR2 D r := by
  obtain ⟨h1, h2, h3⟩ := hr
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (r 12))],
    by linarith [mul_le_mul_of_nonneg_right h (abs_nonneg (r 15))], h3⟩

/-! ### a functional on a cone -/

theorem absLe_sound (hD : Dom a b c W) (u v : KE) (h : absLe u v = true) :
    |evR (yv a b c W) v| ≤ evR (yv a b c W) u := by
  simp only [absLe, Bool.and_eq_true] at h
  have h1 := chkB_sound _ h.1 a b c W hD
  have h2 := chkB_sound _ h.2 a b c W hD
  rw [evR_sub'] at h1; simp only [evR] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem zeroB_sound' (hD : Dom a b c W) (e : KE) (h : zeroB e = true) : evR (yv a b c W) e = 0 := by
  simp only [zeroB, Bool.and_eq_true] at h
  have h1 := chkB_sound e h.1 a b c W hD
  have h2 := chkB_sound _ h.2 a b c W hD
  rw [evR_neg''] at h2; linarith

/-- α m + β u + γ v ≥ 0 when |u| + E |v| ≤ m, |β| ≤ α, |γ| ≤ E α -/
theorem lin_cone (α β γ m u v E : ℝ) (hE : 0 ≤ E) (hm : |u| + E * |v| ≤ m) (hβ : |β| ≤ α) (hγ : |γ| ≤ E * α) :
    0 ≤ m * α + u * β + v * γ := by
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hβ
  have a1 := neg_abs_le (u * β); have a2 := neg_abs_le (v * γ)
  rw [abs_mul] at a1 a2
  have b1 := mul_le_mul_of_nonneg_left hβ (abs_nonneg u)
  have b2 := mul_le_mul_of_nonneg_left hγ (abs_nonneg v)
  have b3 := mul_le_mul_of_nonneg_right hm hα
  nlinarith

theorem lin_cone1 (α β γ m u v : ℝ) (hm : |u| + |v| ≤ m) (hβ : |β| ≤ α) (hγ : |γ| ≤ α) :
    0 ≤ m * α + u * β + v * γ :=
  lin_cone α β γ m u v 1 zero_le_one (by rwa [one_mul]) hβ (by rwa [one_mul])

/-- α f + β u + γ v ≥ 0 when |u| + |v| ≤ E f, E |β| ≤ α, E |γ| ≤ α, E > 0 -/
theorem lin_coneU (α β γ f u v E : ℝ) (hE : 0 < E) (hf : |u| + |v| ≤ E * f) (hβ : |E * β| ≤ α) (hγ : |E * γ| ≤ α) :
    0 ≤ f * α + u * β + v * γ := by
  have := lin_cone α (E * β) (E * γ) (E * f) u v 1 zero_le_one (by linarith) hβ (by linarith)
  have h : 0 ≤ E * (f * α + u * β + v * γ) := by linarith
  exact (mul_nonneg_iff_of_pos_left hE).1 h

/-- the sum over the states of one level -/
theorem sum_lev1 (g : ℕ → ℝ) (h : ∀ x < 20, EL.Words.levN x ≠ 1 → g x = 0) :
    ∑ x ∈ range 20, g x = g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h 0 (by decide) (by decide), h 10 (by decide) (by decide), h 11 (by decide) (by decide),
    h 12 (by decide) (by decide), h 13 (by decide) (by decide), h 14 (by decide) (by decide),
    h 15 (by decide) (by decide), h 16 (by decide) (by decide), h 17 (by decide) (by decide),
    h 18 (by decide) (by decide), h 19 (by decide) (by decide)]; ring
theorem sum_lev2 (g : ℕ → ℝ) (h : ∀ x < 20, EL.Words.levN x ≠ 2 → g x = 0) :
    ∑ x ∈ range 20, g x = g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 4 (by decide) (by decide), h 5 (by decide) (by decide),
    h 6 (by decide) (by decide), h 7 (by decide) (by decide), h 8 (by decide) (by decide),
    h 9 (by decide) (by decide), h 19 (by decide) (by decide)]; ring

def Supp (ℓ : ℕ) (l : ℕ → ℝ) : Prop := ∀ x < 20, EL.Words.levN x ≠ ℓ → l x = 0

variable (hD : Dom a b c W)
include hD

theorem onL1_sound (D : KE) (hDp : 0 < evR (yv a b c W) D) (φ : Nat → KE) (h : onL1 D φ = true) (l : ℕ → ℝ)
    (hs : Supp 1 l) (hl : CL1 (evR (yv a b c W) D) l) : 0 ≤ ∑ x ∈ range 20, l x * evR (yv a b c W) (φ x) := by
  simp only [onL1, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have A := fun u v h => absLe_sound a b c W hD u v h
  have k1 := A _ _ h1; have k2 := A _ _ h2; have k3 := A _ _ h3; have k4 := A _ _ h4
  have k5 := A _ _ h5; have k6 := A _ _ h6
  simp only [evR] at k1 k2
  rw [sum_lev1 _ (fun x hx hn => by rw [hs x hx hn, zero_mul])]
  obtain ⟨c1, c2, c3⟩ := hl
  have e1 := lin_coneU _ _ _ _ _ _ _ hDp c1 k1 k2
  have e2 := lin_cone1 _ _ _ _ _ _ c2 k3 k4
  have e3 := lin_cone1 _ _ _ _ _ _ c3 k5 k6
  linarith

theorem onL2_sound (φ : Nat → KE) (h : onL2 φ = true) (l : ℕ → ℝ)
    (hs : Supp 2 l) (hl : CL2 l) : 0 ≤ ∑ x ∈ range 20, l x * evR (yv a b c W) (φ x) := by
  simp only [onL2, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h1, h2⟩, z1, z2, z3, z4, z5⟩ := h
  have k1 := absLe_sound a b c W hD _ _ h1; have k2 := absLe_sound a b c W hD _ _ h2
  have Z := zeroB_sound' a b c W hD
  rw [sum_lev2 _ (fun x hx hn => by rw [hs x hx hn, zero_mul]), Z _ z1, Z _ z2, Z _ z3, Z _ z4, Z _ z5]
  have e1 := lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using hl.1) k1 (by simp)
  have e2 := lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using hl.2) k2 (by simp)
  linarith

theorem onR1_sound (φ : Nat → KE) (h : onR1 φ = true) (l : ℕ → ℝ)
    (hs : ∀ x < 20, EL.Words.levN x ≠ 1 → l x * evR (yv a b c W) (φ x) = 0) (hl : CR1 l) :
    0 ≤ ∑ x ∈ range 20, l x * evR (yv a b c W) (φ x) := by
  simp only [onR1, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨h1, h2⟩, z1, z2, z3, z4, z5⟩ := h
  have k1 := absLe_sound a b c W hD _ _ h1; have k2 := absLe_sound a b c W hD _ _ h2
  have Z := zeroB_sound' a b c W hD
  rw [sum_lev1 _ hs, Z _ z1, Z _ z2, Z _ z3, Z _ z4, Z _ z5]
  have e1 := lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using hl.1) k1 (by simp)
  have e2 := lin_cone _ _ 0 _ _ 0 0 le_rfl (by simpa using hl.2) k2 (by simp)
  linarith

theorem onR2_sound (D : KE) (hDp : 0 ≤ evR (yv a b c W) D) (φ : Nat → KE) (h : onR2 D φ = true) (l : ℕ → ℝ)
    (hs : ∀ x < 20, EL.Words.levN x ≠ 2 → l x * evR (yv a b c W) (φ x) = 0) (hl : CR2 (evR (yv a b c W) D) l) :
    0 ≤ ∑ x ∈ range 20, l x * evR (yv a b c W) (φ x) := by
  simp only [onR2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have A := fun u v h => absLe_sound a b c W hD u v h
  have k1 := A _ _ h1; have k2 := A _ _ h2; have k3 := A _ _ h3; have k4 := A _ _ h4
  have k5 := A _ _ h5; have k6 := A _ _ h6
  simp only [evR] at k2 k4
  rw [sum_lev2 _ hs]
  obtain ⟨c1, c2, c3⟩ := hl
  have e1 := lin_cone _ _ _ _ _ _ _ hDp c1 k1 k2
  have e2 := lin_cone _ _ _ _ _ _ _ hDp c2 k3 k4
  have e3 := lin_cone1 _ _ _ _ _ _ c3 k5 k6
  linarith

end

/-! ### the pull-back -/

theorem pull_sum (y : Nat → Nat → ℝ) (E : Nat → Nat → ℝ) (P : Fnl → Nat → KE)
    (h0 : ∀ x, evR y (P [] x) = 0)
    (h1 : ∀ q ψ x, evR y (P (q :: ψ) x) = evR y q.2 * E x q.1 + evR y (P ψ x)) (l l' : ℕ → ℝ) :
    ∀ ψ : Fnl, (∀ q ∈ ψ, l' q.1 = ∑ x ∈ range 20, l x * E x q.1) →
      evF y ψ l' = ∑ x ∈ range 20, l x * evR y (P ψ x)
  | [], _ => by simp [evF, h0]
  | q :: ψ, h => by
    have ih := pull_sum y E P h0 h1 l l' ψ (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have e : evF y (q :: ψ) l' = evR y q.2 * l' q.1 + evF y ψ l' := by simp [evF]
    rw [e, ih, h q List.mem_cons_self, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [h1]; ring

theorem st_lt (D : KE) : (L1 D ++ L2 ++ R1 ++ R2 D).all (fun ψ => ψ.all (fun q => decide (q.1 < 20))) = true := rfl

end EL.S98
