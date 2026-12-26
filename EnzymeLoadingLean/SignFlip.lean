/-
  **how the sign becomes wrong** (tools for the unsafe side of Theorem 25).

  1. `flip`: a function on ℝ^σ that is affine in each coordinate, vanishes at h₀ and is ≥ 0 near h₀ vanishes near h₀ (reflect one
     coordinate at a time).  e_r of J₀ · diag(h) is such a function of h = 1/x.
  2. `er_eq_zero`: a nonzero vector of range S killed by J gives e_r(J) = 0.
  3. `separate`: a linear map takes a value in a subspace on an open convex set, or a functional on the quotient is negative there.
-/
import EnzymeLoadingLean.SignReduction
import Mathlib.Analysis.LocallyConvex.Separation

set_option Elab.async false
set_option linter.unusedSectionVars false

namespace EL.Network
open Finset Matrix

variable {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]

/-- Σ_I c_I Π_{s ∈ I} h_s -/
def ma (F : Finset (Finset σ)) (c : Finset σ → ℝ) (h : σ → ℝ) : ℝ := ∑ I ∈ F, c I * ∏ s ∈ I, h s

theorem ma_reflect (F : Finset (Finset σ)) (c : Finset σ → ℝ) (h : σ → ℝ) (s : σ) (a : ℝ) :
    ma F c h + ma F c (Function.update h s (2 * a - h s)) = 2 * ma F c (Function.update h s a) := by
  unfold ma
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  by_cases hs : s ∈ I
  · rw [Finset.prod_update_of_mem hs, Finset.prod_update_of_mem hs, ← Finset.mul_prod_erase I h hs, Finset.sdiff_singleton_eq_erase]; ring
  · rw [Finset.prod_update_of_notMem hs, Finset.prod_update_of_notMem hs]; ring

/-- a multi-affine function ≥ 0 on a box and 0 at its centre is 0 on the box -/
theorem flip (F : Finset (Finset σ)) (c : Finset σ → ℝ) (h0 : σ → ℝ) (ε : ℝ)
    (hpos : ∀ h, (∀ s, |h s - h0 s| < ε) → 0 ≤ ma F c h) (hz : ma F c h0 = 0) :
    ∀ h, (∀ s, |h s - h0 s| < ε) → ma F c h = 0 := by
  have key : ∀ A : Finset σ, ∀ h, (∀ s, |h s - h0 s| < ε) → (∀ s, s ∉ A → h s = h0 s) → ma F c h = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro h _ h2; rw [show h = h0 from funext (fun s => h2 s (by simp))]; exact hz
    | insert s A hs ih =>
      intro h h1 h2
      have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (h1 s)
      have e := ma_reflect F c h s (h0 s)
      have a1 : ma F c (Function.update h s (h0 s)) = 0 := by
        refine ih _ (fun t => ?_) (fun t ht => ?_)
        · by_cases hts : t = s
          · subst hts; simpa using hε
          · rw [Function.update_of_ne hts]; exact h1 t
        · by_cases hts : t = s
          · subst hts; simp
          · rw [Function.update_of_ne hts]; exact h2 t (by simp [hts, ht])
      have a2 : 0 ≤ ma F c (Function.update h s (2 * h0 s - h s)) := by
        refine hpos _ (fun t => ?_)
        by_cases hts : t = s
        · subst hts; rw [Function.update_self, show 2 * h0 t - h t - h0 t = -(h t - h0 t) by ring, abs_neg]; exact h1 t
        · rw [Function.update_of_ne hts]; exact h1 t
      have a3 := hpos h h1
      linarith
  exact fun h h1 => key univ h h1 (fun s hs => absurd (mem_univ s) hs)

/-- zero near h₀ is zero everywhere -/
theorem ma_zero (F : Finset (Finset σ)) (c : Finset σ → ℝ) (h0 : σ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hz : ∀ h, (∀ s, |h s - h0 s| < ε) → ma F c h = 0) (h1 : σ → ℝ) : ma F c h1 = 0 := by
  let p : Polynomial ℝ := ∑ I ∈ F, Polynomial.C (c I) * ∏ s ∈ I, (Polynomial.C (h0 s) + Polynomial.X * Polynomial.C (h1 s - h0 s))
  have hp : ∀ t, p.eval t = ma F c (fun s => h0 s + t * (h1 s - h0 s)) := by
    intro t; simp [p, ma, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  let B : ℝ := ∑ s, |h1 s - h0 s| + 1
  have hB : 0 < B := by have : 0 ≤ ∑ s, |h1 s - h0 s| := Finset.sum_nonneg (fun _ _ => abs_nonneg _); simp only [B]; linarith
  have hzero : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono (s := Set.Ioo 0 (ε / B)) ?_ (Set.Ioo_infinite (by positivity)))
    intro t ht
    show p.eval t = 0
    rw [hp]
    refine hz _ (fun s => ?_)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
    have h2 : |h1 s - h0 s| ≤ B := by
      have := Finset.single_le_sum (f := fun s => |h1 s - h0 s|) (fun _ _ => abs_nonneg _) (mem_univ s)
      simp only [B]; linarith
    calc t * |h1 s - h0 s| ≤ t * B := mul_le_mul_of_nonneg_left h2 ht.1.le
      _ < ε / B * B := mul_lt_mul_of_pos_right ht.2 hB
      _ = ε := by field_simp
  have := hp 1
  rw [hzero] at this; simpa using this.symm

/-- **a kernel vector in the range of S gives e_r = 0** -/
theorem er_eq_zero (S : Matrix σ ρ ℝ) (B : Matrix ρ σ ℝ) (y : ρ → ℝ) (h1 : S *ᵥ y ≠ 0) (h2 : (S * B) *ᵥ (S *ᵥ y) = 0) :
    er (S * B) (Module.finrank ℝ (LinearMap.range S.mulVecLin)) = 0 := by
  obtain ⟨C, D, hS, hC, -⟩ := range_factor S
  have hr : Module.finrank ℝ (LinearMap.range S.mulVecLin) ≤ Fintype.card σ := by
    have := Submodule.finrank_le (LinearMap.range S.mulVecLin); simpa using this
  have e : S * B = C * (D * B) := by rw [← Matrix.mul_assoc, ← hS]
  have ey : S *ᵥ y = C *ᵥ (D *ᵥ y) := by rw [Matrix.mulVec_mulVec, ← hS]
  rw [e, er_mul _ hr]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨D *ᵥ y, fun h => h1 (by rw [ey, h, Matrix.mulVec_zero]), ?_⟩
  refine hC _ ?_
  rw [e, ey] at h2
  simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using h2

/-- **the alternative**: z ∘ x ∈ R for some x of the open convex set Ω, or a functional that vanishes on R is negative on z ∘ Ω -/
theorem separate (z : σ → ℝ) (R : Submodule ℝ (σ → ℝ)) (Ω : Set (σ → ℝ)) (h1 : Convex ℝ Ω) (h2 : IsOpen Ω)
    (h : ∀ x ∈ Ω, (fun s => x s * z s) ∉ R) :
    ∃ ψ : (σ → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ R, ψ v = 0) ∧ ∀ x ∈ Ω, ψ (fun s => x s * z s) < 0 := by
  let m : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) := { toFun := fun x s => x s * z s, map_add' := fun a b => by ext s; simp [add_mul], map_smul' := fun a b => by ext s; simp [mul_assoc] }
  let t : Submodule ℝ (σ → ℝ) := R.comap m
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_open h1 h2 t.convex (Set.disjoint_left.2 (fun x hx hx' => h x hx hx'))
  have hu0 : u ≤ 0 := by simpa using hu 0 t.zero_mem
  have hft : ∀ x ∈ t, f x = 0 := by
    intro x hx
    by_contra hne
    have := hu (((u - 1) / f x) • x) (t.smul_mem _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this; linarith
  have hk : (f : (σ → ℝ) →ₗ[ℝ] ℝ) ∈ LinearMap.range (R.mkQ ∘ₗ m).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    refine hft x ?_
    show m x ∈ R
    rw [LinearMap.mem_ker] at hx
    exact (Submodule.Quotient.mk_eq_zero R).1 hx
  obtain ⟨g, hg⟩ := hk
  refine ⟨g ∘ₗ R.mkQ, fun v hv => ?_, fun x hx => ?_⟩
  · show g (R.mkQ v) = 0
    rw [show R.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero R).2 hv, map_zero]
  · have : f x = g (R.mkQ (m x)) := by
      have := congrArg (fun l : (σ → ℝ) →ₗ[ℝ] ℝ => l x) hg
      exact this.symm
    show g (R.mkQ (m x)) < 0
    rw [← this]; exact (hf x hx).trans_le hu0

/-! ### the network -/

variable (N : RNetwork σ ρ)

theorem er_ma (w : ρ → ℝ) (x : σ → ℝ) (r : ℕ) : (-1 : ℝ) ^ r * er (N.jacV w x) r =
    ma (univ.powersetCard r) (fun I => (-1 : ℝ) ^ r * (Matrix.of (fun i j : I => ∑ q, N.stoich i q * ((N.reactant q j : ℝ) * w q))).det) (fun s => (x s)⁻¹) := by
  unfold er ma
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have e : (N.jacV w x).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) =
      Matrix.of (fun i j : I => (x j)⁻¹ * (Matrix.of (fun i j : I => ∑ q, N.stoich i q * ((N.reactant q j : ℝ) * w q))) i j) := by
    ext i j
    simp only [Matrix.submatrix_apply, RNetwork.jacV, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h := Matrix.det_mul_row (fun j : I => (x j)⁻¹) (Matrix.of (fun i j : I => ∑ q, N.stoich i q * ((N.reactant q j : ℝ) * w q)))
  rw [Finset.prod_coe_sort I (fun s => (x s)⁻¹)] at h
  rw [e]
  refine (congrArg (fun d => (-1 : ℝ) ^ r * d) h).trans ?_
  simp only []; ring

/-- **the sign becomes wrong next to a kernel**: at fixed fluxes w, if the sign is stable at some state x₁ and J has a kernel vector
x₀ z ≠ 0 in the range of S at a state x₀ of the open set Ω, then the sign is wrong at some state of Ω -/
theorem exists_negative (w : ρ → ℝ) (x1 : σ → ℝ) (h1 : StableSign (N.jacV w x1) N.rank)
    (Ω : Set (σ → ℝ)) (hΩ : IsOpen Ω) (x0 : σ → ℝ) (hx0 : x0 ∈ Ω) (hpos : ∀ s, 0 < x0 s) (z : σ → ℝ) (y : ρ → ℝ)
    (hz : ∀ s, ∑ r, N.stoich s r * (w r * ∑ t, (N.reactant r t : ℝ) * z t) = 0)
    (hy : ∀ s, x0 s * z s = ∑ r, N.stoich s r * y r) (hne : ∃ s, z s ≠ 0) :
    ∃ x ∈ Ω, (∀ s, 0 < x s) ∧ (-1 : ℝ) ^ N.rank * er (N.jacV w x) N.rank < 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h0 : er (N.jacV w x0) N.rank = 0 := by
    have e : N.jacV w x0 = N.stoich * (Matrix.of (fun r t => (N.reactant r t : ℝ) * w r / x0 t)) := by ext s t; simp [RNetwork.jacV, Matrix.mul_apply]
    have ey : N.stoich *ᵥ y = fun s => x0 s * z s := by ext s; rw [hy]; rfl
    unfold RNetwork.rank
    rw [e]
    refine er_eq_zero _ _ y (fun h => ?_) ?_
    · obtain ⟨s, hs⟩ := hne
      have := congrFun h s
      rw [ey] at this
      exact hs ((mul_eq_zero.1 this).resolve_left (hpos s).ne')
    · rw [ey, ← Matrix.mulVec_mulVec]
      ext s
      show ∑ r, N.stoich s r * (∑ t, (N.reactant r t : ℝ) * w r / x0 t * (x0 t * z t)) = 0
      rw [← hz s]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum (s := univ) (a := w r)]; congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have := (hpos t).ne'
      field_simp
  let h' : σ → ℝ := fun s => (x0 s)⁻¹
  have hc : ContinuousAt (fun h : σ → ℝ => fun s => (h s)⁻¹) h' :=
    continuousAt_pi.2 (fun s => (continuous_apply s).continuousAt.inv₀ (inv_pos.2 (hpos s)).ne')
  have hO : IsOpen (Ω ∩ {x | ∀ s, 0 < x s}) := by
    refine hΩ.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun s => isOpen_lt continuous_const (continuous_apply s))
  have hm : (fun h : σ → ℝ => fun s => (h s)⁻¹) ⁻¹' (Ω ∩ {x | ∀ s, 0 < x s}) ∈ nhds h' := by
    refine hc (hO.mem_nhds ?_)
    have : (fun s => (h' s)⁻¹) = x0 := by ext s; simp [h']
    show (fun s => (h' s)⁻¹) ∈ _
    rw [this]; exact ⟨hx0, hpos⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hm
  set F := (univ : Finset σ).powersetCard N.rank
  set c : Finset σ → ℝ := fun I => (-1 : ℝ) ^ N.rank * (Matrix.of (fun i j : I => ∑ q, N.stoich i q * ((N.reactant q j : ℝ) * w q))).det
  have z1 := flip F c h' ε (fun h hh => by
    have hh' := hball (show h ∈ Metric.ball h' ε from (dist_pi_lt_iff hε).2 (fun s => by rw [Real.dist_eq]; exact hh s))
    have := hcon _ hh'.1 hh'.2
    rw [er_ma] at this
    simpa using this) (by have := er_ma N w x0 N.rank; rw [h0, mul_zero] at this; exact this.symm)
  have z2 := ma_zero F c h' ε hε z1 (fun s => (x1 s)⁻¹)
  unfold StableSign at h1
  rw [er_ma, z2] at h1
  exact lt_irrefl _ h1
end EL.Network
