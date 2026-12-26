/-
  **the stable sign from a kernel condition** (replaces Theorem 1, Lemma 2 and Lemma 3 of the main text on the
  route to Theorem S151).

  A reversible mass-action network, a positive state x and positive one-way fluxes w with S w = 0.  Shrink the net fluxes:
  w_τ = w̄ + τ (w - w̄), w̄ the mean over each reversible pair.  The state x, hence every loading, does not change.
    * at τ = 0 (detailed balance) -J X = ½ S diag(w̄) Sᵀ is positive semidefinite, so (-1)^r e_r(J) ≥ 0;
    * e_r(J) = det of J on the range of S, so e_r(J) ≠ 0 as soon as J is injective there;
    * e_r is continuous in τ, so the sign at τ = 1 is the sign at τ = 0.
  Hence the stable sign holds at w when, for every positive steady flux at the same x, the only tangent vector z with
  x z in the range of S is 0.  No kernel basis, no compound matrix and no sign of a constant κ is needed.
-/
import EnzymeLoadingLean.Statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

set_option Elab.async false

namespace EL.Network
open Finset Matrix Polynomial

variable {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ]

/-- the Jacobian for given one-way fluxes w at the state x -/
noncomputable def RNetwork.jacV (N : RNetwork σ ρ) (w : ρ → ℝ) (x : σ → ℝ) : Matrix σ σ ℝ :=
  fun s t => ∑ r, N.stoich s r * ((N.reactant r t : ℝ) * w r / x t)

theorem jac_eq (N : RNetwork σ ρ) (k : ρ → ℝ) (x : σ → ℝ) : N.jac k x = N.jacV (N.rate k x) x := rfl

/-! ### e_r of a product through an r-dimensional space -/

theorem er_eq_coeff (J : Matrix σ σ ℝ) (r : ℕ) (hr : r ≤ Fintype.card σ) :
    J.charpoly.coeff (Fintype.card σ - r) = (-1) ^ r * er J r := by
  rw [Matrix.charpoly_coeff_eq_sum_minors _ _ hr]; rfl

/-- e_r(C M) = det(M C) for C with r columns -/
theorem er_mul (r : ℕ) (hr : r ≤ Fintype.card σ) (C : Matrix σ (Fin r) ℝ) (M : Matrix (Fin r) σ ℝ) : er (C * M) r = (M * C).det := by
  have h1 := er_eq_coeff (C * M) r hr
  have h2 := Matrix.charpoly_mul_comm_of_le (R := ℝ) (A := C) (B := M) (by simpa using hr)
  rw [h2] at h1
  have h3 : (X ^ (Fintype.card σ - Fintype.card (Fin r)) * (M * C).charpoly).coeff (Fintype.card σ - r) = (M * C).charpoly.coeff 0 := by
    rw [Fintype.card_fin, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  rw [h3] at h1
  have h4 := Matrix.det_eq_sign_charpoly_coeff (M * C)
  rw [Fintype.card_fin] at h4
  rw [h4, h1, ← mul_assoc, ← mul_pow]; simp

/-- a matrix factors through its range -/
theorem range_factor (S : Matrix σ ρ ℝ) :
    ∃ (C : Matrix σ (Fin (Module.finrank ℝ (LinearMap.range S.mulVecLin))) ℝ)
      (D : Matrix (Fin (Module.finrank ℝ (LinearMap.range S.mulVecLin))) ρ ℝ), S = C * D ∧ (∀ u, C *ᵥ u = 0 → u = 0) ∧
        ∀ u, ∃ y, C *ᵥ u = S *ᵥ y := by
  classical
  let V := LinearMap.range S.mulVecLin
  let b := Module.finBasis ℝ V
  let C : Matrix σ (Fin (Module.finrank ℝ V)) ℝ := fun s i => (b i : σ → ℝ) s
  have hC : ∀ u, C *ᵥ u = ((∑ i, u i • b i : V) : σ → ℝ) := by
    intro u; funext s
    simp only [C, mulVec, dotProduct, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  let col : ρ → V := fun r => ⟨S *ᵥ Pi.single r 1, ⟨Pi.single r 1, rfl⟩⟩
  refine ⟨C, fun i r => b.repr (col r) i, ?_, fun u hu => ?_, fun u => ?_⟩
  · ext s r
    have h := congrFun (hC (fun i => b.repr (col r) i)) s
    rw [b.sum_repr] at h
    have e : (col r : σ → ℝ) s = S s r := by simp [col]
    rw [e] at h; rw [← h]; rfl
  · rw [hC] at hu
    have h0 : ∑ i, u i • b i = 0 := Subtype.ext hu
    funext i; exact Fintype.linearIndependent_iff.1 b.linearIndependent u h0 i
  · obtain ⟨y, hy⟩ := (∑ i, u i • b i : V).2
    exact ⟨y, by rw [hC, ← hy]; rfl⟩

/-- **e_r(S B) ≠ 0 when S B is injective on the range of S** -/
theorem er_ne_zero (S : Matrix σ ρ ℝ) (B : Matrix ρ σ ℝ) (h : ∀ y, (S * B) *ᵥ (S *ᵥ y) = 0 → S *ᵥ y = 0) :
    er (S * B) (Module.finrank ℝ (LinearMap.range S.mulVecLin)) ≠ 0 := by
  obtain ⟨C, D, hS, hC, hR⟩ := range_factor S
  have hr : Module.finrank ℝ (LinearMap.range S.mulVecLin) ≤ Fintype.card σ := by
    have := Submodule.finrank_le (LinearMap.range S.mulVecLin); simpa using this
  have e : S * B = C * (D * B) := by rw [← Matrix.mul_assoc, ← hS]
  rw [e, er_mul _ hr]
  intro h0
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hu
  apply hC
  obtain ⟨y, hy⟩ := hR u
  rw [hy]
  apply h
  rw [← hy, e, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-! ### the homotopy -/

section
variable (N : RNetwork σ ρ) (rev : ρ → ρ) (hrev : ∀ r, rev (rev r) = r) (hR : ∀ r, N.reactant (rev r) = N.product r)
include hrev hR

theorem prod_rev (r : ρ) : N.product (rev r) = N.reactant r := by rw [← hR, hrev]
theorem stoich_rev (s : σ) (r : ρ) : N.stoich s (rev r) = -N.stoich s r := by
  unfold RNetwork.stoich; rw [hR, prod_rev N rev hrev hR]; ring

theorem sum_rev (f : ρ → ℝ) : ∑ r, f (rev r) = ∑ r, f r :=
  (Equiv.ofBijective rev ⟨fun a b h => by rw [← hrev a, h, hrev], fun a => ⟨rev a, hrev a⟩⟩).sum_comp f

/-- detailed balance: (-1)^r e_r(J) ≥ 0 -/
theorem er_balanced (w : ρ → ℝ) (hw : ∀ r, 0 < w r) (hb : ∀ r, w (rev r) = w r) (x : σ → ℝ) (hx : ∀ s, 0 < x s) (r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r * er (N.jacV w x) r := by
  unfold er
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg (fun I hI => ?_)
  have hc : I.card = r := (Finset.mem_powersetCard.1 hI).2
  -- the factor P = ½ S diag(w) Sᵀ
  let Q : Matrix σ ρ ℝ := fun s q => N.stoich s q * Real.sqrt (w q / 2)
  have hJ : ∀ s t, N.jacV w x s t = -((Q * Qᵀ) s t * (x t)⁻¹) := by
    intro s t
    have h1 : ∑ q, N.stoich s q * ((N.reactant q t : ℝ) * w q) = -∑ q, N.stoich s q * ((N.product q t : ℝ) * w q) := by
      rw [← sum_rev N rev hrev hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [stoich_rev N rev hrev hR, hR, hb]; ring
    have h2 : (Q * Qᵀ) s t = -∑ q, N.stoich s q * ((N.reactant q t : ℝ) * w q) := by
      have h3 : (Q * Qᵀ) s t = (∑ q, N.stoich s q * ((N.product q t : ℝ) * w q) - ∑ q, N.stoich s q * ((N.reactant q t : ℝ) * w q)) / 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have hs : Real.sqrt (w q / 2) * Real.sqrt (w q / 2) = w q / 2 := Real.mul_self_sqrt (by have := hw q; positivity)
        show N.stoich s q * Real.sqrt (w q / 2) * (N.stoich t q * Real.sqrt (w q / 2)) = _
        have : N.stoich t q = (N.product q t : ℝ) - N.reactant q t := rfl
        calc _ = N.stoich s q * N.stoich t q * (Real.sqrt (w q / 2) * Real.sqrt (w q / 2)) := by ring
          _ = _ := by rw [hs, this]; ring
      rw [h3]; linarith
    rw [h2, neg_mul, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun q _ => by rw [div_eq_mul_inv]; ring)
  have e : (N.jacV w x).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) =
      -((Q * Qᵀ).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) * Matrix.diagonal (fun i : I => (x i)⁻¹)) := by
    ext i j; simp [Matrix.mul_diagonal, hJ]
  have hP : ((Q * Qᵀ).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ))).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.submatrix _
  rw [e, Matrix.det_neg, Matrix.det_mul, Matrix.det_diagonal, Fintype.card_coe, hc, ← mul_assoc, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
  exact mul_nonneg hP.det_nonneg (Finset.prod_nonneg (fun i _ => (inv_pos.2 (hx i)).le))

/-- the net fluxes of w times τ, the means of each reversible pair unchanged -/
noncomputable def shrink {ρ : Type} (rev : ρ → ρ) (w : ρ → ℝ) (τ : ℝ) : ρ → ℝ := fun r => (w r + w (rev r)) / 2 + τ * ((w r - w (rev r)) / 2)

/-- **the stable sign from the kernel condition**: x > 0, w > 0 steady; for every flux w' = shrink w τ, 0 ≤ τ ≤ 1, at the same x the
only z with S diag(w') ν z = 0 and x z in the range of S is z = 0 -/
theorem stable_of_kernel (x : σ → ℝ) (hx : ∀ s, 0 < x s) (w : ρ → ℝ) (hw : ∀ r, 0 < w r) (hs : ∀ s, ∑ r, N.stoich s r * w r = 0)
    (hker : ∀ w' : ρ → ℝ, (∃ τ, 0 ≤ τ ∧ τ ≤ 1 ∧ w' = shrink rev w τ) → (∀ r, 0 < w' r) → (∀ s, ∑ r, N.stoich s r * w' r = 0) →
      ∀ (z : σ → ℝ) (y : ρ → ℝ), (∀ s, ∑ r, N.stoich s r * (w' r * ∑ t, (N.reactant r t : ℝ) * z t) = 0) →
        (∀ s, x s * z s = ∑ r, N.stoich s r * y r) → ∀ s, z s = 0) :
    StableSign (N.jacV w x) N.rank := by
  let wt : ℝ → ρ → ℝ := fun τ r => (w r + w (rev r)) / 2 + τ * ((w r - w (rev r)) / 2)
  have hwt : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ r, 0 < wt τ r := by
    intro τ h0 h1 r
    have a := hw r; have b := hw (rev r)
    show 0 < (w r + w (rev r)) / 2 + τ * ((w r - w (rev r)) / 2)
    nlinarith [mul_nonneg h0 a.le, mul_nonneg (by linarith : 0 ≤ 1 - τ) b.le, mul_nonneg h0 b.le, mul_nonneg (by linarith : 0 ≤ 1 - τ) a.le]
  have hst : ∀ τ s, ∑ r, N.stoich s r * wt τ r = 0 := by
    intro τ s
    have h2 : ∑ r, N.stoich s r * w (rev r) = 0 := by
      have := sum_rev N rev hrev hR (fun r => N.stoich s r * w (rev r))
      simp only [stoich_rev N rev hrev hR, hrev] at this
      rw [← this]; simp [Finset.sum_neg_distrib, hs s]
    have : ∑ r, N.stoich s r * wt τ r = (1 + τ) / 2 * ∑ r, N.stoich s r * w r + (1 - τ) / 2 * ∑ r, N.stoich s r * w (rev r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun r _ => by simp only [wt]; ring)
    rw [this, hs s, h2]; ring
  let F : ℝ → ℝ := fun τ => (-1 : ℝ) ^ N.rank * er (N.jacV (wt τ) x) N.rank
  have hcont : Continuous F := by
    apply Continuous.mul continuous_const
    refine continuous_finsetSum _ (fun I _ => ?_)
    apply Continuous.matrix_det
    refine continuous_matrix (fun i j => ?_)
    simp only [Matrix.submatrix_apply, RNetwork.jacV]
    refine continuous_finsetSum _ (fun r _ => ?_)
    simp only [wt]; fun_prop
  have hne : ∀ τ, 0 ≤ τ → τ ≤ 1 → F τ ≠ 0 := by
    intro τ h0 h1
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    let B : Matrix ρ σ ℝ := fun r t => (N.reactant r t : ℝ) * wt τ r / x t
    have eJ : N.jacV (wt τ) x = N.stoich * B := by ext s t; rfl
    rw [eJ]
    refine er_ne_zero N.stoich B (fun y hy => ?_)
    let z : σ → ℝ := fun s => (N.stoich *ᵥ y) s / x s
    have hz := hker (wt τ) ⟨τ, h0, h1, rfl⟩ (hwt τ h0 h1) (hst τ) z y (fun s => ?_) (fun s => ?_)
    · funext s
      have := hz s
      simp only [z] at this
      simpa using (div_eq_zero_iff.1 this).resolve_right (hx s).ne'
    · have h := congrFun hy s
      rw [← Matrix.mulVec_mulVec] at h
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
      refine Eq.trans (Finset.sum_congr rfl (fun r _ => ?_)) h
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [B, z, Matrix.mulVec, dotProduct]; ring
    · simp only [z, Matrix.mulVec, dotProduct]
      exact mul_div_cancel₀ _ (hx s).ne'
  have h0 : 0 < F 0 := by
    refine lt_of_le_of_ne ?_ (hne 0 le_rfl zero_le_one).symm
    exact er_balanced N rev hrev hR (wt 0) (hwt 0 le_rfl zero_le_one) (fun r => by simp only [wt, hrev]; ring) x hx _
  have h1 : 0 < F 1 := by
    by_contra hneg
    push Not at hneg
    obtain ⟨τ, ⟨a, b⟩, hτ⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨hneg, h0.le⟩
    exact hne τ a b hτ
  have e1 : wt 1 = w := by funext r; simp only [wt]; ring
  have : F 1 = (-1 : ℝ) ^ N.rank * er (N.jacV w x) N.rank := by simp only [F, e1]
  unfold StableSign; rw [← this]; exact h1
end

end EL.Network
