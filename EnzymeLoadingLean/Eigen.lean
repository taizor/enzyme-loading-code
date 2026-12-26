/-
**the wrong sign is an instability**: (-1)^r e_r(J) < 0 gives J a positive real eigenvalue (`exists_pos_eigenvalue`).
  The characteristic polynomial divided by λ^{N-r} is (-1)^r e_r(J) < 0 at 0 and tends to +∞ (r = rank S, e_k(J) = 0 for k > r).
-/
import EnzymeLoadingLean.SignFlip
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Polynomial

set_option Elab.async false

namespace EL.Network
open Finset Matrix Polynomial

variable {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]

theorem exists_pos_eigenvalue (J : Matrix σ σ ℝ) (r : ℕ) (hr : r ≤ Fintype.card σ) (h0 : ∀ k, r < k → k ≤ Fintype.card σ → er J k = 0)
    (h : (-1 : ℝ) ^ r * er J r < 0) : ∃ μ : ℝ, 0 < μ ∧ ∃ v : σ → ℝ, v ≠ 0 ∧ J *ᵥ v = μ • v := by
  set N := Fintype.card σ
  have hd : J.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim J
  -- the coefficients below N - r vanish
  have hc : ∀ k, k ≤ N → J.charpoly.coeff (N - k) = (-1) ^ k * er J k := fun k hk => er_eq_coeff J k hk
  have hdvd : (X : ℝ[X]) ^ (N - r) ∣ J.charpoly := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd'
    have := hc (N - d) (Nat.sub_le _ _)
    rw [h0 _ (by omega) (Nat.sub_le _ _), mul_zero, show N - (N - d) = d by omega] at this
    exact this
  obtain ⟨q, hq⟩ := hdvd
  have hqm : q.Monic := by
    have := J.charpoly_monic; rw [hq] at this
    exact (monic_X_pow (N - r)).of_mul_monic_left this
  have hq0 : q.eval 0 < 0 := by
    have := hc r hr
    have e : ((X : ℝ[X]) ^ (N - r) * q).coeff (N - r) = q.coeff 0 := by simpa using Polynomial.coeff_X_pow_mul q (N - r) 0
    rw [hq, e] at this
    rw [← Polynomial.coeff_zero_eq_eval_zero, this]; exact h
  have hdeg : 0 < q.degree := by
    rw [Polynomial.Monic.degree_pos hqm]
    rintro rfl; norm_num at hq0
  have ht := q.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hqm.leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hb1, hb2⟩ := ((ht.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨μ, hμ, hz⟩ := intermediate_value_Ioo hb2.le (q.continuous.continuousOn (s := Set.Icc 0 b)) ⟨hq0, hb1⟩
  have hz' : q.eval μ = 0 := hz
  refine ⟨μ, hμ.1, ?_⟩
  have hroot : (Matrix.scalar σ μ - J).det = 0 := by
    rw [← Matrix.eval_charpoly, hq, Polynomial.eval_mul, hz', mul_zero]
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv2
  rw [← hv2]; ext s; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-- minors of J = S B larger than the rank of S vanish -/
theorem er_zero_of_rank (S : Matrix σ ρ ℝ) (B : Matrix ρ σ ℝ) (k : ℕ) (hk : Module.finrank ℝ (LinearMap.range S.mulVecLin) < k) : er (S * B) k = 0 := by
  unfold er
  refine Finset.sum_eq_zero (fun I hI => ?_)
  by_contra hne
  have hcard : I.card = k := (Finset.mem_powersetCard.1 hI).2
  have hu := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  obtain ⟨C, D, hS, -, -⟩ := range_factor S
  have e : (S * B).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) = C.submatrix (fun i : I => (i : σ)) id * (D * B).submatrix id (fun i : I => (i : σ)) := by
    rw [show S * B = C * (D * B) by rw [← Matrix.mul_assoc, ← hS]]; rfl
  have h1 := (congrArg Matrix.rank e).le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  rw [hu, Fintype.card_coe, hcard, Fintype.card_fin] at h1
  exact absurd h1 (not_le.2 hk)

/-- **the wrong sign of a network Jacobian gives a positive real eigenvalue** -/
theorem unstable_of_neg (N : RNetwork σ ρ) (w : ρ → ℝ) (x : σ → ℝ) (h : (-1 : ℝ) ^ N.rank * er (N.jacV w x) N.rank < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : σ → ℝ, v ≠ 0 ∧ N.jacV w x *ᵥ v = μ • v := by
  have e : N.jacV w x = N.stoich * (Matrix.of (fun r t => (N.reactant r t : ℝ) * w r / x t)) := by ext s t; simp [RNetwork.jacV, Matrix.mul_apply]
  refine exists_pos_eigenvalue _ N.rank ?_ (fun k hk _ => by rw [e]; exact er_zero_of_rank _ _ k hk) h
  have := Submodule.finrank_le (LinearMap.range N.stoich.mulVecLin); simpa [RNetwork.rank] using this
end EL.Network
