/-
  **Theorem 1 of the paper**: e_r(E X⁻¹) det X = κ det(L X R) for a matrix E of rank r = N - m, m independent rows L with L E = 0 and m
  independent columns R with E R = 0; κ ≠ 0 does not depend on the diagonal matrix X.

  Proof.  Complete L to an invertible U and R to an invertible V.  Then U (E + t X) V has the blocks A + t *, t *, t *, t L X R with A
  invertible.  Its determinant is t^m (det A det(L X R) + O(t)); on the other side det(E + t X) = t^m det X (e_r(E X⁻¹) + O(t)).
-/
import EnzymeLoadingLean.Eigen
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option Elab.async false

namespace EL.Network
open Finset Matrix Polynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- independent rows can be completed to an invertible matrix -/
theorem complete (m r : ℕ) (e : Fin r ⊕ Fin m ≃ σ) (L : Matrix (Fin m) σ ℝ) (hL : LinearIndependent ℝ L.row) : ∃ Y : Matrix (Fin r) σ ℝ, ((fromRows Y L).submatrix id e).det ≠ 0 := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range L.row))
  have hd : Module.finrank ℝ Q = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hQ
    have h2 := finrank_span_eq_card hL
    have h3 : Fintype.card σ = r + m := by rw [← Fintype.card_congr e]; simp
    rw [h2, Module.finrank_fintype_fun_eq_card, h3, Fintype.card_fin] at h1; omega
  let b := Module.finBasisOfFinrankEq ℝ Q hd
  let Y : Matrix (Fin r) σ ℝ := fun i => (b i : σ → ℝ)
  have hY : LinearIndependent ℝ Y.row := b.linearIndependent.map' Q.subtype (Submodule.ker_subtype _)
  refine ⟨Y, ?_⟩
  have hsum : LinearIndependent ℝ (Sum.elim Y.row L.row) := hY.sum_type hL (hQ.symm.disjoint.mono_left (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2)))
  have hs : LinearIndependent ℝ ((fromRows Y L).submatrix id e).row := by
    have := hsum.map' (LinearMap.funLeft ℝ ℝ e) (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℝ ℝ e e.surjective))
    convert this using 1
    funext i j; rcases i with i | i <;> rfl
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hs) |>.ne_zero

/-- the characteristic polynomial of -J at t, when the minors larger than r vanish -/
theorem det_shift (J : Matrix σ σ ℝ) (r m : ℕ) (hr : r + m = Fintype.card σ) (h0 : ∀ k, r < k → k ≤ Fintype.card σ → er J k = 0) :
    ∃ q : ℝ[X], q.eval 0 = er J r ∧ ∀ t : ℝ, (t • (1 : Matrix σ σ ℝ) + J).det = t ^ m * q.eval t := by
  have neg : ∀ k, er (-J) k = (-1) ^ k * er J k := fun k => by
    unfold er; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I hI => ?_)
    rw [show (-J).submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) = -J.submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ)) from rfl, det_neg, Fintype.card_coe, (mem_powersetCard.1 hI).2]
  have hc : ∀ k, k ≤ Fintype.card σ → (-J).charpoly.coeff (Fintype.card σ - k) = er J k := fun k hk => by
    rw [er_eq_coeff _ k hk, neg, ← mul_assoc, ← mul_pow]; simp
  have hdvd : (X : ℝ[X]) ^ m ∣ (-J).charpoly := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := hc (Fintype.card σ - d) (Nat.sub_le _ _)
    rwa [h0 _ (by omega) (Nat.sub_le _ _), show Fintype.card σ - (Fintype.card σ - d) = d by omega] at this
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_, fun t => ?_⟩
  · have := hc r (by omega)
    rw [show Fintype.card σ - r = m by omega, hq] at this
    have e : ((X : ℝ[X]) ^ m * q).coeff m = q.coeff 0 := by simpa using Polynomial.coeff_X_pow_mul q m 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← e]; exact this
  · have h := Matrix.eval_charpoly (-J) t
    rw [sub_neg_eq_add, hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, Matrix.one_apply]

theorem Theorem1_matrix (r m : ℕ) (hr : r + m = Fintype.card σ) (E : Matrix σ σ ℝ) (L : Matrix (Fin m) σ ℝ) (R : Matrix σ (Fin m) ℝ) (hL : LinearIndependent ℝ L.row) (hR : LinearIndependent ℝ R.col)
    (h1 : L * E = 0) (h2 : E * R = 0) (hE : E.rank = r) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ x : σ → ℝ, (∀ s, x s ≠ 0) → (∀ k, r < k → k ≤ Fintype.card σ → er (E * diagonal (fun s => (x s)⁻¹)) k = 0) →
      er (E * diagonal (fun s => (x s)⁻¹)) r * ∏ s, x s = κ * (L * diagonal x * R).det := by
  let e : Fin r ⊕ Fin m ≃ σ := Fintype.equivOfCardEq (by simpa using hr)
  obtain ⟨Y, hU⟩ := complete m r e L hL
  obtain ⟨Z, hV⟩ := complete m r e Rᵀ hR
  let Zt := Zᵀ
  set U := (fromRows Y L).submatrix id e with eU
  set V := (fromCols Zt R).submatrix e id with eV
  have hV' : V.det ≠ 0 := by
    have : V = ((fromRows Z Rᵀ).submatrix id e)ᵀ := by ext i j; rcases j with j | j <;> rfl
    rw [this, det_transpose]; exact hV
  -- the blocks of U M V
  have blk : ∀ M : Matrix σ σ ℝ, U * M.submatrix e e * V = fromBlocks (Y * M * Zt) (Y * M * R) (L * M * Zt) (L * M * R) := fun M => by
    rw [eU, eV, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, submatrix_id_id, fromRows_mul, fromRows_mul_fromCols]
  have dt : ∀ M : Matrix σ σ ℝ, U.det * M.det * V.det = (fromBlocks (Y * M * Zt) (Y * M * R) (L * M * Zt) (L * M * R)).det := fun M => by
    rw [← blk, det_mul, det_mul, det_submatrix_equiv_self]
  set A := Y * E * Zt
  have e1 : fromBlocks (Y * E * Zt) (Y * E * R) (L * E * Zt) (L * E * R) = fromRows (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin m) (Fin r) ℝ) * (A * fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ)) := by
    rw [show Y * E * R = 0 by rw [Matrix.mul_assoc, h2, Matrix.mul_zero], h1, Matrix.zero_mul, Matrix.zero_mul]
    rw [mul_fromCols, fromRows_mul_fromCols]; simp [A]
  have hA : A.det ≠ 0 := by
    -- the rank of A is r
    have uU : IsUnit U.det := isUnit_iff_ne_zero.2 hU
    have uV : IsUnit V.det := isUnit_iff_ne_zero.2 hV'
    have e2 : E.submatrix e e = U⁻¹ * (fromRows (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin m) (Fin r) ℝ) * (A * fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin m) ℝ))) * V⁻¹ := by
      rw [← e1, ← blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uU, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uV, Matrix.mul_one]
    have k1 : r ≤ A.rank := by
      refine hE.ge.trans ?_
      rw [← Matrix.rank_submatrix E e e, e2]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)))
    have k2 : A.rank = Fintype.card (Fin r) := le_antisymm (Matrix.rank_le_card_width A) (by simpa using k1)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 (Matrix.mulVec_surjective_iff_rank_eq_card.2 k2))).ne_zero
  refine ⟨A.det / (U.det * V.det), div_ne_zero hA (mul_ne_zero hU hV'), fun x hx h0 => ?_⟩
  obtain ⟨q, q0, hq⟩ := det_shift (E * diagonal (fun s => (x s)⁻¹)) r m hr h0
  let P := Y * diagonal x * Zt
  let Q := Y * diagonal x * R
  let S := L * diagonal x * Zt
  let T := L * diagonal x * R
  let g : ℝ → ℝ := fun t => (fromBlocks (A + t • P) (t • Q) S T).det
  have gc : Continuous g := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks] <;> fun_prop
  have key : (fun t => U.det * V.det * (∏ s, x s) * q.eval t) = g := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (continuous_const.mul q.continuous) gc (fun t ht => ?_)
    have ht : t ≠ 0 := ht
    have l : (E + t • diagonal x).det = t ^ m * q.eval t * ∏ s, x s := by
      rw [← hq t, ← det_diagonal, ← det_mul]; congr 1
      rw [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc, diagonal_mul_diagonal, add_comm]
      congr 1
      rw [show (fun i => (x i)⁻¹ * x i) = fun _ => 1 from funext fun i => inv_mul_cancel₀ (hx i), diagonal_one, Matrix.mul_one]
    have b := dt (E + t • diagonal x)
    have b1 : fromBlocks (Y * (E + t • diagonal x) * Zt) (Y * (E + t • diagonal x) * R) (L * (E + t • diagonal x) * Zt) (L * (E + t • diagonal x) * R) =
        fromBlocks 1 0 0 (t • 1) * fromBlocks (A + t • P) (t • Q) S T := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_add, Matrix.add_mul, h1, Matrix.zero_mul, zero_add, Matrix.mul_assoc Y E R, h2, Matrix.mul_zero, Matrix.one_mul, add_zero, Matrix.mul_smul, Matrix.smul_mul, smul_zero, zero_add, A, P, Q, S, T]
    rw [b1, det_mul, det_fromBlocks_zero₁₂, det_one, one_mul, det_smul, det_one, mul_one, Fintype.card_fin, l] at b
    refine mul_left_cancel₀ (pow_ne_zero m ht) ?_
    show t ^ m * (U.det * V.det * (∏ s, x s) * q.eval t) = t ^ m * g t
    rw [← b]; ring
  have k0 := congrFun key 0
  have g0 : g 0 = A.det * T.det := by simp only [g, zero_smul, add_zero]; exact det_fromBlocks_zero₁₂ _ _ _
  rw [g0] at k0; simp only [q0] at k0
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hU hV'), ← k0]; ring

/-- **Theorem 1 of the paper** -/
theorem Theorem1 {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] (N : RNetwork σ ρ) (w : ρ → ℝ) (m : ℕ) (L : Matrix (Fin m) σ ℝ) (R : Matrix σ (Fin m) ℝ)
    (hL : LinearIndependent ℝ L.row) (hR : LinearIndependent ℝ R.col) (h1 : L * N.stoich = 0) (h2 : N.stoich * (Matrix.of fun r t => w r * N.reactant r t) * R = 0)
    (hE : (N.stoich * (Matrix.of fun r t => w r * N.reactant r t)).rank = N.rank) (hr : N.rank + m = Fintype.card σ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (k : ρ → ℝ) (x : σ → ℝ), (∀ s, 0 < x s) → N.rate k x = w → er (N.jac k x) N.rank * ∏ s, x s = κ * (L * Matrix.diagonal x * R).det := by
  classical
  obtain ⟨κ, k0, H⟩ := Theorem1_matrix N.rank m hr _ L R hL hR (by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]) h2 hE
  refine ⟨κ, k0, fun k x hx hw => ?_⟩
  have e : N.jac k x = N.stoich * (Matrix.of fun r t => w r * N.reactant r t) * diagonal (fun s => (x s)⁻¹) := by
    ext s t
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hw]; simp only [of_apply]; ring
  rw [e]
  exact H x (fun s => (hx s).ne') (fun j hj _ => by rw [Matrix.mul_assoc]; exact er_zero_of_rank _ _ j hj)
end EL.Network
