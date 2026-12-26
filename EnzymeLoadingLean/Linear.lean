/-
  **Theorem 1 of the paper**: e_r(E X⁻¹) det X = κ det(L X R) for a matrix E of rank r = N - m, m independent rows L with L E = 0 and m
  independent columns R with E R = 0; κ ≠ 0 does not depend on the diagonal matrix X.

  Proof.  Complete L to an invertible U and R to an invertible V.  Then U (E + t X) V has the blocks A + t *, t *, t *, t L X R with A
  invertible.  Its determinant is t^m (det A det(L X R) + O(t)); on the other side det(E + t X) = t^m det X (e_r(E X⁻¹) + O(t)).
-/
import EnzymeLoadingLean.Eigen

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
  have hA : A.det ≠ 0 := by
    sorry
  refine ⟨A.det / (U.det * V.det), div_ne_zero hA (mul_ne_zero hU hV'), fun x hx h0 => ?_⟩
  obtain ⟨q, q0, hq⟩ := det_shift (E * diagonal (fun s => (x s)⁻¹)) r m hr h0
  sorry
end EL.Network
