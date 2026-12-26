/-
  **The rank condition of Theorem 1** holds for every feed-forward network and all positive one-way fluxes w.

  Let E = S diag(w) ν.  A solution of E z = 0 is determined by the values on the external enzymes and on the first form of every tier: along a tier each step gives the next form, because
  its coefficient -Σ w₁ w₃/(w₁ + w₂) is not 0, and the enzymes of the tier are known from the tiers before it.  So dim ker E ≤ number of laws.  The laws are independent, so
  rank S ≤ N - number of laws ≤ rank E ≤ rank S.
-/
import EnzymeLoadingLean.Gen
import EnzymeLoadingLean.Eigen

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network Matrix

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] {A : Arch τ ε}

/-- a solution that is 0 on the external enzymes and the first forms is 0 -/
theorem ker_zero (hA : A.Feedforward) (w : A.Re → ℝ) (hw : ∀ r, 0 < w r) (z : A.Sp → ℝ) (h : ∀ s, ∑ r, A.net.stoich s r * (w r * ∑ t, (A.net.reactant r t : ℝ) * z t) = 0)
    (he : ∀ e, z (.inl (.inl e)) = 0) (h0 : ∀ t, z (.inl (.inr ⟨t, 0⟩)) = 0) : ∀ s, z s = 0 := by
  obtain ⟨ρ, hρ⟩ := hA
  have hg : ∀ r, w r * ∑ t, (A.net.reactant r t : ℝ) * z t = w r * ((A.lhs r).map z).sum := fun r => by
    rw [← sum_count]; congr 1; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have bc := fun c => bal_cpx A _ h c
  have br := fun t i => bal_rung A _ h t i
  simp only [hg] at bc br
  -- a complex from its enzyme and its forms
  have cp : ∀ c, (w (c, 1) + w (c, 2)) * z (.inr c) = w (c, 0) * (z (.inl (A.enz c)) + z (.inl (A.low c))) + w (c, 3) * (z (.inl (A.enz c)) + z (.inl (A.high c))) := fun c => by
    have := bc c; simp [Arch.lhs] at this; linarith
  have forms : ∀ m t, ρ t = m → ∀ k, z (.inl (.inr ⟨t, k⟩)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t ht
      have ez : ∀ i, ∀ e ∈ A.act t i, z (.inl e) = 0 := by
        rintro i (e | ⟨u, k⟩) hm
        · exact he e
        · exact ih (ρ u) (ht ▸ hρ u k t ⟨i, hm⟩) u rfl k
      have st : ∀ i : Fin (A.n t), z (.inl (.inr ⟨t, i.castSucc⟩)) = 0 → z (.inl (.inr ⟨t, i.succ⟩)) = 0 := fun i hi => by
        have r := br t i
        have e1 : ∀ e : A.act t i, w (⟨t, i, e⟩, 0) * ((A.lhs (⟨t, i, e⟩, 0)).map z).sum - w (⟨t, i, e⟩, 1) * ((A.lhs (⟨t, i, e⟩, 1)).map z).sum =
            -(w (⟨t, i, e⟩, 1) * w (⟨t, i, e⟩, 3) / (w (⟨t, i, e⟩, 1) + w (⟨t, i, e⟩, 2))) * z (.inl (.inr ⟨t, i.succ⟩)) := fun e => by
          have hc := cp ⟨t, i, e⟩
          have p := add_pos (hw (⟨t, i, e⟩, 1)) (hw (⟨t, i, e⟩, 2))
          have a1 : z (.inl (A.enz ⟨t, i, e⟩)) = 0 := ez i e.1 e.2
          have a2 : z (.inl (A.low ⟨t, i, e⟩)) = 0 := hi
          rw [a1, a2] at hc
          simp only [Arch.lhs, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a2]
          have hc' : (w (⟨t, i, e⟩, 1) + w (⟨t, i, e⟩, 2)) * z (.inr ⟨t, i, e⟩) = w (⟨t, i, e⟩, 3) * z (.inl (.inr ⟨t, i.succ⟩)) := by rw [hc]; simp [Arch.high]
          field_simp
          linear_combination -(w (⟨t, i, e⟩, 1)) * hc'
        rw [Finset.sum_congr rfl (fun e _ => e1 e), ← Finset.sum_mul] at r
        refine (mul_eq_zero.1 r).resolve_left ?_
        rw [Finset.sum_neg_distrib]
        obtain ⟨e, hm⟩ := A.hact t i
        exact (neg_neg_of_pos (Finset.sum_pos (fun e _ => div_pos (mul_pos (hw _) (hw _)) (add_pos (hw _) (hw _))) ⟨⟨e, hm⟩, mem_univ _⟩)).ne
      intro k
      induction k using Fin.induction with
      | zero => exact h0 t
      | succ i hi => exact st i hi
  have free : ∀ f, z (.inl f) = 0 := by
    rintro (e | ⟨t, k⟩); exacts [he e, forms _ t rfl k]
  rintro (f | c)
  · exact free f
  · have := cp c
    rw [free, free, free] at this
    simpa [(add_pos (hw (c, 1)) (hw (c, 2))).ne'] using this

/-- **the rank condition** -/
theorem rank_cond (hA : A.Feedforward) (w : A.Re → ℝ) (hw : ∀ r, 0 < w r) :
    (A.net.stoich * (Matrix.of fun r t => w r * A.net.reactant r t)).rank = A.net.rank ∧ A.net.rank + (Fintype.card ε + Fintype.card τ) = Fintype.card A.Sp := by
  set E := A.net.stoich * (Matrix.of fun r t => w r * A.net.reactant r t) with hE
  have r0 : A.net.rank = A.net.stoich.rank := rfl
  have r1 : E.rank ≤ A.net.rank := Matrix.rank_mul_le_left _ _
  -- the kernel of E
  have r2 : Fintype.card A.Sp ≤ E.rank + (Fintype.card ε + Fintype.card τ) := by
    let F : (A.Sp → ℝ) →ₗ[ℝ] (ε ⊕ τ → ℝ) := LinearMap.funLeft ℝ ℝ (Sum.elim (fun e => .inl (.inl e)) (fun t => .inl (.inr ⟨t, 0⟩)))
    have inj : Function.Injective (F.domRestrict (LinearMap.ker E.mulVecLin)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨z, hz⟩ hF
      have hz' : ∀ s, ∑ r, A.net.stoich s r * (w r * ∑ t, (A.net.reactant r t : ℝ) * z t) = 0 := fun s => by
        have := congrFun (LinearMap.mem_ker.1 hz) s
        rw [Matrix.mulVecLin_apply, hE, ← Matrix.mulVec_mulVec] at this
        simp only [Matrix.mulVec, dotProduct, of_apply, Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring))
      exact Subtype.ext (funext (ker_zero hA w hw z hz' (fun e => congrFun hF (.inl e)) (fun t => congrFun hF (.inr t))))
    have h1 := LinearMap.finrank_le_finrank_of_injective inj
    have h2 := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1 h2
    rw [Fintype.card_sum] at h1
    have : E.rank = Module.finrank ℝ (LinearMap.range E.mulVecLin) := rfl
    omega
  -- the laws
  have r3 : A.net.rank + (Fintype.card ε + Fintype.card τ) ≤ Fintype.card A.Sp := by
    let P : (ε ⊕ τ → ℝ) →ₗ[ℝ] (A.Sp → ℝ) := { toFun := A.psi, map_add' := fun a b => by funext s; rcases s with s | s <;> simp [Arch.psi] <;> ring, map_smul' := fun a b => by funext s; rcases s with s | s <;> simp [Arch.psi] <;> ring }
    have mem : ∀ y, P y ∈ LinearMap.ker A.net.stoichᵀ.mulVecLin := fun y => by
      rw [LinearMap.mem_ker]; funext r
      have := law A y (fun s => A.net.stoich s r) (fun r' => if r' = r then 1 else 0) (fun s => by simp)
      rw [Matrix.mulVecLin_apply]; simp only [Matrix.mulVec, dotProduct, transpose_apply, Pi.zero_apply]
      rw [← this]; exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
    have inj : Function.Injective (P.codRestrict _ mem) := fun y y' h => by
      have h := congrArg Subtype.val h
      funext l; rcases l with e | t
      · exact congrFun h (.inl (.inl e))
      · exact congrFun h (.inl (.inr ⟨t, 0⟩))
    have h1 := LinearMap.finrank_le_finrank_of_injective inj
    have h2 := LinearMap.finrank_range_add_finrank_ker A.net.stoichᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1 h2
    rw [Fintype.card_sum] at h1
    have : A.net.stoichᵀ.rank = Module.finrank ℝ (LinearMap.range A.net.stoichᵀ.mulVecLin) := rfl
    have := Matrix.rank_transpose A.net.stoich
    omega
  omega
end EL.Gen
