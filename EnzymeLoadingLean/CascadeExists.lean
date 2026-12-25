/-
  Phase 44: the hypotheses of Theorem S151 are satisfiable (`exists_state`): for every T, all sizes and every W > 0 there are
  positive rates and a positive steady state with every enzyme loaded at most 1/W.  The state is at detailed balance: free
  species at 1, complexes at a small ε, every one-way flux 1.
-/
import EnzymeLoadingLean.CascadeMain

set_option Elab.async false

namespace EL.Cascade
open Finset EL.Network

theorem exists_state (T : ℕ) (n : ℕ → ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ (k : Reaction T n → ℝ) (x : Species T n → ℝ), (net T n).PosSteadyState k x ∧ LoadingLE cascade T n x (1 / W) := by
  let N : ℝ := Fintype.card (cset T n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let e : ℝ := 1 / (W * (N + 1))
  have he : 0 < e := by positivity
  let x : Species T n → ℝ := fun s => match s with | .K => 1 | .P => 1 | .F _ => 1 | .C _ => e
  have hx : ∀ s, 0 < x s := by intro s; cases s <;> first | exact one_pos | exact he
  have hprod : ∀ r, 0 < ∏ s, x s ^ (net T n).reactant r s := fun r => Finset.prod_pos (fun s _ => pow_pos (hx s) _)
  refine ⟨fun r => 1 / ∏ s, x s ^ (net T n).reactant r s, x, ⟨fun r => one_div_pos.2 (hprod r), hx, fun s => ?_⟩, ?_⟩
  · have h1 : ∀ r, (net T n).rate (fun r => 1 / ∏ s, x s ^ (net T n).reactant r s) x r = 1 := fun r => by
      unfold RNetwork.rate; exact one_div_mul_cancel (ne_of_gt (hprod r))
    simp only [h1, mul_one]
    have h2 := sum_rev (net T n) rev rev_rev lhs_rev (fun r => (net T n).stoich s r)
    simp only [stoich_rev (net T n) rev rev_rev lhs_rev, Finset.sum_neg_distrib] at h2
    linarith
  · have key : ∀ E : Species T n, E ∈ enzymes T n → loading x E ((univ.filter (fun c => enz c = E)).image .C) ≤ 1 / W := ?_
    · exact key
    intro E hE
    have hE1 : x E = 1 := by
      cases E with
      | C c => simp [enzymes] at hE
      | _ => rfl
    unfold loading
    rw [hE1, div_one, load_sum]
    have h1 : ∑ c : cset T n, (if enz c = E then x (.C c) else 0) ≤ ∑ _c : cset T n, e :=
      Finset.sum_le_sum (fun c _ => by split_ifs; exacts [le_rfl, he.le])
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    show N * (1 / (W * (N + 1))) ≤ 1 / W
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hW]; nlinarith

end EL.Cascade
