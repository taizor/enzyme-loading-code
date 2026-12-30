/- `EL.Statement.Loads` in use: a bound for each enzyme. -/
import EnzymeLoadingLean.Graph
open Finset EL.Gen EL.Statement EL.Network

/-- four tiers with one site around four enzymes: if the product of the bounds W is < 1, some state with loadings at most 1/W f has the wrong sign, however unequal the W f are -/
example (W : (netRing 4 (fun _ => 1) (fun _ => le_rfl)).Free → ℝ) (hW : ∀ f, 0 < W f) (h : W (.inl 0) * W (.inl 1) * W (.inl 2) * W (.inl 3) < 1) :
    ∃ (k : (netRing 4 (fun _ => 1) (fun _ => le_rfl)).Re → ℝ) (x : (netRing 4 (fun _ => 1) (fun _ => le_rfl)).Sp → ℝ), (netRing 4 (fun _ => 1) (fun _ => le_rfl)).net.PosSteadyState k x ∧
      (netRing 4 (fun _ => 1) (fun _ => le_rfl)).LoadAt x W ∧ (-1 : ℝ) ^ (netRing 4 (fun _ => 1) (fun _ => le_rfl)).net.rank * er ((netRing 4 (fun _ => 1) (fun _ => le_rfl)).net.jac k x) (netRing 4 (fun _ => 1) (fun _ => le_rfl)).net.rank < 0 := by
  obtain ⟨k, x, a, b, c, _⟩ := (EL.graphs.1 _ _ _ _ _ (ring_edges (by norm_num)) W hW).2 ring_connected (fun g => by
    have := g.2 _ _ _ (ring_self (by norm_num)) ∅ (empty_subset _) (by simp) (by decide)
    simp only [ringProdAt, prod_range_succ, prod_range_zero, rho, notMem_empty, ite_false, one_mul, netRing] at this
    norm_num at this
    exact absurd this (not_le.2 h))
  exact ⟨k, x, a, b, c⟩
