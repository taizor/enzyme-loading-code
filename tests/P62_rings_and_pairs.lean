/- The statements of `EL.graphs` in use: values by hand. -/
import EnzymeLoadingLean.Graph
open Finset EL.Gen EL.Statement

/-- three tiers with 1, 2, 3 sites and the same two enzymes: W* = 3 + 2 - 1 -/
example (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h0 : n 0 = 1) (h1 : n 1 = 2) (h2 : n 2 = 3) : (netSame 3 (by norm_num) n hn).Exact 4 := by
  have := EL.graphs.2.2.2.2.1 3 (by norm_num) n hn 2 1 (by decide) (by intro t t' h; fin_cases t <;> fin_cases t' <;> simp_all)
  simp [h1, h2] at this; norm_num at this; exact this

/-- two kinases, two phosphatases, four substrates with one site: W* = 1, although one such tier alone is safe at every loading -/
example : (netRing 4 (fun _ => 1) (fun _ => le_rfl)).Exact 1 := by
  obtain ⟨ω, ⟨⟨S, h1, h2, h3, h4⟩, hu⟩, hE⟩ := EL.graphs.2.2.2.2.2.1 4 (by norm_num) (fun _ => 1) (fun _ => le_rfl)
  have two : (2 : ℝ) ∈ ringRoots 4 (fun _ => 1) := ⟨∅, by simp, by decide, fun _ _ => by norm_num, by norm_num⟩
  have le := hu two
  have ω2 : ω = 2 := by
    have q : (univ \ S).card = 4 - S.card := by rw [card_sdiff_of_subset (subset_univ _)]; simp
    have c : S.card = 0 ∨ S.card = 2 := by
      have a : S.card < 4 := by simpa using card_lt_univ_of_notMem (s := S) (x := (not_forall.1 fun h => h2 (eq_univ_iff_forall.2 h)).choose) (not_forall.1 fun h => h2 (eq_univ_iff_forall.2 h)).choose_spec
      omega
    simp only [prod_const, q] at h4
    rcases c with c | c <;> rw [c] at h4 <;> norm_num at h4
    · have := (pow_eq_one_iff_of_nonneg (show (0 : ℝ) ≤ ω - 1 by linarith) four_ne_zero).1 h4
      linarith
    · have : (ω - 1) * ((ω + 1) / 2) = 1 := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ ω - 1 by linarith) (show (0 : ℝ) ≤ (ω + 1) / 2 by linarith)]
      nlinarith
  rw [ω2] at hE; norm_num at hE; exact hE

/-- a root for three tiers with one site is a root of ω³ = ω² + ω + 1 -/
example (ω : ℝ) (h : ω ^ 3 = ω ^ 2 + ω + 1) (h1 : 1 ≤ ω) : ω ∈ ringRoots 3 (fun _ => 1) :=
  ⟨{0}, by simp, by decide, fun _ _ => by simpa using h1, by
    rw [show (univ \ {0} : Finset (Fin 3)) = {1, 2} by decide, prod_pair (by decide), prod_singleton]; push_cast; linear_combination (h) / 2⟩

/-- the same value for two kinases, two phosphatases and four substrates with N sites, from the statement on circuits of even length -/
example (N : ℕ) (h : 1 ≤ N) : (netRing 4 (fun _ => N) (fun _ => h)).Exact (2 * N - 1) :=
  EL.graphs.2.2.2.2.2.2.2 _ _ _ _ _ (ring_edges (by norm_num)) ring_connected N (fun _ => le_rfl) h _ _ _ (ring_self (by norm_num)) (by norm_num) (fun _ _ => rfl)

/-- total amounts, any pattern of tiers with one site: it is enough that every enzyme is twice as abundant as its substrates together -/
example (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] (A : Arch τ ε) (e p : τ → A.Free) (E : A.Edges e p) (h1 : ∀ t, A.n t ≤ 1) (k : A.Re → ℝ) (x : A.Sp → ℝ)
    (hx : A.net.PosSteadyState k x) (h : ∀ t₀, ∀ f ∈ ({e t₀, p t₀} : Finset A.Free), 2 * (∑ t with f ∈ ({e t, p t} : Finset A.Free), A.substrateTotal x t) ≤ A.enzymeTotal x f) :
    EL.Network.StableSign (A.net.jac k x) A.net.rank :=
  EL.graphs.2.2.2.1 _ _ A e p E (fun _ => 1) (fun _ => one_pos) (by have := EL.graphs.2.2.1 _ _ A e p E 1 h1 le_rfl; norm_num at this; intro k x hx hl; exact this k x hx fun f => by simpa using hl f) k x hx (by norm_num; simpa using h)
