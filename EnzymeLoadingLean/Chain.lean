/-
  Phase 12 (vertex, step 1–2): the exact chain decomposition of h along the carriers (VERTEX.md).

  The carriers are the letters of ratio −(n + 1): 6 (C0:10/00, offset (0, −n)) and 7 (C0:10/01, offset (−n, 0)).
  For a direction u with opposite signs (u₁ u₂ ≤ 0) both carriers act on −u, and
    max(K₆, K₇) = (n + 1) h_t(−u) + n · max(−u₁, −u₂).
  Hence (`chain_le`)  h_t(u) ≤ B_t(u),  B_0 = h_0,  B_{t+1}(u) = max(NC_t(u), (n_{t+1} + 1) B_t(−u) + n_{t+1} max(−u₁, −u₂)),
  NC_t(u) the largest contribution of a non-carrier letter (Lemma S64, `hT_succ`).
  Unfolding (`chain_stop`): B_t(u) ≤ C_τ^t(u) for some stop tier τ ≤ t, where C_τ^τ is the stop value (h_0 at τ = 0,
  NC_{τ−1} at τ ≥ 1) and C_τ^{s+1}(u) = (n_{s+1} + 1) C_τ^s(−u) + n_{s+1} max(−u₁, −u₂).
-/
import EnzymeLoadingLean.S64

namespace EL.Chain
open EL.Support EL.Cones EL.Letters EL.S64 Finset

def isCarrier (i : Fin 37) : Bool := (L i).gc == -1 && (L i).gn == -1

theorem carriers : (univ.filter (fun i : Fin 37 => isCarrier i = true)) = {6, 7} := by decide

theorem carrier_data : L 6 = ⟨-1, -1, 0, 0, 0, -1⟩ ∧ L 7 = ⟨-1, -1, 0, -1, 0, 0⟩ := by decide

/-- the non-carrier part of the Bellman step (a non-carrier letter exists: letter 0) -/
noncomputable def NC (n : ℕ → ℝ) (t : ℕ) (u : Row) : ℝ :=
  (univ.filter (fun i : Fin 37 => isCarrier i = false)).sup' ⟨0, by simp [isCarrier]; decide⟩ (fun i => K n t i u)

def negPart (u : Row) : ℝ := max (-u.1) (-u.2)

/-- the chain bound -/
noncomputable def Bch (n : ℕ → ℝ) : ℕ → Row → ℝ
  | 0, u => hT n 0 u
  | t + 1, u => max (NC n t u) ((n (t + 1) + 1) * Bch n t (-u) + n (t + 1) * negPart u)

def Opp (u : Row) : Prop := u.1 * u.2 ≤ 0

theorem opp_neg (u : Row) (h : Opp u) : Opp (-u) := by unfold Opp at *; simp; linarith

theorem carrier_K (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (u : Row) (i : Fin 37) (hi : isCarrier i = true) :
    K n t i u ≤ (n (t + 1) + 1) * hT n t (-u) + n (t + 1) * negPart u := by
  have hc : i ∈ univ.filter (fun i : Fin 37 => isCarrier i = true) := by simp [hi]
  rw [carriers] at hc
  have h1 := hn (t + 1)
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp only [K, carrier_data.1, gR, vR, ip, negPart]
    have hg : ¬ (0 ≤ ((-1 : Int) : ℝ) + ((-1 : Int) : ℝ) * n (t + 1)) := by push_cast; linarith
    rw [if_neg hg, abs_of_neg (by push_cast; linarith)]
    push_cast
    have := le_max_right (-u.1) (-u.2)
    nlinarith
  · simp only [K, carrier_data.2, gR, vR, ip, negPart]
    have hg : ¬ (0 ≤ ((-1 : Int) : ℝ) + ((-1 : Int) : ℝ) * n (t + 1)) := by push_cast; linarith
    rw [if_neg hg, abs_of_neg (by push_cast; linarith)]
    push_cast
    have := le_max_left (-u.1) (-u.2)
    nlinarith

/-- **VX-CHAIN**: h_t(u) ≤ B_t(u) for every direction with opposite signs -/
theorem chain_le (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t (u : Row), Opp u → hT n t u ≤ Bch n t u
  | 0, u, _ => le_rfl
  | t + 1, u, hu => by
    rw [hT_succ]
    apply sup'_le; intro i _
    by_cases hi : isCarrier i = true
    · have h1 := carrier_K n hn t u i hi
      have h2 := chain_le n hn t (-u) (opp_neg u hu)
      have h3 : 0 ≤ n (t + 1) + 1 := by linarith [hn (t + 1)]
      calc K n t i u ≤ (n (t + 1) + 1) * hT n t (-u) + n (t + 1) * negPart u := h1
        _ ≤ (n (t + 1) + 1) * Bch n t (-u) + n (t + 1) * negPart u := by nlinarith
        _ ≤ Bch n (t + 1) u := le_max_right _ _
    · have : K n t i u ≤ NC n t u := le_sup' (fun i => K n t i u) (by simp [Bool.not_eq_true] at hi; simp [hi])
      exact this.trans (le_max_left _ _)

/-- the value carried from the stop tier τ up to the tier s -/
noncomputable def Cst (n : ℕ → ℝ) (τ : ℕ) : ℕ → Row → ℝ
  | s, u => if s ≤ τ then (if τ = 0 then hT n 0 u else NC n (τ - 1) u) else
      (n s + 1) * Cst n τ (s - 1) (-u) + n s * negPart u
termination_by s => s
decreasing_by omega

theorem Cst_self (n : ℕ → ℝ) (τ : ℕ) (u : Row) :
    Cst n τ τ u = if τ = 0 then hT n 0 u else NC n (τ - 1) u := by
  rw [Cst]; simp

theorem Cst_succ (n : ℕ → ℝ) (τ s : ℕ) (h : τ ≤ s) (u : Row) :
    Cst n τ (s + 1) u = (n (s + 1) + 1) * Cst n τ s (-u) + n (s + 1) * negPart u := by
  rw [Cst]; simp [show ¬ (s + 1 ≤ τ) by omega]

/-- **unfolding**: the chain bound is attained at some stop tier -/
theorem chain_stop (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t (u : Row), ∃ τ ≤ t, Bch n t u ≤ Cst n τ t u
  | 0, u => ⟨0, le_rfl, by rw [Cst_self]; simp [Bch]⟩
  | t + 1, u => by
    by_cases hm : NC n t u ≤ (n (t + 1) + 1) * Bch n t (-u) + n (t + 1) * negPart u
    · obtain ⟨τ, hτ, hb⟩ := chain_stop n hn t (-u)
      refine ⟨τ, by omega, ?_⟩
      rw [Bch, max_eq_right hm, Cst_succ n τ t hτ]
      have h3 : 0 ≤ n (t + 1) + 1 := by linarith [hn (t + 1)]
      nlinarith
    · refine ⟨t + 1, le_rfl, ?_⟩
      rw [Bch, max_eq_left (le_of_lt (not_le.1 hm)), Cst_self]; simp

end EL.Chain
