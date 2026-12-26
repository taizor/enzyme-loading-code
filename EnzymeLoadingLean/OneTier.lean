/-
  **Theorem 5 of the paper** (the n-site cycle, n ≥ 2): the safe loading is exactly 1/(n - 1).  It is the case of one module of
  one tier.  Also: the hypotheses of the safe sides are satisfiable (`exists_state`).
-/
import EnzymeLoadingLean.Forest
import EnzymeLoadingLean.SafeSide

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

/-- **Theorem 5 of the paper** -/
theorem Theorem5 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h2 : 2 ≤ n 0) : (netKP 1 one_pos n hn).Exact ((n 0 : ℝ) - 1) := by
  have h2' : (2 : ℝ) ≤ n 0 := by exact_mod_cast h2
  have u : (univ : Finset (Fin 1)) = {0} := rfl
  have hc : (netKP 1 one_pos n hn).Cert ((n 0 : ℝ) - 1) univ := u ▸ tier_cert _ (by linarith) 0 (fun i k h => by rw [act1] at h; simp at h) le_rfl
  refine (exact_of_cert _ (by linarith) hc).2 (fun C hC h => ?_) (.tier 0 (.inl 0) (.inl 1) (act1 n hn 0) (by simp [Arch.lw]) (by simp [Arch.lw]) (by simp [Arch.lw]) rfl)
  have e0 := h 0 ⟨0, hn 0⟩ (.inl 0) (by rw [act1]; simp); have e1 := h 0 ⟨0, hn 0⟩ (.inl 1) (by rw [act1]; simp)
  have all : ∀ l, C l ↔ C (.inr 0) := by
    rintro (e | t)
    · fin_cases e; exacts [e0.symm, e1.symm]
    · rw [Subsingleton.elim t 0]
  obtain ⟨l, hl⟩ := hC
  exact fun l' => (all l').2 ((all l).1 hl)

/-- positive steady states with every loading at most 1/W exist in every network of this kind, for every W > 0 -/
theorem exists_state {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (W : ℝ) (hW : 0 < W) :
    ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ A.LoadLE x (1 / W) := by
  obtain ⟨x, hx⟩ := Om_nonempty A W hW
  have hp : ∀ r, 0 < ∏ s, x s ^ A.net.reactant r s := fun r => Finset.prod_pos (fun s _ => pow_pos (hx.1 s) _)
  refine ⟨fun r => 1 / ∏ s, x s ^ A.net.reactant r s, x, ⟨fun r => one_div_pos.2 (hp r), hx.1, fun s => ?_⟩, fun f => ?_⟩
  · have e : ∀ r, A.net.rate (fun r => 1 / ∏ s, x s ^ A.net.reactant r s) x r = 1 := fun r => div_mul_cancel₀ _ (hp r).ne'
    simp only [e]
    exact bal_of (fun _ => 1) (fun _ => 0) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ => by simp) s
  · unfold loading Arch.cat
    rw [Finset.sum_image (fun a _ b _ h => by injection h), div_le_div_iff₀ (hx.1 _) hW]
    linarith [hx.2 f]
end EL.Gen

namespace EL.Gen
open Finset EL.Network

/-- a path is a forest -/
theorem path_forest {ε : Type} [Fintype ε] [DecidableEq ε] (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (hn : ∀ t, 1 ≤ n t) (h0 : (ext 0).Nonempty)
    (hext : ∀ e, ∃ t < T, e ∈ ext t) : (path T n ext hn h0 hext).Forest := by
  have dr : ∀ l : (path T n ext hn h0 hext).Link, (path T n ext hn h0 hext).IsLink l → l.1.1.1 + 1 = l.2.1 ∧ l.1 = ⟨l.1.1, Fin.last _⟩ := by
    rintro ⟨⟨u, k⟩, t⟩ ⟨i, hi⟩
    rcases (mem_act _ _ _).1 hi with ⟨e, _, h⟩ | ⟨h, h'⟩
    · cases h
    · have h1 := Sum.inr.inj h'
      have h2 : u.1 = t.1 - 1 := congrArg (fun p => p.1.1) h1
      have h3 : k.1 = n (t.1 - 1) := congrArg (fun p => p.2.1) h1
      have h4 : 0 < t.1 := h
      refine ⟨by show u.1 + 1 = t.1; omega, ?_⟩
      have : k = Fin.last _ := Fin.ext (by rw [h3, ← h2]; rfl)
      simp only [this]
  refine ⟨fun u k h => by have := (dr (⟨u, k⟩, u) h).1; simp only at this; omega, fun S hS => ⟨S.min' hS, S.min'_mem hS, ?_⟩⟩
  have key : ∀ l : (path T n ext hn h0 hext).Link, (path T n ext hn h0 hext).IsLink l → l.1.1 ∈ S → (l.1.1 = S.min' hS ∨ l.2 = S.min' hS) → l.1.1 = S.min' hS := by
    intro l h1 h2 h3
    rcases h3 with h3 | h3
    · exact h3
    · have h4 := S.min'_le _ h2; have h5 := (dr l h1).1
      rw [← h3, Fin.le_def] at h4; omega
  rintro ⟨⟨u, k⟩, t⟩ ⟨⟨u', k'⟩, t'⟩ h1 h2 a1 _ b1 _ c1 c2
  have e1 := key _ h1 a1 c1; have e2 := key _ h2 b1 c2
  obtain ⟨p1, p2⟩ := dr _ h1; obtain ⟨q1, q2⟩ := dr _ h2
  simp only at e1 e2 p1 p2 q1 q2
  have e3 : u = u' := e1.trans e2.symm
  subst e3
  have e4 : t = t' := Fin.ext (by omega)
  rw [p2, q2, e4]

/-- a path is feed-forward -/
theorem path_forward {ε : Type} [Fintype ε] [DecidableEq ε] (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (hn : ∀ t, 1 ≤ n t) (h0 : (ext 0).Nonempty)
    (hext : ∀ e, ∃ t < T, e ∈ ext t) : (path T n ext hn h0 hext).Feedforward := by
  refine ⟨fun t => t.1, fun u k t ⟨i, hi⟩ => ?_⟩
  rcases (mem_act _ _ _).1 hi with ⟨e, _, h⟩ | ⟨h, h'⟩
  · cases h
  · have h2 : u.1 = t.1 - 1 := congrArg (fun p => p.1.1) (Sum.inr.inj h')
    have h : 0 < t.1 := h
    show u.1 < t.1; omega
end EL.Gen
