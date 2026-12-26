/-
  **Theorem 5 of the paper** (the n-site cycle, n ≥ 2): the safe loading is exactly 1/(n - 1).  The safe side is the case of one tier of
  Theorem 7.  Also: the hypotheses of the safe sides are satisfiable (`exists_state`).
-/
import EnzymeLoadingLean.Forest
import EnzymeLoadingLean.SafeSide

set_option Elab.async false

namespace EL.Gen
open Finset EL.Network

/-- **Theorem 5 of the paper** -/
theorem Theorem5 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (h2 : 2 ≤ n 0) : (netKP 1 one_pos n hn).Exact ((n 0 : ℝ) - 1) := by
  have h2' : (2 : ℝ) ≤ n 0 := by exact_mod_cast h2
  have nd : ∀ u k t, ¬ (netKP 1 one_pos n hn).Drives u k t := by
    rintro u k t ⟨i, hi⟩
    rcases (mem_act _ _ _).1 hi with ⟨e, _, h⟩ | ⟨h, _⟩
    · cases h
    · omega
  have hsize : ∀ t : Fin 1, (((netKP 1 one_pos n hn).n t : ℕ) : ℝ) - 1 ≤ (n 0 : ℝ) - 1 := fun t => by
    have : t = 0 := Subsingleton.elim _ _
    subst this; exact le_rfl
  have hF : (netKP 1 one_pos n hn).Forest := ⟨fun u k => nd u k u, fun S hS => ⟨hS.choose, hS.choose_spec, fun l _ h => absurd h (nd _ _ _)⟩⟩
  refine exact_of _ (by linarith) (Theorem7 _ (by linarith) hsize hF (fun e t t' _ _ _ _ => Subsingleton.elim t t')) (fun W hW hlt => ?_)
  -- z_K = 1, z_P = -1 and forms from c to -c with ω < c < n
  obtain ⟨c, c1, c2⟩ := exists_between (show W + 1 < n 0 by linarith)
  refine path_unsafe one_pos W (fun e => if e = 0 then 1 else -1) (fun _ => c) (fun _ => -c) (fun _ _ => False) (fun t ht u w huw hE _ => ?_) (fun cE cT H => ?_)
  · obtain rfl : t = 0 := by omega
    have a := hE 0 (by simp [extKP]); have b := hE 1 (by simp [extKP])
    simp only [ite_true, one_ne_zero, ite_false] at a b
    exact width_of _ 1 (-1) u w _ (by linarith) a b (by linarith) (by linarith)
  · have T0 : cT 0 := H.m 0 one_pos (by nlinarith)
    refine ⟨fun e => ?_, fun t ht => by obtain rfl : t = 0 := by omega
                                        exact T0⟩
    fin_cases e
    · exact H.s 0 one_pos 0 (by simp [extKP]) (by simp) T0 (Or.inr (by simp; linarith))
    · exact H.s 0 one_pos 1 (by simp [extKP]) (by simp) T0 (Or.inl (by simp; linarith))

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

/-- a cascade of any length in which every tier has its own phosphatase (0: the kinase of tier 0, t + 1: the phosphatase of tier t):
safe at loading 1/W for W > 0, W ≥ n_t - 1 -/
theorem cascade_own (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : 0 < W) (h : ∀ t < T, (n t : ℝ) - 1 ≤ W) :
    (path (ε := Fin (T + 1)) T n (fun t => univ.filter (fun e => e.1 = t + 1 ∨ (t = 0 ∧ e.1 = 0))) hn ⟨0, mem_filter.2 ⟨mem_univ _, Or.inr ⟨rfl, rfl⟩⟩⟩
      (fun e => ⟨e.1 - 1, by omega, mem_filter.2 ⟨mem_univ _, by omega⟩⟩)).Safe (1 / W) := by
  refine Theorem7 W hW (fun t => h t.1 t.2) (path_forest _ _ _ _ _ _) (fun e t t' i i' h1 h2 => ?_)
  rcases (mem_act _ _ _).1 h1 with ⟨e1, a1, b1⟩ | ⟨_, b1⟩ <;> rcases (mem_act _ _ _).1 h2 with ⟨e2, a2, b2⟩ | ⟨_, b2⟩
  · injection b1 with b1; injection b2 with b2; subst b1; subst b2
    have a1 := (mem_filter.1 a1).2; have a2 := (mem_filter.1 a2).2; exact Fin.ext (by omega)
  · cases b2
  · cases b1
  · cases b1
end EL.Gen
