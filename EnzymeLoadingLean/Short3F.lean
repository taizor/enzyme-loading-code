/-
  Phase 24: the forms of the three-tier path, the Kronecker test at a point, and the zero triples.
-/
import EnzymeLoadingLean.Short3

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

/-! ## the forms of a three-tier path -/

theorem beta3_1 (n : ℕ → ℝ) : beta n 2 1 = n 1 * (n 0 * (n 2 + 2) + 2 * (n 2 + 1)) := by
  simp [beta, c, d, M, P, Pi, prI]

theorem delta3_0 (n : ℕ → ℝ) : delta n 2 0 = (2 * n 0 + 1) * (n 1 + 1) - 1 := by
  simp [delta, M, Pi, prI]

theorem delta3_1 (n : ℕ → ℝ) : delta n 2 1 = 2 * n 1 * (n 0 + 1) := by
  simp [delta, M, Pi, prI]

theorem betaL3 (n : ℕ → ℝ) : betaLast n 2 = n 0 * ((n 1 + 1) * (n 2 + 1)) + n 2 * (2 * n 1 + 1) := by
  simp [betaLast, eL, P, prI, Finset.prod_Ico_succ_top, Finset.sum_filter, Finset.sum_range_succ]

theorem deltaL3 (n : ℕ → ℝ) : deltaLast n 2 = (n 1 + 1) * n 0 := by
  simp [deltaLast, gL, prI, Finset.sum_filter, Finset.sum_range_succ]

/-- the three forms of a three-tier path are below its threshold -/
theorem forms3_le (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n 3 ≤ W) :
    (beta n 2 0 ≤ W + 1 ∧ 0 ≤ Q (beta n 2 0) (delta n 2 0) W) ∧
    (beta n 2 1 ≤ W + 1 ∧ 0 ≤ Q (beta n 2 1) (delta n 2 1) W) ∧
    (betaLast n 2 ≤ W + 1 ∧ 0 ≤ Q (betaLast n 2) (deltaLast n 2) W) := by
  have hW' : WstarOdd n 2 ≤ W := by
    unfold WstarT at hW; rw [if_pos (by decide)] at hW; simpa using hW
  have hle := le_WstarL (betaLast n 2, deltaLast n 2) ((Finset.range 2).toList.map (fun i => (beta n 2 i, delta n 2 i)))
  have h0 := le_trans (hle (beta n 2 0, delta n 2 0) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, by simp, rfl⟩))) hW'
  have h1 := le_trans (hle (beta n 2 1, delta n 2 1) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, by simp, rfl⟩))) hW'
  have hL := le_trans (hle (betaLast n 2, deltaLast n 2) List.mem_cons_self) hW'
  exact ⟨⟨z_ge_beta_of_ge _ _ W (delta_le_beta n 2 hn 0 (by norm_num)) h0, Q_nonneg_of_ge _ _ W h0⟩,
    ⟨z_ge_beta_of_ge _ _ W (delta_le_beta n 2 hn 1 (by norm_num)) h1, Q_nonneg_of_ge _ _ W h1⟩,
    ⟨z_ge_beta_of_ge _ _ W (deltaLast_le_betaLast n 2 hn le_rfl) hL, Q_nonneg_of_ge _ _ W hL⟩⟩

/-! ## the Kronecker test at the sizes of a path -/

theorem eval_lin (B : Poly) (hB : linB B = true) (x y : Nat → ℝ) (hxy : ∀ i < 3, x i = y i) :
    Poly.eval x B = Poly.eval y B := by
  induction B with
  | nil => simp [Poly.eval]
  | cons t B ih =>
    simp only [linB, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨c, e⟩ := t
    simp only [Poly.eval]
    rw [ih hB.2]
    have hl : e.length ≤ 3 := hB.1.1
    have h3 : e.getD 3 0 = 0 := List.getD_eq_default e 0 (by simpa using hl)
    rw [monoEval4 x e (by omega), monoEval4 y e (by omega), hxy 0 (by norm_num), hxy 1 (by norm_num),
      hxy 2 (by norm_num), h3]
    simp

def WXof (B : Poly) : Int := evalZ (Xk 10 64) B + Xk 10 64 3

/-- **the Kronecker test of an expression at real sizes** n_t ≥ 1 and W ≥ B(n − 1) -/
theorem kron_at (B : Poly) (hB : linB B = true) (e : KE) (hdg : dg e < 10) (hH : nA (imgB B) e < 2 ^ 63)
    (hchk : kronOK 10 64 (evZ (ptK (WXof B)) e) = true) (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ)
    (hW : Poly.eval (fun i => n i - 1) B ≤ W) : 0 ≤ evR (fun t => xs (n (t % 3)) W) e := by
  set Bv := Poly.eval (fun i => n i - 1) B
  set x : Nat → ℝ := fun i => if i = 3 then W - Bv else n i - 1
  have hx : ∀ i, 0 ≤ x i := by
    intro i; simp only [x]; split_ifs
    · linarith
    · linarith [hn i]
  have hxB : Poly.eval x B = Bv := eval_lin B hB x _ (fun i hi => by simp [x]; omega)
  have h := tree_cn (imgB B) (imgB_deg B hB) 10 64 (by norm_num) e hdg hH
    (by rw [show (fun t j => evalZ (Xk 10 64) ((imgB B t).getD j Kron.one)) = ptK (WXof B)
      from funext (fun t => imgB_evalZ B t)]; exact hchk) x hx
  have hf : (fun t j => Poly.eval x ((imgB B t).getD j Kron.one)) = (fun t => xs (n (t % 3)) W) := by
    funext t; rw [imgB_eval, hxB]
    have : x (t % 3) = n (t % 3) - 1 := by
      simp only [x]; rw [if_neg (by have := Nat.mod_lt t (show 0 < 3 by norm_num); omega)]
    rw [this, show x 3 = W - Bv by simp [x]]; congr 1 <;> ring
  rwa [hf] at h

theorem evR_tree3_xs (n : ℕ → ℝ) (W : ℝ) (s : List Poly) (m : List (List Poly)) (r : List Poly) :
    evR (fun t => xs (n (t % 3)) W) (tree3 s m r) =
    (List.zipWith (fun mj rj => (List.zipWith (fun sk mkj => Poly.eval (xs (n 0) W) sk * Poly.eval (xs (n 1) W) mkj)
      s mj).sum * Poly.eval (xs (n 2) W) rj) m r).sum := by
  rw [evR_tree3]

/-! ## triples whose shifts do not match give 0 -/

theorem mat_ne_shift (t : Nat) (ht : t < 3) (L : Ent) (hL : L ∈ dbOf t) (n W : ℝ) (x y : Fin 20)
    (h : mat L n W x y ≠ 0) : (levN y.val : ℤ) = levN x.val + shOf L := by
  obtain ⟨e, he, h1, h2⟩ := key_of_ne L n W x y h
  rw [← h1, ← h2]; exact entry_shift t ht L hL e he

theorem gens_lt (t : Nat) (ht : t < 3) : ∀ g ∈ gensOf t, g < cntOf t := by
  intro g hg
  rw [countOf_eq t ht]
  have h : (gensOf t).all (fun g => decide (g < countOf t)) = true := by interval_cases t <;> decide +kernel
  simpa using List.all_eq_true.1 h g hg

theorem gen3_zero (t0 : Nat) (ht0 : t0 < 3) (g0 g1 g2 l1 l2 : Nat) (st : Fin 20)
    (hg0 : g0 ∈ gensOf t0) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2) (n0 n1 n2 W : ℝ)
    (hs : shOf (letterOf t0 g0) ≠ (l1 : ℤ) - levN st.val ∨ shOf (letterOf 1 g1) ≠ (l2 : ℤ) - l1 ∨
      shOf (letterOf 2 g2) ≠ 3 - (l2 : ℤ)) :
    (mat (letterOf t0 g0) n0 W * Pr l1 * mat (letterOf 1 g1) n1 W * Pr l2 * mat (letterOf 2 g2) n2 W) st 19 = 0 := by
  have hm0 := letterOf_mem t0 ht0 g0 (gens_lt t0 ht0 g0 hg0)
  have hm1 := letterOf_mem 1 (by norm_num) g1 (gens_lt 1 (by norm_num) g1 hg1)
  have hm2 := letterOf_mem 2 (by norm_num) g2 (gens_lt 2 (by norm_num) g2 hg2)
  rw [proj_entry]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  split_ifs with hj
  · rw [proj_entry, Finset.sum_mul]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    split_ifs with hk
    · by_contra hne
      have a0 : mat (letterOf t0 g0) n0 W st k ≠ 0 := fun h => hne (by rw [h]; ring)
      have a1 : mat (letterOf 1 g1) n1 W k j ≠ 0 := fun h => hne (by rw [h]; ring)
      have a2 : mat (letterOf 2 g2) n2 W j 19 ≠ 0 := fun h => hne (by rw [h]; ring)
      have e0 := mat_ne_shift t0 ht0 _ hm0 n0 W st k a0
      have e1 := mat_ne_shift 1 (by norm_num) _ hm1 n1 W k j a1
      have e2 := mat_ne_shift 2 (by norm_num) _ hm2 n2 W j 19 a2
      have l19 : levN (19 : Fin 20).val = 3 := by decide
      rw [hk] at e0 e1; rw [hj] at e1 e2; rw [l19] at e2
      rcases hs with h | h | h <;> apply h <;> push_cast at e0 e1 e2 ⊢ <;> linarith
    · simp
  · simp

end EL.Short
