/-
  Phase 24: the short paths by the Kronecker test (generic part).

  A three-tier generator word through levels l₁, l₂ at the cuts has the value Σ_j (Σ_k F(s,k) M(k,j)) E(j, final),
  an expression `tree3` of tier factors.  With n_t = 1 + a_t and W = B + w (B a lower bound of the threshold, a
  multilinear polynomial in a_0, a_1, a_2) its substituted polynomial has exponents ≤ 9 and coefficient sum below
  2^63, so the Kronecker test with S = 10, w = 64 decides its coefficient signs (`tree3_nonneg`).
-/
import EnzymeLoadingLean.KronTree
import EnzymeLoadingLean.Short2C

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron

/-! ## the substitution images -/

/-- n = 1 + a_t, W = B + w (w = variable 3) -/
def imgB (B : Poly) (t : Nat) : List Poly := [onePlus (t % 3), B ++ [(1, [0, 0, 0, 1])]]

/-- the monomials of B have at most three variables and exponents ≤ 1 -/
def linB (B : Poly) : Bool := B.all (fun t => decide (t.2.length ≤ 3) && t.2.all (fun e => decide (e ≤ 1)))

theorem getD_le_of_all (e : Mono) (d : Nat) (h : e.all (fun a => decide (a ≤ d)) = true) (v : Nat) :
    e.getD v 0 ≤ d := by
  induction e generalizing v with
  | nil => simp
  | cons a e ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases v with
    | zero => simpa using h.1
    | succ v => simpa using ih h.2 v

theorem varMono_getD (t v : Nat) : (varMono t).getD v 0 ≤ 1 := by
  induction t generalizing v with
  | zero => cases v <;> simp [varMono]
  | succ t ih =>
    cases v with
    | zero => simp [varMono]
    | succ v => simp only [varMono, List.getD_cons_succ]; exact ih v

theorem varMono_length (t : Nat) : (varMono t).length = t + 1 := by
  induction t with
  | zero => simp [varMono]
  | succ t ih => simp [varMono, ih]

theorem imgB_deg (B : Poly) (hB : linB B = true) : ∀ t j, Deg 1 ((imgB B t).getD j Kron.one) := by
  intro t j
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · intro s hs
    simp only [imgB, List.getD_cons_zero, onePlus, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨by simp, fun v => by cases v <;> simp⟩
    · exact ⟨by rw [varMono_length]; have := Nat.mod_lt t (show 0 < 3 by norm_num); omega,
        fun v => varMono_getD _ v⟩
  · intro s hs
    simp only [imgB, List.getD_cons_succ, List.getD_cons_zero, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with h | rfl
    · have := List.all_eq_true.1 hB s h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨by omega, getD_le_of_all s.2 1 this.2⟩
    · exact ⟨by simp, fun v => by rcases v with _ | _ | _ | _ | v <;> simp⟩
  · rw [List.getD_eq_default _ _ (by simp [imgB]; omega)]
    exact deg_mono deg_one (by norm_num)

/-- the factors evaluate to the entries at n = 1 + x_t, W = B(x) + x_3 -/
theorem imgB_eval (B : Poly) (x : Nat → ℝ) (t : Nat) :
    (fun j => Poly.eval x ((imgB B t).getD j Kron.one)) = xs (1 + x (t % 3)) (Poly.eval x B + x 3) := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · simp [imgB, onePlus, Poly.eval, monoEval_varMono, xs, monoEval]
  · simp [imgB, Poly.eval_append, Poly.eval, monoEval, xs]
  · rw [List.getD_eq_default _ _ (by simp [imgB]; omega), eval_one]
    simp [xs, show j ≠ 0 by omega, show j ≠ 1 by omega]

/-- the Kronecker point of a factor -/
def ptK (WX : Int) (t : Nat) : Nat → Int := fun j => if j = 0 then 1 + Xk 10 64 (t % 3) else if j = 1 then WX else 1

theorem imgB_evalZ (B : Poly) (t : Nat) :
    (fun j => evalZ (Xk 10 64) ((imgB B t).getD j Kron.one)) = ptK (evalZ (Xk 10 64) B + Xk 10 64 3) t := by
  funext j
  have hc : ∀ p : Poly, ((evalZ (Xk 10 64) p : Int) : ℝ) = Poly.eval (fun v => ((Xk 10 64 v : Int) : ℝ)) p :=
    fun p => evalZ_cast _ p
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · have := hc (onePlus (t % 3))
    simp only [ptK, if_pos rfl, imgB, List.getD_cons_zero]
    have h2 : Poly.eval (fun v => ((Xk 10 64 v : Int) : ℝ)) (onePlus (t % 3)) = 1 + (Xk 10 64 (t % 3) : ℝ) := by
      simp [onePlus, Poly.eval, monoEval_varMono, monoEval]
    rw [h2] at this; exact_mod_cast this
  · have := hc (B ++ [(1, [0, 0, 0, 1])])
    simp only [ptK, show (1 : Nat) ≠ 0 by norm_num, if_false, if_pos rfl, imgB, List.getD_cons_succ,
      List.getD_cons_zero]
    rw [Poly.eval_append, ← hc B] at this
    have h2 : Poly.eval (fun v => ((Xk 10 64 v : Int) : ℝ)) [(1, [0, 0, 0, 1])] = (Xk 10 64 3 : ℝ) := by
      simp [Poly.eval, monoEval]
    rw [h2] at this; exact_mod_cast this
  · rw [List.getD_eq_default _ _ (by simp [imgB]; omega)]
    simp [ptK, show j ≠ 0 by omega, show j ≠ 1 by omega, Kron.one, evalZ, monoZ]

/-! ## sums over the states of a level -/

def levF (l : Nat) : List (Fin 20) := (List.finRange 20).filter (fun k => levN k.val == l)

theorem sum_filter_ite {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ) :
    (L.map (fun k => if p k = true then f k else 0)).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a = true <;> simp [List.filter_cons, h, ih]

theorem sum_lev (l : Nat) (f : Fin 20 → ℝ) :
    ∑ k : Fin 20, (if levN k.val = l then f k else 0) = ((levF l).map f).sum := by
  rw [Fin.sum_univ_def, levF, ← sum_filter_ite]
  congr 1; apply List.map_congr_left; intro k _; simp

/-! ## sums of expressions -/

def sumKE (l : List KE) : KE := l.foldr KE.add (KE.fac 0 [])

theorem evR_sumKE (y : Nat → Nat → ℝ) (l : List KE) : evR y (sumKE l) = (l.map (evR y)).sum := by
  induction l with
  | nil => simp [sumKE, evR, Poly.eval]
  | cons a l ih => simp only [sumKE, List.foldr_cons] at ih ⊢; simp [evR, ih]

theorem evZ_sumKE (y : Nat → Nat → Int) (l : List KE) : evZ y (sumKE l) = (l.map (evZ y)).sum := by
  induction l with
  | nil => simp [sumKE, evZ, evalZ]
  | cons a l ih => simp only [sumKE, List.foldr_cons] at ih ⊢; simp [evZ, ih]

theorem nA_sumKE (img : Nat → List Poly) (l : List KE) : nA img (sumKE l) = (l.map (nA img)).sum := by
  induction l with
  | nil => simp [sumKE, nA, absEvalN]
  | cons a l ih => simp only [sumKE, List.foldr_cons] at ih ⊢; simp [nA, ih]

theorem dg_sumKE_le (l : List KE) (d : Nat) (h : ∀ e ∈ l, dg e ≤ d) : dg (sumKE l) ≤ d := by
  induction l with
  | nil => simp [sumKE, dg, mdeg]
  | cons a l ih =>
    simp only [sumKE, List.foldr_cons] at ih ⊢
    exact max_le (h a List.mem_cons_self) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem sum_le_of_le (L : List Nat) (m : Nat) (h : ∀ a ∈ L, a ≤ m) : L.sum ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.length_cons]
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := h a List.mem_cons_self
    nlinarith

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} : ∀ {l1 : List α} {l2 : List β} {c : γ},
    c ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, c = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, c, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', rfl⟩ := mem_zipWith' h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', rfl⟩

/-! ## three tiers -/

/-- Σ_j (Σ_k s_k m_kj) r_j, with the columns m_j = (m_kj)_k -/
def tree3 (s : List Poly) (m : List (List Poly)) (r : List Poly) : KE :=
  sumKE (List.zipWith (fun mj rj => KE.mul (sumKE (List.zipWith (fun sk mkj => KE.mul (.fac 0 sk) (.fac 1 mkj)) s mj))
    (.fac 2 rj)) m r)

theorem evR_tree3 (y : Nat → Nat → ℝ) (s : List Poly) (m : List (List Poly)) (r : List Poly) :
    evR y (tree3 s m r) = (List.zipWith (fun mj rj => (List.zipWith (fun sk mkj => Poly.eval (y 0) sk *
      Poly.eval (y 1) mkj) s mj).sum * Poly.eval (y 2) rj) m r).sum := by
  unfold tree3; rw [evR_sumKE, List.map_zipWith]
  congr 2; funext mj rj
  simp only [evR]; rw [evR_sumKE, List.map_zipWith]; rfl

theorem evZ_tree3 (y : Nat → Nat → Int) (s : List Poly) (m : List (List Poly)) (r : List Poly) :
    evZ y (tree3 s m r) = (List.zipWith (· * ·) (m.map (fun mj => (List.zipWith (· * ·) (s.map (evalZ (y 0)))
      (mj.map (evalZ (y 1)))).sum)) (r.map (evalZ (y 2)))).sum := by
  unfold tree3; rw [evZ_sumKE, List.map_zipWith, List.zipWith_map]
  congr 2; funext mj rj
  simp only [evZ]; rw [evZ_sumKE, List.map_zipWith, List.zipWith_map]; rfl

theorem dg_tree3 (s : List Poly) (m : List (List Poly)) (r : List Poly) (d0 d1 d2 : Nat)
    (hs : ∀ p ∈ s, mdeg p ≤ d0) (hm : ∀ mj ∈ m, ∀ p ∈ mj, mdeg p ≤ d1) (hr : ∀ p ∈ r, mdeg p ≤ d2) :
    dg (tree3 s m r) ≤ d0 + d1 + d2 := by
  unfold tree3
  refine dg_sumKE_le _ _ (fun e he => ?_)
  obtain ⟨mj, hmj, rj, hrj, rfl⟩ := mem_zipWith' he
  simp only [dg]
  refine Nat.add_le_add (dg_sumKE_le _ _ (fun e' he' => ?_)) (hr rj hrj)
  obtain ⟨sk, hsk, mkj, hmkj, rfl⟩ := mem_zipWith' he'
  exact Nat.add_le_add (hs sk hsk) (hm mj hmj mkj hmkj)

theorem nA_tree3 (img : Nat → List Poly) (s : List Poly) (m : List (List Poly)) (r : List Poly) (A0 A1 A2 : Nat)
    (hs : ∀ p ∈ s, nA img (.fac 0 p) ≤ A0) (hm : ∀ mj ∈ m, ∀ p ∈ mj, nA img (.fac 1 p) ≤ A1)
    (hr : ∀ p ∈ r, nA img (.fac 2 p) ≤ A2) (hls : s.length ≤ 9) (hlr : r.length ≤ 9) :
    nA img (tree3 s m r) ≤ 9 * (9 * (A0 * A1) * A2) := by
  unfold tree3; rw [nA_sumKE]
  have hout : ∀ e ∈ (List.zipWith (fun mj rj => KE.mul (sumKE (List.zipWith (fun sk mkj => KE.mul (.fac 0 sk)
      (.fac 1 mkj)) s mj)) (.fac 2 rj)) m r), nA img e ≤ 9 * (A0 * A1) * A2 := by
    intro e he
    obtain ⟨mj, hmj, rj, hrj, rfl⟩ := mem_zipWith' he
    simp only [nA]; rw [nA_sumKE]
    refine Nat.mul_le_mul ?_ (hr rj hrj)
    refine le_trans (sum_le_of_le _ (A0 * A1) (fun a ha => ?_)) ?_
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 ha
      obtain ⟨sk, hsk, mkj, hmkj, rfl⟩ := mem_zipWith' he'
      simp only [nA]; exact Nat.mul_le_mul (hs sk hsk) (hm mj hmj mkj hmkj)
    · simp only [List.length_map, List.length_zipWith]
      exact Nat.mul_le_mul_right _ (le_trans (min_le_left _ _) hls)
  refine le_trans (sum_le_of_le _ (9 * (A0 * A1) * A2) (fun a ha => ?_)) ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hout e he
  · simp only [List.length_map, List.length_zipWith]
    exact Nat.mul_le_mul_right _ (le_trans (min_le_right _ _) hlr)

/-- **a three-tier expression is ≥ 0** at n_t = 1 + x_t, W = B(x) + x_3 if it passes the Kronecker test -/
theorem tree3_nonneg (B : Poly) (hB : linB B = true) (s : List Poly) (m : List (List Poly)) (r : List Poly)
    (hdg : dg (tree3 s m r) < 10) (hH : nA (imgB B) (tree3 s m r) < 2 ^ 63)
    (hchk : kronOK 10 64 (evZ (ptK (evalZ (Xk 10 64) B + Xk 10 64 3)) (tree3 s m r)) = true)
    (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ (List.zipWith (fun mj rj => (List.zipWith (fun sk mkj => Poly.eval (xs (1 + x 0) (Poly.eval x B + x 3)) sk *
      Poly.eval (xs (1 + x 1) (Poly.eval x B + x 3)) mkj) s mj).sum *
      Poly.eval (xs (1 + x 2) (Poly.eval x B + x 3)) rj) m r).sum := by
  have h := tree_cn (imgB B) (imgB_deg B hB) 10 64 (by norm_num) (tree3 s m r) hdg hH
    (by rw [show (fun t j => evalZ (Xk 10 64) ((imgB B t).getD j Kron.one)) = ptK (evalZ (Xk 10 64) B + Xk 10 64 3)
      from funext (fun t => imgB_evalZ B t)]; exact hchk) x hx
  rw [evR_tree3] at h
  simpa only [imgB_eval] using h

end EL.Short
