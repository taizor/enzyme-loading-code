/-
  Phase 31: **Proposition S92** (the dead words of the coupled tails) and the class that rises at L - 2 in full.

  For a dead prefix (f = 1, K and P parts zero) the value of a word is its U term t₁ + y·(t₂, t₃) (the K and P terms
  are ≥ 0 by S91_KP).  The dead condition `DeadP` (≥ 0 against every dead prefix) is linear in the U part, so it is
  kept by nonnegative combinations, and it follows from (C1).
  * Extreme U parts (`ext_dead`): by the dead bound (S92Dead) -u·y ≤ A M with A = Am τ m for a stop tier τ ≤ m, and
    with B = Bp τ m ≥ 0, the rule form of Theorem 25 at τ gives (`Q_link`, W ≥ W*)
        Q = z² - b x - (b + 1)((a + 1)(A x + B z) + a z) ≥ 0,
    and the identity s_f - A M = Q + A((a + 1)(b + 1) x - M) + (s_f - z² + b x + (b + 1) a z) + (a + 1)(b + 1) B z
    (`ext_alg`) closes the case: τ enters only through A and B (the route of the paper, Proposition 109).
  * The other coupled U parts lie in a U triangle of {42 base vectors (C1), the extremes, e_f} (S92Check).
-/
import EnzymeLoadingLean.S92Check
import EnzymeLoadingLean.S92Dead
import EnzymeLoadingLean.S91Alive

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.S91 EL.PrefixKP EL.Path EL.S82 EL.S91U EL.KPStep

theorem posA_sound (e : KE) (h : posA e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 < evR (yv a b c W) e := by
  simp only [posA, boundA, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_posV img himg SA wA (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

/-- the dead condition of a U part at the cut m -/
def DeadP (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (v0 v1 v2 : ℝ) : Prop :=
  ∀ F ∈ TierDB.firstL, ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → ws.length = m →
    pre n W F ws 1 = 1 → pre n W F ws 4 = 0 → pre n W F ws 7 = 0 →
      0 ≤ v0 + pre n W F ws 2 * v1 + pre n W F ws 3 * v2

theorem DeadP_of_C1p (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (m : ℕ) (hnW : ∀ s ≤ m, n s ≤ W) (v0 v1 v2 : ℝ)
    (h : C1p n W m v0 v1 v2) : DeadP n W m v0 v1 v2 := by
  intro F hF ws hws hlen hf _ _
  have hinv := prefix_inv n hn W (2 * PiT n ws.length - 2) 1 le_rfl F hF ws hws
    (fun s hs => by have := PiT_mono n hn s ws.length hs; linarith)
    (fun s hs => by have := hnW s (by omega); linarith)
  rcases hinv.1 with ⟨-, -, -, e4⟩ | ⟨e1, -, -⟩
  · rw [hlen] at e4; exact h _ e4
  · rw [hf] at e1; norm_num at e1

/-- the algebraic identity of Proposition 109 -/
theorem ext_alg (a b c W A B sf Mb : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 1 ≤ a) (hb : 1 ≤ b) (hW : 0 ≤ W + 1)
    (hQ : 0 ≤ (W + 1) ^ 2 - b * ((c + 1) * (W + 2) - 1) -
      (b + 1) * ((a + 1) * (A * ((c + 1) * (W + 2) - 1) + B * (W + 1)) + a * (W + 1)))
    (hE1 : Mb ≤ (a + 1) * (b + 1) * ((c + 1) * (W + 2) - 1))
    (hE2 : 0 ≤ sf + (-((W + 1) * (W + 1)) + b * ((c + 1) * (W + 2) - 1) + (b + 1) * a * (W + 1))) :
    0 ≤ sf - A * Mb := by
  have h1 := mul_nonneg hA (sub_nonneg.2 hE1)
  have h2 : 0 ≤ (a + 1) * (b + 1) * B * (W + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB) hW
  nlinarith

theorem Qtau_nonneg (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ : ℕ) (hτ : τ ≤ m) :
    0 ≤ Q (beta n (m + 3) τ) (delta n (m + 3) τ) W := by
  apply Q_nonneg_of_ge
  refine le_trans ?_ hW
  unfold WstarT; rw [show m + 4 - 1 = m + 3 by omega]
  split_ifs
  · exact EL.H1.le_WstarOdd_rule n (m + 3) τ (by omega)
  · exact EL.H1.le_WstarEven_rule n (m + 3) τ (by omega)

/-- **an extreme coupled U part satisfies the dead condition** -/
theorem ext_dead (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (q : Nat × Nat × Nat) (hq : extOK1 q = true) :
    DeadP n W m (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (utT q.1 (q.2.1 / 33) (q.2.1 % 33) 0))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (utT q.1 (q.2.1 / 33) (q.2.1 % 33) 1))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (utT q.1 (q.2.1 / 33) (q.2.1 % 33) 2)) := by
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  have hKa : 6 ≤ Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) := by
    unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ n (m + 3) + 2) (by norm_num) (by linarith)]
  have hWP : 2 * PiT n m - 3 ≤ W := by
    have e1 : 6 * PiT n m ≤ Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) * PiT n m :=
      mul_le_mul_of_nonneg_right hKa (by linarith)
    have e2 : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (by linarith) (by linarith)
    have e3 : Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) * PiT n m + n (m + 2) * n (m + 3) ≤ W + 1 := by
      unfold Ka; linarith
    linarith
  simp only [extOK1, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hbig, c1⟩, c2⟩, c3⟩, c4⟩ := hq
  set a := n (m + 1)
  set b := n (m + 2)
  set c := n (m + 3)
  set y := yv a b c W
  set r := q.1
  set s := q.2.1 / 33
  set e := q.2.1 % 33
  have E1 := chkA_sound _ c1 a b c W hD
  have E2 := chkA_sound _ c2 a b c W hD
  have E3 := chkA_sound _ c3 a b c W hD
  have E4 := chkA_sound _ c4 a b c W hD
  simp only [evR, negE, yv3, ev_cP] at E1 E2 E3 E4
  have hkx : Poly.eval (v3 a b c W) kxP = (a + 1) * (b + 1) * ((c + 1) * (W + 2) - 1) := by
    simp only [kxP, xP, eval_mulF, Poly.eval_append, ev_cP, ya, yb, yc, yW, Poly.eval, monoEval, v3]
    simp only [↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff]; push_cast; ring
  have hr2 : Poly.eval (v3 a b c W) r2P = -((W + 1) * (W + 1)) + b * ((c + 1) * (W + 2) - 1) + (b + 1) * a * (W + 1) := by
    simp only [r2P, zP, xP, eval_mulF, Poly.eval_append, eval_scaleT, ev_cP, ya, yb, yc, yW, Poly.eval, monoEval, v3]
    simp only [↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff]; push_cast; ring
  rw [hkx] at E1; rw [hr2] at E2
  push_cast at E1 E2 E3
  intro F hF ws hws hlen hf h7' h7
  subst hlen
  -- the two components, the larger one at q.2.2
  set u1 := evR y (utT r s e 1)
  set u2 := evR y (utT r s e 2)
  have key : ∀ (ub us : ℝ), 0 ≤ us → us ≤ ub → max u1 u2 = ub → 0 ≤ u1 → 0 ≤ u2 →
      ub ≤ (a + 1) * (b + 1) * ((c + 1) * (W + 2) - 1) →
      0 ≤ evR y (utT r s e 0) + pre n W F ws 2 * u1 + pre n W F ws 3 * u2 := by
    intro ub us hus hub hmax hu1 hu2 hE1
    obtain ⟨τ, hτ, hdb⟩ := dead_bound n hn W F hF ws hws hWP u1 u2 hu1 hu2 hf h7' h7
    have hQ := Qtau_nonneg n ws.length W hW τ hτ
    rw [Q_link n τ ws.length hτ W] at hQ
    have hA : 0 ≤ Am n τ ws.length := by linarith [Am_ge n hn τ ws.length]
    have hal := ext_alg a b c W (Am n τ ws.length) (Bp n τ ws.length) (evR y (utT r s e 0)) ub hA
      (Bp_nonneg n hn τ ws.length) ha hb (by linarith) hQ hE1 (by linarith)
    rw [hmax] at hdb
    linarith
  rcases hbig with h | h
  · rw [h] at E1 E3 E4; simp only [show 3 - 1 = 2 from rfl] at E3 E4
    exact key u1 u2 E4 (by linarith) (max_eq_left (by linarith)) (by linarith) E4 (by linarith)
  · rw [h] at E1 E3 E4; simp only [show 3 - 2 = 1 from rfl] at E3 E4
    exact key u2 u1 E4 (by linarith) (max_eq_right (by linarith)) E4 (by linarith) (by linarith)

/-- every pool vector satisfies the dead condition -/
theorem pool_dead (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (p : Nat) :
    DeadP n W m (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (poolT p 0))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (poolT p 1))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (poolT p 2)) := by
  have hnW : ∀ s ≤ m, n s ≤ W := by
    obtain ⟨h1, -, -, -, -⟩ := S89_all n m hn W hW
    intro s hs
    have e1 := n_le_sig n hn s m hs
    have e2 := sig_le n hn m
    have e3 := PiT_pos n hn m
    have e4 : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (by linarith [hn (m + 2)]) (by linarith [hn (m + 3)])
    have e5 : 2 * PiT n m ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m := by
      have : 2 ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) := by
        nlinarith [hn (m + 1), hn (m + 2), hn (m + 3), mul_le_mul (hn (m + 2)) (by linarith [hn (m + 3)] :
          (3 : ℝ) ≤ n (m + 3) + 2) (by norm_num) (by linarith [hn (m + 2)])]
      nlinarith
    linarith
  by_cases h1 : p < 42
  · simp only [poolT, if_pos h1, evR_bvT]; exact DeadP_of_C1p n hn W m hnW _ _ _ (base_C1p n hn m W hW p)
  by_cases h2 : p < 42 + S92Data.extH.length
  · have hm : S92Data.extH.getD (p - 42) (0, 0, 0) ∈ S92Data.extH := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    simp only [poolT, if_neg h1, if_pos h2]
    exact ext_dead n hn m W hW _ (List.all_eq_true.1 ext_all _ hm)
  · simp only [poolT, if_neg h1, if_neg h2]
    intro F _ ws _ _ _ _ _
    simp only [evR, ev_cP, if_true, one_ne_zero, show (2 : ℕ) ≠ 0 by norm_num, if_false, Int.cast_one, Int.cast_zero,
      mul_zero, add_zero]
    norm_num

/-- the dead condition by a pool triangle -/
theorem memD_dead (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (v : Nat → KE)
    (t : Nat) (h : memD v t = true) :
    DeadP n W m (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (v 0))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (v 1))
      (evR (yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (v 2)) := by
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  simp only [memD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, c1⟩, c2⟩, c3⟩ := h
  have hT := List.all_eq_true.1 dtri_all t (List.mem_range.2 ht)
  simp only [dtriOK] at hT
  generalize dtriT t = q at c1 c2 c3 hT
  obtain ⟨i, j, k, o⟩ := q
  simp only at c1 c2 c3 hT
  set y := yv (n (m + 1)) (n (m + 2)) (n (m + 3)) W
  have hD0 := posA_sound _ hT _ _ _ W hD
  have n1 := chkA_sound _ c1 _ _ _ W hD
  have n2 := chkA_sound _ c2 _ _ _ W hD
  have n3 := chkA_sound _ c3 _ _ _ W hD
  simp only [evR_orE, evR_det3T] at hD0 n1 n2 n3
  intro F hF ws hws hlen hf h4' h7'
  have X1 := pool_dead n hn m W hW i F hF ws hws hlen hf h4' h7'
  have X2 := pool_dead n hn m W hW j F hF ws hws hlen hf h4' h7'
  have X3 := pool_dead n hn m W hW k F hF ws hws hlen hf h4' h7'
  have key := cramerL 1 (pre n W F ws 2) (pre n W F ws 3) (evR y (v 0)) (evR y (v 1)) (evR y (v 2))
    (evR y (poolT i 0)) (evR y (poolT i 1)) (evR y (poolT i 2)) (evR y (poolT j 0)) (evR y (poolT j 1))
    (evR y (poolT j 2)) (evR y (poolT k 0)) (evR y (poolT k 1)) (evR y (poolT k 2))
  simp only [one_mul] at key
  refine finish3 _ _ _ _ _ _ _ _ key X1 X2 X3 ?_
  cases o
  · right; simp at hD0 n1 n2 n3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 n1 n2 n3; exact ⟨hD0, n1, n2, n3⟩

/-- **Proposition S92**: for T = m + 4 ≥ 4 and W ≥ W*, the value of a word whose tail is one of the 48 coupled tails
and whose prefix is dead (π₁ ≠ 0, π₄ = π₇ = 0) is ≥ 0 -/
theorem S92_dead (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) (hcp : coupled r s e)
    (h4 : pre n W F ws 4 = 0) (h7 : pre n W F ws 7 = 0) :
    0 ≤ classVal2 n W F ws r s e := by
  obtain ⟨hK, hPt⟩ := S91_KP n hn m W hW F hF ws hws hlen r s e hr hs he
  -- the U part of the tail satisfies the dead condition
  have hdead : DeadP n W m (tailR r s e 1 (n (m + 1)) (n (m + 2)) (n (m + 3)) W)
      (tailR r s e 2 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) (tailR r s e 3 (n (m + 1)) (n (m + 2)) (n (m + 3)) W) := by
    have hc := List.all_eq_true.1 (List.all_eq_true.1 dead_cover r (List.mem_range.2 hr)) _ hcp
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hc
    have hs33 : (33 * s + e) / 33 = s := by omega
    have he33 : (33 * s + e) % 33 = e := by omega
    rcases hc with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
    · have := ext_dead n hn m W hW q (List.all_eq_true.1 ext_all q hq)
      rw [h1, h2, hs33, he33] at this
      simpa only [evR_utT, show 1 + 0 = 1 from rfl, show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl] using this
    · have hco := List.all_eq_true.1 cone_all q hq
      simp only [coneOK1] at hco
      have := memD_dead n hn m W hW _ _ hco
      rw [h1, h2, hs33, he33] at this
      simpa only [evR_utT, show 1 + 0 = 1 from rfl, show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl] using this
  obtain ⟨-, -, -, -, h6⟩ := S89_all n m hn W hW
  have hP := PiT_pos n hn m
  have hWP : 2 * PiT n m - 3 ≤ W := by linarith
  subst hlen
  rw [classVal2_split]
  rcases S82_U n hn W F hF ws hws hWP (fun x => tailR r s e x (n (ws.length + 1)) (n (ws.length + 2))
      (n (ws.length + 3)) W) with ⟨f1, -, -, -, hU⟩ | ⟨-, hU⟩
  · have := hdead F hF ws hws rfl f1 h4 h7
    rw [hU]; linarith
  · rw [hU]; linarith

/-- **the class that rises at L - 2, in full** (Propositions S91 and S92): for T = m + 4 ≥ 4 and W ≥ W*, the value of
every word of the class (every rise r, single letter s, last generator e, against every single-variable prefix) is
≥ 0 -/
theorem S91_class_complete (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) :
    0 ≤ classVal2 n W F ws r s e := by
  by_cases hd : coupled r s e ∧ pre n W F ws 1 ≠ 0 ∧ pre n W F ws 4 = 0 ∧ pre n W F ws 7 = 0
  · exact S92_dead n hn m W hW F hF ws hws hlen r s e hr hs he hd.1 hd.2.2.1 hd.2.2.2
  · exact S91_class_alive n hn m W hW F hF ws hws hlen r s e hr hs he hd

end EL.S92
