/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, soundness of the rise checks, part 2: **the invariant `Inv2` holds
  at the cut j** (`rise_inv`), with ρ = X_j / V, θ = X_j (Z_j + 2) / V and the chain error X_j (Z_j + 1) / V, V = W - X_j.
-/
import EnzymeLoadingLean.S135Rise
import EnzymeLoadingLean.S135RiseCheckT
import EnzymeLoadingLean.S135RiseCheckF

set_option Elab.async false

namespace EL.S135
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.S98 EL.S140 EL.Support EL.S64 EL.Path EL.PrefixKP EL.KPStep

/-! ### the chain letters -/

theorem CT_ev (k : Nat) (hk : k < 9) (a W y o : ℝ) :
    Poly.eval (xs a W) (ctG k 0) + y * Poly.eval (xs a W) (ctG k 1) + o * Poly.eval (xs a W) (ctG k 2) = (CL k a (W + 1) y o).1 ∧
    Poly.eval (xs a W) (ctG k 3) + y * Poly.eval (xs a W) (ctG k 4) + o * Poly.eval (xs a W) (ctG k 5) = (CL k a (W + 1) y o).2.1 ∧
    Poly.eval (xs a W) (ctG k 6) + y * Poly.eval (xs a W) (ctG k 7) + o * Poly.eval (xs a W) (ctG k 8) = (CL k a (W + 1) y o).2.2 := by
  interval_cases k <;>
    simp only [ctG, CT, CL, List.getD_cons_zero, List.getD_cons_succ, Poly.eval_append, eval_mulF, eval_pneg] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [tn, tz, tn1, tm1, t1, Poly.eval, monoEval, xs] <;> ring

/-- the U rows of a matched block -/
theorem tmpl_sound (own oth cL cp cy : Nat) (sy : Bool) (M : Ent) (k : Nat) (hk : k < 9)
    (h : tmpl own oth cL cp cy sy M k = true) (a W y o : ℝ) :
    ev M a W 1 cL + y * ev M a W own cL + o * ev M a W oth cL = (CL k a (W + 1) y o).1 ∧
    |ev M a W 1 cp + y * ev M a W own cp + o * ev M a W oth cp| = |(CL k a (W + 1) y o).2.1| ∧
    ev M a W 1 cy + y * ev M a W own cy + o * ev M a W oth cy = (if sy then -1 else 1) * (CL k a (W + 1) y o).2.2 := by
  obtain ⟨c1, c2, c3⟩ := CT_ev k hk a W y o
  simp only [tmpl, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨l1, y1⟩, ⟨l2, y2⟩, ⟨l3, y3⟩⟩, hp⟩ := h
  have S := fun p q (h : same p q = true) => same_sound (xs a W) p q h
  have l1 := S _ _ l1; have l2 := S _ _ l2; have l3 := S _ _ l3
  have y1 := S _ _ y1; have y2 := S _ _ y2; have y3 := S _ _ y3
  simp only [Nat.add_zero, Nat.reduceAdd] at y1 y2 y3 hp
  refine ⟨?_, ?_, ?_⟩
  · unfold ev; rw [l1, l2, l3, c1]
  · unfold ev
    rcases hp with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
    · rw [S _ _ p1, S _ _ p2, S _ _ p3, c2]
    · rw [S _ _ p1, S _ _ p2, S _ _ p3, eval_pneg, eval_pneg, eval_pneg, ← c2, ← abs_neg]; congr 1; ring
  · unfold ev
    cases sy
    · simp only [Bool.false_eq_true, ite_false] at y1 y2 y3 ⊢; rw [y1, y2, y3, one_mul, c3]
    · simp only [ite_true] at y1 y2 y3 ⊢; rw [y1, y2, y3, eval_pneg, eval_pneg, eval_pneg, ← c3]; ring

/-- the lead of a chain letter is ≥ W - X' for X' ≥ (n + 1) X -/
theorem CL_lead (k : Nat) (a X X' W y o : ℝ) (ha : 1 ≤ a) (hX : 0 ≤ X) (hX' : (a + 1) * X ≤ X') (o1 : -X ≤ o) (o2 : o ≤ X) :
    W - X' ≤ (CL k a (W + 1) y o).1 := by
  have q1 := mul_le_mul_of_nonneg_left o1 (by linarith : 0 ≤ a + 1)
  have q2 := mul_le_mul_of_nonneg_left o2 (by linarith : 0 ≤ a - 1)
  have q3 : 0 ≤ a * X := by positivity
  match k with
  | 0 => simp only [CL]; linarith
  | 1 => simp only [CL]; linarith
  | 2 => simp only [CL]; linarith
  | 3 => simp only [CL]; linarith
  | 4 => simp only [CL]; linarith
  | 5 => simp only [CL]; linarith
  | 6 => simp only [CL]; linarith
  | 7 => simp only [CL]; linarith
  | (k + 8) => simp only [CL]; linarith

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u)
include hn

/-- a dead prefix and a chain letter: the chains of the last stop tier τ go on -/
theorem dead_chain (t : ℕ) (W : ℝ) (hW : 4 * XT n (t + 1) ≤ W + 1) (τ : ℕ) (hτ : τ ≤ t) (y1 y2 : ℝ) (hI : InF n t (y1, y2))
    (hJ : DeadJ n t τ (y1, y2)) (k : Nat) (y o : ℝ) (hy : (y = y1 ∧ o = y2) ∨ (y = y2 ∧ o = y1)) :
    let v := CL k (n (t + 1)) (W + 1) y o
    v.2.2 ≤ Ap n τ (t + 1) * v.1 + XT n (t + 1) * (ZT n (t + 1) + 1) - |v.2.1| ∧
      -v.2.2 ≤ Am n τ (t + 1) * v.1 + XT n (t + 1) * (ZT n (t + 1) + 1) - |v.2.1| ∧ W - XT n (t + 1) ≤ v.1 := by
  intro v
  obtain ⟨j1, j2, j3, j4, j5⟩ := hJ
  simp only at j1 j2 j3 j4 j5
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := chain_prod n hn τ t hτ
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := inF_coord n hn t _ hI
  simp only at a1 a2 b1 b2
  have s1 := (inF_bounds n hn t _ hI 1 1 zero_le_one zero_le_one).2
  simp only [max_self, mul_one, one_mul] at s1
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := XZ_bounds n hn t
  have hZ1 : 1 ≤ ZT n t := by
    have := ZT_split n 0 t (by omega); rw [(XZ_init n).2.2] at this
    have := even0 n hn (0 + 1) (t + 1); have := prI_ge_one n (n0' n hn) (0 + 1) (t + 1)
    have : 1 ≤ n 0 * prI n (0 + 1) (t + 1) := by nlinarith [hn 0]
    linarith
  have hε := eps_bounds t
  have hx := hn (t + 1)
  have hXs := XT_next n t
  have hZs : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t + n (t + 1) * (1 - eps t) := by
    rw [ZT_succ]; unfold eps; rcases Nat.even_or_odd t with h | h
    · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h.add_one)]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), ite_eq_left h.add_one]; ring
  have hXX : (n (t + 1) + 1) * XT n t ≤ XT n (t + 1) := by
    rw [hXs]; linarith [mul_nonneg (by linarith : 0 ≤ n (t + 1)) hε.1]
  have d := abs_le.1 (by linarith : |y1 - y2| ≤ Dd n τ t - 1)
  have hyX : y ≤ XT n t - 1 + eps t := by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hA := Am_ge n hn τ t; have hB := Ap_ge n hn τ t
  have key := CL_step (n (t + 1)) (XT n t) (ZT n t) (W + 1) (Am n τ t) (Ap n τ t) (Dd n τ t - 1) y o
    (XT n (t + 1) * (ZT n (t + 1) + 1)) hx (by linarith) hZ1 (X_le3Z n hn t) (by linarith) hA hB c1 c2 c3 c4 c5
    (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
    (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
    (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
    (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
    (by
      rw [hXs, hZs]
      rcases Nat.even_or_odd t with h | h
      · have e1 : eps t = 1 := by simp [eps, h]
        rw [e1] at hyX ⊢
        exact Or.inl ⟨by linarith, c6 h, by ring⟩
      · have e1 : eps t = 0 := by simp [eps, Nat.not_even_iff_odd.2 h]
        rw [e1] at hyX ⊢
        exact Or.inr ⟨by linarith, by ring⟩) k
  rw [Am_succ n τ t hτ, Ap_succ n τ t hτ]
  exact ⟨key.1, key.2, CL_lead k _ (XT n t) _ W y o hx (by linarith) hXX
    (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) (by rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)⟩

/-! ### one block -/

/-- the block invariant at the cut j from the linear conditions -/
theorem blk_rise (m j : ℕ) (e : Bool) (a X Z W : ℝ) (hXj : Xj e a X = XT n j) (hZj : Zj e a Z = ZT n j) (hV : 0 < W - XT n j)
    (he : er e = 1 - eps j) (hsc : a * (X + er e) = sc n j) (hj : j ≤ m)
    (hgd : ∀ τ ≤ j, Good n m τ j (XT n j * (ZT n j + 1) / (W - XT n j))) (L p y q : ℝ) (hq : 0 ≤ q)
    (hG : ∀ κ ∈ gC e a X Z W, 0 ≤ dot κ (L, p, y, q))
    (hS : (∀ κ ∈ sC e a X Z W, 0 ≤ dot κ (L, p, y, q)) ∨ ∃ τ ≤ j, y ≤ Ap n τ j * L + XT n j * (ZT n j + 1) - |p| ∧
      -y ≤ Am n τ j * L + XT n j * (ZT n j + 1) - |p| ∧ W - XT n j ≤ L) :
    Blk n m j (XT n j * (ZT n j + 2) / (W - XT n j)) (XT n j / (W - XT n j)) L p y q := by
  simp only [gC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot, hXj, hZj, he] at hG
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG
  have hX := (XZ_bounds n hn j).2.2.2.2.2
  have hZ := (XZ_bounds n hn j).2.2.1
  have hL : 0 ≤ L := by linarith
  set V := W - XT n j with hVd
  set X' := XT n j; set Z' := ZT n j
  have hne : V ≠ 0 := hV.ne'
  -- a bound multiplied by V
  have up : ∀ A B : ℝ, V * A ≤ V * B → A ≤ B := fun A B h => le_of_mul_le_mul_left h hV
  have eρ : V * (X' / V * L) = X' * L := by field_simp
  have eθ : V * (X' * (Z' + 2) / V * L) = X' * (Z' + 2) * L := by field_simp
  have eη : V * (X' * (Z' + 1) / V * L) = X' * (Z' + 1) * L := by field_simp
  have hη : X' / V ≤ X' * (Z' + 1) / V := by
    apply div_le_div_of_nonneg_right _ hV.le; nlinarith
  refine ⟨hL, ?_, ⟨?_, ?_⟩, ?_⟩
  · apply up; rw [eρ]; rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · apply up
    rw [show V * ((X' - 1 + eps j) * L + (X' * (Z' + 2) / V * L - |p|)) = V * ((X' - 1 + eps j) * L) +
      V * (X' * (Z' + 2) / V * L) - V * |p| by ring, eθ]
    rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · apply up
    rw [show V * ((X' - eps j) * L + (X' * (Z' + 2) / V * L - |p|)) = V * ((X' - eps j) * L) +
      V * (X' * (Z' + 2) / V * L) - V * |p| by ring, eθ]
    rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · rcases hS with hS | ⟨τ, hτ, s1, s2, s3⟩
    · simp only [sC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot, hXj, hZj, hsc] at hS
      obtain ⟨s1, s2, s3, s4⟩ := hS
      refine ⟨j, le_rfl, q, X' * (Z' + 1) / V, hq, le_rfl, hη, hgd j le_rfl, ?_, ?_⟩
      · apply up
        rw [Ap_self, prI_self, one_mul, show V * (sc n j * L + (q + (X' * (Z' + 1) / V * L - |p|))) = V * (sc n j * L) + V * q +
          V * (X' * (Z' + 1) / V * L) - V * |p| by ring, eη]
        rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
      · apply up
        rw [Am_self, prI_self, one_mul, show V * (sc n j * L + (q + (X' * (Z' + 1) / V * L - |p|))) = V * (sc n j * L) + V * q +
          V * (X' * (Z' + 1) / V * L) - V * |p| by ring, eη]
        rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · have hR : X' * (Z' + 1) ≤ X' * (Z' + 1) / V * L := by
        apply up; rw [eη]
        have := mul_le_mul_of_nonneg_left s3 (mul_nonneg (by linarith : 0 ≤ X') (by linarith : 0 ≤ Z' + 1))
        linarith
      refine ⟨τ, hτ, 0, X' * (Z' + 1) / V, le_rfl, hq, hη, hgd τ hτ, ?_, ?_⟩
      · rw [mul_zero, zero_add]; linarith
      · rw [mul_zero, zero_add]; linarith

/-! ### the rise -/

/-- the level-2 row at the cut j after the rise letter M at tier j = |ws| + 1 -/
noncomputable def pi0 (W : ℝ) (F : Ent) (ws : List Ent) (M : Ent) (y : ℕ) : ℝ :=
  if lev2 y then nv M (n (ws.length + 1)) W (pre n W F ws) y else 0

theorem riseOK_ok (e : Bool) (i : Nat) (hi : i < 728) : riseOK e (TierDB.midL.getD i []) = true := by
  cases e
  · exact riseF_ok i hi
  · exact riseT_ok i hi


/-- the values of the new row at a vertex -/
theorem kOK_ok (e : Bool) (a X Z W : ℝ) (hD : DomR e a X Z W) (M : Ent) (v : Vec) (h : kOK e M v = true) :
    ∀ κ ∈ qC, 0 ≤ sV (yq a X Z W) (fun x => dot κ (bQ (ev M a W x))) v := by
  simp only [kOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  have E := fun k (h : chkR e k = true) => chkR_ok e k h a X Z W hD
  have h1 := E _ h1; have h2 := E _ h2; have h3 := E _ h3; have h4 := E _ h4
  simp only [q_sub, evR, newR_ev] at h1 h2 h3 h4
  have L := fun κ : R4 => sV_lin (yq a X Z W) (fun x => ev M a W x 18) (fun x => ev M a W x 16) (fun x => ev M a W x 17) (fun _ => 0)
    κ.1 κ.2.1 κ.2.2.1 κ.2.2.2 v
  intro κ hκ
  have e0 : sV (yq a X Z W) (fun _ => 0) v = 0 := by simp [sV]
  have := L κ
  rw [e0] at this
  simp only [dot, bQ]
  rw [← this]
  simp only [qC, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl | rfl | rfl <;> simp only <;> linarith

theorem sum_tail (r w : ℕ → ℝ) (h1 : r 1 = 1) (hk : kT r = (0, 0, 0)) (hp : pT r = (0, 0, 0)) :
    lin r w = w 1 + r 2 * w 2 + r 3 * w 3 := by
  simp only [kT, pT, Prod.mk.injEq] at hk hp
  obtain ⟨k1, k2, k3⟩ := hk; obtain ⟨p1, p2, p3⟩ := hp
  unfold lin; rw [h1, k1, k2, k3, p1, p2, p3]; ring

set_option maxHeartbeats 4000000 in
/-- the invariant at the cut j = t + 1 for a letter that passes the check -/
theorem rise_core (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hint : ∀ u, n u = 1 ∨ 2 ≤ n u) (F : Ent) (hF : F ∈ TierDB.firstL)
    (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hj : ws.length + 1 ≤ m) (M : Ent)
    (hR : riseOK (decide (Even ws.length)) M = true) (t j : ℕ) (ht : t = ws.length) (hjt : j = t + 1) :
    Inv2 n m j (XT n j * (ZT n j + 2) / (W - XT n j)) (XT n j / (W - XT n j)) (pi0 n W F ws M) := by
  rw [← ht] at hR hj
  obtain rfl := hjt
  have h0 := n0' n hn
  obtain ⟨hV, -⟩ := V_pos n hn m W hW hint (t + 1) (by omega) hj
  have hM4 := M_ge4 n hn m (t + 1) hj
  have hWF := W_F n hn m W hW (t + 1) hj
  have hXj1 := (XZ_bounds n hn (t + 1)).2.2.2.2.2
  have hZj0 := (XZ_bounds n hn (t + 1)).2.2.1
  -- the size bound
  have hW4 : 4 * XT n (t + 1) + 2 * ZT n (t + 1) ≤ W + 1 := by
    have a1 := mul_le_mul_of_nonneg_left hM4 (by linarith : 0 ≤ XT n (t + 1))
    have a2 : 1 * (XT n (t + 1) * prI n ((t + 1) + 1) (m + 3)) ≤ n (m + 3) * (XT n (t + 1) * prI n ((t + 1) + 1) (m + 3)) :=
      mul_le_mul_of_nonneg_right (hn _) (by linarith)
    linarith
  -- the errors fit
  have hgd : ∀ τ ≤ (t + 1), Good n m τ (t + 1) (XT n (t + 1) * (ZT n (t + 1) + 1) / (W - XT n (t + 1))) := by
    intro τ hτ
    have := slack_chain n hn m W hW hint (t + 1) (by omega) hj τ (by omega)
    unfold Good
    rw [show (n (m + 3) + 1) * (XT n (t + 1) * (ZT n (t + 1) + 1) / (W - XT n (t + 1)) * prI n ((t + 1) + 1) (m + 3)) =
      (n (m + 3) + 1) * prI n ((t + 1) + 1) (m + 3) * (XT n (t + 1) * (ZT n (t + 1) + 1)) / (W - XT n (t + 1)) by ring, div_le_iff₀ hV]
    exact this
  set e := decide (Even t) with he
  simp only [riseOK, Bool.or_eq_true, Bool.not_eq_true'] at hR
  rcases hR with hR | hR
  · -- no rise: the row is zero
    simp only [isRise, Bool.not_eq_false'] at hR
    refine Inv2_zero n m (t + 1) _ _ ?_ _ (fun y hy => ?_)
    · have h := hgd (t + 1) le_rfl
      unfold Good at h ⊢
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by linarith [hn (m + 3)])) h
      apply div_le_div_of_nonneg_right _ hV.le; nlinarith
    · simp only [pi0, hy, ite_true, nv, ← ht]
      have hl : EL.Words.levN y = 2 := by
        simp only [lev2, Bool.and_eq_true, decide_eq_true_eq] at hy; obtain ⟨h1, h2⟩ := hy
        interval_cases y <;> rfl
      have hz : ∀ x, EL.Words.levN x = 1 → ev M (n (t + 1)) W x y = 0 := fun x hx => blk_ev _ 1 2 hR _ _ _ _ hx hl
      simp only [sum9]
      rw [hz 1 rfl, hz 2 rfl, hz 3 rfl, hz 4 rfl, hz 5 rfl, hz 6 rfl, hz 7 rfl, hz 8 rfl, hz 9 rfl]; ring
  simp only [Bool.and_eq_true] at hR
  obtain ⟨⟨⟨hG, hS⟩, hK⟩, hP⟩ := hR
  set r := pre n W F ws with hr
  set a := n (t + 1) with ha
  have ha1 : 1 ≤ a := hn _
  -- the domain
  have eer : er e = eps t := by unfold er eps; simp [he]
  have eXj : Xj e a (XT n t) = XT n (t + 1) := by unfold Xj; rw [eer, XT_next]
  have eZj : Zj e a (ZT n t) = ZT n (t + 1) := by
    unfold Zj; rw [eer, ZT_succ]; unfold eps; rcases Nat.even_or_odd t with h | h
    · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h.add_one)]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), ite_eq_left h.add_one]; ring
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := XZ_bounds n hn t
  have hZ1 : 1 ≤ ZT n t := by
    have := ZT_split n 0 t (by omega); rw [(XZ_init n).2.2] at this
    have := even0 n hn (0 + 1) (t + 1); have := prI_ge_one n h0 (0 + 1) (t + 1)
    have : 1 ≤ n 0 * prI n (0 + 1) (t + 1) := by nlinarith [hn 0]
    linarith
  have hXZ1 : ZT n t + 1 ≤ XT n t := by linarith [XZ_sum n t]
  have hD : DomR e a (XT n t) (ZT n t) W := ⟨ha1, hZ1, hXZ1, by rw [eXj, eZj]; exact hW4⟩
  have hXX : (a + 1) * XT n t ≤ XT n (t + 1) := by
    rw [XT_next]; linarith [mul_nonneg (by linarith : 0 ≤ a) (eps_bounds t).1]
  have hXt : XT n t ≤ XT n (t + 1) := by nlinarith
  have hX2 : 2 * XT n t ≤ XT n (t + 1) := by nlinarith
  have hVt : 0 < W - XT n t := by linarith
  -- the prefix
  have hXs : ∀ s ≤ t, XT n s ≤ XT n t := fun s hs => by
    have h1 := XT_mono n hn s t hs; have h2 := prI_ge_one n h0 (s + 1) (t + 1)
    have h3 := (XZ_bounds n hn s).2.2.2.2.2; nlinarith
  have hnX : ∀ s, n s ≤ XT n s := fun s => by
    rcases s with _ | s
    · rw [(XZ_init n).2.1]; linarith
    · rw [XT_next]; have h1 := (XZ_bounds n hn s).2.2.2.2.2; have := hn (s + 1)
      have := mul_nonneg (by linarith : 0 ≤ n (s + 1)) (eps_bounds s).1; nlinarith
  have hinv := prefix_inv n hn W (2 * PiT n t - 2) 1 le_rfl F hF ws hws
    (fun s hs => by rw [← ht] at hs; have := PiT_mono n hn s t hs; linarith)
    (fun s hs => by rw [← ht] at hs; have := hXs s hs; have := hnX s; linarith)
  obtain ⟨kq1, kq2⟩ := kp_quant n hn W F hF ws hws (fun s hs => by rw [← ht] at hs; have := hXs s hs; linarith)
  rw [← ht, ← hr] at hinv kq1 kq2
  have hI : r 1 = 1 → InF n t (r 2, r 3) := fun h1 => by
    rcases hinv.1 with ⟨-, -, -, h⟩ | ⟨h, -⟩
    · exact horig_InF n hn W t _ h
    · rw [h1] at h; norm_num at h
  have hrow : RowOK e (XT n t) (ZT n t) W r := by
    refine ⟨?_, kq1, kq2⟩
    rcases hinv.1 with ⟨h1, -, -, h⟩ | h
    · refine Or.inl ⟨h1, fun u => ?_⟩
      have := horig_InF n hn W t _ h u
      rwa [show decide (Odd t) = !e by
        rcases Nat.even_or_odd t with h | h
        · simp [he, h, Nat.not_odd_iff_even.2 h]
        · simp [he, h, Nat.not_even_iff_odd.2 h]] at this
    · exact Or.inr h
  -- the values of the new row
  have eK : bK (pi0 n W F ws M) = bK (nv M a W r) := by simp [bK, pi0, lev2, ← ha, ← hr, ← ht]
  have eP : bP (pi0 n W F ws M) = bP (nv M a W r) := by simp [bP, pi0, lev2, ← ha, ← hr, ← ht]
  have eQ : bQ (pi0 n W F ws M) = bQ (nv M a W r) := by simp [bQ, pi0, lev2, ← ha, ← hr, ← ht]
  simp only [partG, List.all_eq_true, Bool.and_eq_true] at hG
  simp only [partS, List.all_eq_true, Bool.and_eq_true] at hS
  have hKPI : KPI (pi0 n W F ws M) := by
    have q : ∀ κ ∈ qC, 0 ≤ dot κ (bQ (pi0 n W F ws M)) := fun κ hκ => by
      rw [eQ, nvQ]
      exact all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => kOK_ok n hn e a _ _ W hD M v (hG v hv).2 κ hκ)
    simp only [qC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot, bQ] at q
    obtain ⟨q1, q2, q3, q4⟩ := q
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hq0 : 0 ≤ pi0 n W F ws M 18 := le_trans (abs_nonneg _) hKPI.1
  have hsc : a * (XT n t + er e) = sc n (t + 1) := by rw [eer, sc_stop]; rfl
  have hee : er e = 1 - eps (t + 1) := by rw [eer, eps_next]; ring
  -- dead prefixes
  have hW1 : ∀ s ≤ t, n s ≤ W := fun s hs => by have := hXs s hs; have := hnX s; linarith
  by_cases hdead : r 1 = 1 ∧ kT r = (0, 0, 0) ∧ pT r = (0, 0, 0)
  · obtain ⟨hf, hk0, hp0⟩ := hdead
    have hk4 : r 4 = 0 := by have := congrArg Prod.fst hk0; exact this
    have hp7 : r 7 = 0 := by have := congrArg Prod.fst hp0; exact this
    obtain ⟨τ, hτ, hJ⟩ := dead_joint n hn W F hF ws hws (by rw [← ht]; exact hW1) hf hk4 hp7
    rw [← ht, ← hr] at hJ; rw [← ht] at hτ
    have col : ∀ y, lev2 y = true → pi0 n W F ws M y = ev M a W 1 y + r 2 * ev M a W 2 y + r 3 * ev M a W 3 y := fun y hy => by
      have : pi0 n W F ws M y = lin r (fun x => ev M a W x y) := by simp only [pi0, hy, ite_true, nv, sum9, lin, ← ht, ← hr, ← ha]
      rw [this, sum_tail n hn r _ hf hk0 hp0]
    refine ⟨hKPI, ?_, ?_⟩
    · refine blk_rise n hn m (t + 1) e a (XT n t) (ZT n t) W eXj eZj hV hee hsc hj hgd _ _ _ _ hq0 (fun κ hκ => ?_) ?_
      · change 0 ≤ dot κ (bK (pi0 n W F ws M))
        rw [eK, nvK]
        exact all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => by
          rw [← dotK]; exact gOK_ok e a _ _ W hD _ (hG v hv).1.1 κ hκ)
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at hK
        rcases hK with hK | ⟨hK, -⟩
        · refine Or.inl (fun κ hκ => ?_)
          change 0 ≤ dot κ (bK (pi0 n W F ws M))
          rw [eK, nvK]
          simp only [stU, List.all_eq_true] at hK
          refine all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => ?_)
          rw [← dotK]
          rw [List.append_assoc, List.mem_append] at hv
          rcases hv with hv | hv
          · exact sOK_ok e a _ _ W hD _ (hK v hv) κ hκ
          · exact sOK_ok e a _ _ W hD _ (hS v hv).1 κ hκ
        · right
          simp only [chK, List.any_eq_true, List.mem_range] at hK
          obtain ⟨k, hk, hT⟩ := hK
          obtain ⟨t1, t2, t3⟩ := tmpl_sound 3 2 10 11 12 true M k hk hT a W (r 3) (r 2)
          obtain ⟨d1, d2, d3⟩ := dead_chain n hn t W (by linarith) τ hτ (r 2) (r 3) (hI hf) hJ k (r 3) (r 2) (Or.inr ⟨rfl, rfl⟩)
          simp only [ite_true] at t3
          rw [← t1, ← t2] at d1 d2; rw [← t1] at d3
          refine ⟨τ, by omega, ?_⟩
          rw [col 10 rfl, col 11 rfl, col 12 rfl]
          have f1 : ev M a W 1 10 + r 2 * ev M a W 2 10 + r 3 * ev M a W 3 10 = ev M a W 1 10 + r 3 * ev M a W 3 10 + r 2 * ev M a W 2 10 := by ring
          have f2 : ev M a W 1 11 + r 2 * ev M a W 2 11 + r 3 * ev M a W 3 11 = ev M a W 1 11 + r 3 * ev M a W 3 11 + r 2 * ev M a W 2 11 := by ring
          rw [f1, f2]
          exact ⟨by linarith, by linarith, d3⟩
    · refine blk_rise n hn m (t + 1) e a (XT n t) (ZT n t) W eXj eZj hV hee hsc hj hgd _ _ _ _ hq0 (fun κ hκ => ?_) ?_
      · change 0 ≤ dot κ (bP (pi0 n W F ws M))
        rw [eP, nvP]
        exact all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => by
          rw [← dotP]; exact gOK_ok e a _ _ W hD _ (hG v hv).1.2 κ hκ)
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at hP
        rcases hP with hP | ⟨hP, -⟩
        · refine Or.inl (fun κ hκ => ?_)
          change 0 ≤ dot κ (bP (pi0 n W F ws M))
          rw [eP, nvP]
          simp only [stU, List.all_eq_true] at hP
          refine all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => ?_)
          rw [← dotP]
          rw [List.append_assoc, List.mem_append] at hv
          rcases hv with hv | hv
          · exact sOK_ok e a _ _ W hD _ (hP v hv) κ hκ
          · exact sOK_ok e a _ _ W hD _ (hS v hv).2 κ hκ
        · right
          simp only [chP, List.any_eq_true, List.mem_range] at hP
          obtain ⟨k, hk, hT⟩ := hP
          obtain ⟨t1, t2, t3⟩ := tmpl_sound 2 3 14 13 15 false M k hk hT a W (r 2) (r 3)
          obtain ⟨d1, d2, d3⟩ := dead_chain n hn t W (by linarith) τ hτ (r 2) (r 3) (hI hf) hJ k (r 2) (r 3) (Or.inl ⟨rfl, rfl⟩)
          simp only [Bool.false_eq_true, ite_false, one_mul] at t3
          rw [← t1, ← t2, ← t3] at d1 d2; rw [← t1] at d3
          refine ⟨τ, by omega, ?_⟩
          rw [col 13 rfl, col 14 rfl, col 15 rfl]
          exact ⟨d1, d2, d3⟩
  · -- an alive K or P part, or f = 0
    have hal : r 1 = 0 ∨ kT r ≠ (0, 0, 0) ∨ pT r ≠ (0, 0, 0) := by
      rcases hinv.1 with ⟨h1, -⟩ | ⟨h1, -⟩
      · by_contra hc
        simp only [not_or, not_not] at hc
        exact hdead ⟨h1, hc.2.1, hc.2.2⟩
      · exact Or.inl h1
    refine ⟨hKPI, ?_, ?_⟩
    · refine blk_rise n hn m (t + 1) e a (XT n t) (ZT n t) W eXj eZj hV hee hsc hj hgd _ _ _ _ hq0 (fun κ hκ => ?_) (Or.inl fun κ hκ => ?_)
      · change 0 ≤ dot κ (bK (pi0 n W F ws M))
        rw [eK, nvK]
        exact all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => by
          rw [← dotK]; exact gOK_ok e a _ _ W hD _ (hG v hv).1.1 κ hκ)
      · change 0 ≤ dot κ (bK (pi0 n W F ws M))
        rw [eK, nvK]
        have hKP : ∀ v ∈ vK ++ vP, 0 ≤ sV (yq a (XT n t) (ZT n t) W) (fun x => dot κ (bK (ev M a W x))) v := fun v hv => by
          rw [← dotK]; exact sOK_ok e a _ _ W hD _ (hS v hv).1 κ hκ
        refine alive_ok e a (XT n t) (ZT n t) W _ r hrow hVt hKP (fun v hv u hu => ?_) hal
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hK
        rcases hK with hK | ⟨-, hK⟩
        · simp only [stU, List.all_eq_true] at hK
          have h1 := sOK_ok e a _ _ W hD _ (hK v hv) κ hκ
          rw [dotK] at h1; exact add_nonneg h1 (hKP u hu)
        · simp only [pairs, List.all_eq_true] at hK
          have h1 := sOK_ok e a _ _ W hD _ (hK v hv u hu) κ hκ
          rwa [dot_add, dotK, dotK] at h1
    · refine blk_rise n hn m (t + 1) e a (XT n t) (ZT n t) W eXj eZj hV hee hsc hj hgd _ _ _ _ hq0 (fun κ hκ => ?_) (Or.inl fun κ hκ => ?_)
      · change 0 ≤ dot κ (bP (pi0 n W F ws M))
        rw [eP, nvP]
        exact all_ok e a (XT n t) (ZT n t) W _ r hrow hVt (fun v hv => by
          rw [← dotP]; exact gOK_ok e a _ _ W hD _ (hG v hv).1.2 κ hκ)
      · change 0 ≤ dot κ (bP (pi0 n W F ws M))
        rw [eP, nvP]
        have hKP : ∀ v ∈ vK ++ vP, 0 ≤ sV (yq a (XT n t) (ZT n t) W) (fun x => dot κ (bP (ev M a W x))) v := fun v hv => by
          rw [← dotP]; exact sOK_ok e a _ _ W hD _ (hS v hv).2 κ hκ
        refine alive_ok e a (XT n t) (ZT n t) W _ r hrow hVt hKP (fun v hv u hu => ?_) hal
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hP
        rcases hP with hP | ⟨-, hP⟩
        · simp only [stU, List.all_eq_true] at hP
          have h1 := sOK_ok e a _ _ W hD _ (hP v hv) κ hκ
          rw [dotP] at h1; exact add_nonneg h1 (hKP u hu)
        · simp only [pairs, List.all_eq_true] at hP
          have h1 := sOK_ok e a _ _ W hD _ (hP v hv u hu) κ hκ
          rwa [dot_add, dotP, dotP] at h1

/-- **the invariant at the cut j = |ws| + 1 after the rise** -/
theorem rise_inv (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (hint : ∀ u, n u = 1 ∨ 2 ≤ n u) (F : Ent) (hF : F ∈ TierDB.firstL)
    (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (M : Ent) (hM : M ∈ TierDB.midL) (j : ℕ) (hj : j = ws.length + 1)
    (hjm : j ≤ m) : Inv2 n m j (XT n j * (ZT n j + 2) / (W - XT n j)) (XT n j / (W - XT n j)) (pi0 n W F ws M) := by
  obtain ⟨i, hi, rfl⟩ := mem_getD _ M hM
  rw [midL_len] at hi
  exact rise_core n hn m W hW hint F hF ws hws (by omega) _ (riseOK_ok n hn _ i hi) _ j rfl hj

end

end EL.S135
