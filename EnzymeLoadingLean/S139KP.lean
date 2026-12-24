/-
  Phase 35: the KP row of the level-2 prefixes (Lemma S138 (d)) and the KP terms of Proposition S139 (Step 3).

  * `KPI π`: |kt| ≤ kp and |pt| ≤ kp for the KP row (states 16, 17, 18).  A zero row satisfies it, so no case
    distinction alive / dead is needed.
  * The step (`kp_inv`, by induction on the prefix): a carrier (shape 0) keeps it (g ≤ n - 1, |a| + |b| ≤ 2n, W ≥ 3n:
    the data checks `carOK` of Phase 32); an entry FC (C1) builds the KP row from KU (PU): with the lead conditions
    kt ≥ |pt| of KU (pt ≥ |kt| of PU), kp = κ⊥·Y and |Y|₁ ≤ 2 Π - 1 for Y in the sided body (`InF_l1`), the data checks
    `fcOK` (`c1OK`) of Phase 32 and W ≥ n_s (2 Π_s + 1) give kp' ≥ ‖lead‖∞; X and uT kill the row.
  * KP terms (`kp_term`): q_k ≥ |q_l1| + |q_l2| and `KPI` give kt q_l1 + pt q_l2 + kp q_k ≥ kp (q_k - ‖q_l‖₁) ≥ 0.
-/
import EnzymeLoadingLean.S139Step1

set_option Elab.async false

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139D EL.Cones EL.Support EL.S64 EL.Path EL.PrefixKP EL.S91U
open EL.Letters

/-- the KP invariant of a level-2 row -/
def KPI (π : ℕ → ℝ) : Prop := |π 16| ≤ π 18 ∧ |π 17| ≤ π 18

/-- the KP part of the level-2 block of a matched letter, by shape -/
theorem nxt2_KP (d : LData) (s : Nat) (n W : ℝ) (π : ℕ → ℝ) :
    (s = 0 → nxt2 (E2mat d s n W) π 16 = -π 16 ∧ nxt2 (E2mat d s n W) π 17 = -π 17 ∧
      nxt2 (E2mat d s n W) π 18 = (W - gR d n) * π 18 - (vR d n).1 * π 17 + (vR d n).2 * π 16) ∧
    (s = 1 → nxt2 (E2mat d s n W) π 16 = π 13 ∧ nxt2 (E2mat d s n W) π 17 = π 14 ∧
      nxt2 (E2mat d s n W) π 18 = -(vR d n).2 * π 13 + (W + (vR d n).1) * π 14 + gR d n * π 15) ∧
    (s = 2 → nxt2 (E2mat d s n W) π 16 = -π 10 ∧ nxt2 (E2mat d s n W) π 17 = -π 11 ∧
      nxt2 (E2mat d s n W) π 18 = (W + (vR d n).2) * π 10 - (vR d n).1 * π 11 - gR d n * π 12) ∧
    (3 ≤ s → nxt2 (E2mat d s n W) π 16 = 0 ∧ nxt2 (E2mat d s n W) π 17 = 0 ∧ nxt2 (E2mat d s n W) π 18 = 0) := by
  unfold nxt2; simp only [sum9']
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; refine ⟨?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · subst h; refine ⟨?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · subst h; refine ⟨?_, ?_, ?_⟩ <;>
      (simp [E2mat, lookupP, spec2, spec2U, Poly.eval_append, eval_pneg, eval_cst, eval_Wp, eval_gP, eval_aP,
        eval_bP, Poly.eval] <;> ring)
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    have e : spec2 d (k + 3) = spec2U d := rfl
    refine ⟨?_, ?_, ?_⟩ <;> simp [E2mat, lookupP, e, spec2U, Poly.eval]

theorem Fs_corner (p : Bool) (X Z : ℝ) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z) :
    Fs p X Z (1, 1) ≤ X + Z ∧ Fs p X Z (-1, -1) ≤ X + Z ∧ Fs p X Z (1, -1) ≤ X + Z ∧ Fs p X Z (-1, 1) ≤ X + Z := by
  cases p <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fs, FsE, Prod.neg_mk, neg_neg, if_true, if_false,
    Bool.false_eq_true] <;> norm_num <;> linarith

/-- the l¹ norm of a point of the sided body -/
theorem InF_l1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (Y : Row) (h : InF n t Y) :
    |Y.1| + |Y.2| ≤ 2 * PiT n t - 1 := by
  have hs := XZ_sum n t
  obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
  obtain ⟨c1, c2, c3, c4⟩ := Fs_corner (decide (Odd t)) (XT n t) (ZT n t) hZ hXZ
  have h1 := h (1, 1); have h2 := h (-1, -1); have h3 := h (1, -1); have h4 := h (-1, 1)
  simp only [ip] at h1 h2 h3 h4
  rcases abs_cases Y.1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases Y.2 with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e1, e2] <;>
    linarith

/-- **the KP row of a level-2 prefix (Lemma S138 (d))** -/
theorem kp_inv (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (F : Ent) (YK YP : Row)
    (hYK : ∀ u, ip u YK ≤ Fs false (n 0 + 1) (n 0) u) (hYP : ∀ u, ip u YP ≤ Fs false (n 0 + 1) (n 0) u)
    (eK : pre2 n W F [] 12 = pre2 n W F [] 11 * YK.1 - pre2 n W F [] 10 * YK.2)
    (eP : pre2 n W F [] 15 = pre2 n W F [] 14 * YP.1 - pre2 n W F [] 13 * YP.2)
    (lK : |pre2 n W F [] 11| ≤ pre2 n W F [] 10) (lP : |pre2 n W F [] 13| ≤ pre2 n W F [] 14)
    (h0 : KPI (pre2 n W F [])) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) →
      (∀ s ≤ ws.length, 3 * n s ≤ W) → KPI (pre2 n W F ws)
  | [], _, _, _ => h0
  | M :: ws, hws, hE, h3 => by
    have hws' : ∀ M' ∈ ws, M' ∈ TierDB.midL := fun M' hM' => hws M' (List.mem_cons_of_mem _ hM')
    have ih := kp_inv n hn W F YK YP hYK hYP eK eP lK lP h0 ws hws'
      (fun s h1 h2 => hE s h1 (by simp; omega)) (fun s hs => h3 s (by simp; omega))
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have hm := List.all_eq_true.1 mid2_all i (List.mem_range.2 hi)
    simp only [mid2OK1] at hm
    set x := n (ws.length + 1)
    have hx : 1 ≤ x := hn _
    have hEx : x * (2 * Pi n (ws.length + 1) + 1) ≤ W := hE (ws.length + 1) (by omega) (by simp)
    have h3x : 3 * x ≤ W := h3 (ws.length + 1) (by simp)
    unfold KPI
    cases hq : midHint.lookup i with
    | none =>
      rw [hq] at hm
      have hz : ∀ y, lev2 y = true → ∀ s, lev2 s = true → ev (TierDB.midL.getD i []) x W s y = 0 :=
        fun y hy s hs => ev_zero_lev22 _ hm x W s y hs hy
      have hzero : ∀ y, lev2 y = true → pre2 n W F (TierDB.midL.getD i [] :: ws) y = 0 := by
        intro y hy
        rw [pre2_cons n W F _ ws y hy]
        unfold nxt2; simp only [sum9']
        rw [hz y hy 10 rfl, hz y hy 11 rfl, hz y hy 12 rfl, hz y hy 13 rfl, hz y hy 14 rfl, hz y hy 15 rfl,
          hz y hy 16 rfl, hz y hy 17 rfl, hz y hy 18 rfl]; ring
      rw [hzero 16 rfl, hzero 17 rfl, hzero 18 rfl]; simp
    | some q =>
      rw [hq] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hs, -⟩, hb⟩ := hm
      have hE2 : ∀ y, lev2 y = true → pre2 n W F (TierDB.midL.getD i [] :: ws) y =
          nxt2 (E2mat (dOf q.1) q.2 x W) (pre2 n W F ws) y := fun y hy => by
        rw [pre2_cons n W F _ ws y hy]
        exact nxt2_congr _ _ _ y (fun x' hx' => lookup2_sound _ _ hb x W x' y (mem_pairs2 x' y hx' hy))
      rw [hE2 16 rfl, hE2 17 rfl, hE2 18 rfl]
      obtain ⟨k0, k1, k2, k3⟩ := nxt2_KP (dOf q.1) q.2 x W (pre2 n W F ws)
      have hh := hint2 i hi q.1 q.2 (by rw [hq])
      obtain ⟨ih1, ih2⟩ := ih
      -- the alive form of the prefix ws (for the entries)
      have alive : ∀ G w, Alive2 (pre2 n W F []) (pre2 n W F ws) G w → SInv n ws.length G w →
          ∃ Y Y' : Row, InF n ws.length Y ∧ InF n ws.length Y' ∧
            pre2 n W F ws 12 = pre2 n W F [] 11 * Y.1 - pre2 n W F [] 10 * Y.2 ∧
            pre2 n W F ws 15 = pre2 n W F [] 14 * Y'.1 - pre2 n W F [] 13 * Y'.2 := by
        intro G w hA hS
        refine ⟨G • YK + w, G • YP + w, ratio_body n _ G w hS YK hYK, ratio_body n _ G w hS YP hYP,
          (kp_ratio _ _ G w hA YK).1 eK, (kp_ratio _ _ G w hA YP).2 eP⟩
      have hPi : PiT n ws.length = Pi n (ws.length + 1) := rfl
      rcases (show q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 ∨ 3 ≤ q.2 by omega) with h | h | h | h
      · -- carrier
        obtain ⟨e16, e17, e18⟩ := k0 h
        obtain ⟨hg, hab⟩ := car_sound _ (hh.2.2 h) x hx
        rw [e16, e17, e18, abs_neg, abs_neg]
        have hp : 0 ≤ pre2 n W F ws 18 := le_trans (abs_nonneg _) ih1
        have ha := abs_mul (vR (dOf q.1) x).1 (pre2 n W F ws 17)
        have hb' := abs_mul (vR (dOf q.1) x).2 (pre2 n W F ws 16)
        have t1 := neg_abs_le ((vR (dOf q.1) x).1 * pre2 n W F ws 17)
        have t2 := neg_abs_le ((vR (dOf q.1) x).2 * pre2 n W F ws 16)
        have u1 := mul_le_mul_of_nonneg_left ih2 (abs_nonneg (vR (dOf q.1) x).1)
        have u2 := mul_le_mul_of_nonneg_left ih1 (abs_nonneg (vR (dOf q.1) x).2)
        have fa : (vR (dOf q.1) x).1 * pre2 n W F ws 17 ≤ |(vR (dOf q.1) x).1| * pre2 n W F ws 18 :=
          le_trans (le_abs_self _) (by rw [ha]; exact u1)
        have fb : -(|(vR (dOf q.1) x).2| * pre2 n W F ws 18) ≤ (vR (dOf q.1) x).2 * pre2 n W F ws 16 := by
          rw [← hb'] at u2; linarith
        have fW := mul_le_mul_of_nonneg_right (show 1 + |(vR (dOf q.1) x).1| + |(vR (dOf q.1) x).2| ≤
            W - gR (dOf q.1) x by linarith) hp
        have eW : (1 + |(vR (dOf q.1) x).1| + |(vR (dOf q.1) x).2|) * pre2 n W F ws 18 = pre2 n W F ws 18 +
            |(vR (dOf q.1) x).1| * pre2 n W F ws 18 + |(vR (dOf q.1) x).2| * pre2 n W F ws 18 := by ring
        have key : pre2 n W F ws 18 ≤ (W - gR (dOf q.1) x) * pre2 n W F ws 18 - (vR (dOf q.1) x).1 * pre2 n W F ws 17 +
            (vR (dOf q.1) x).2 * pre2 n W F ws 16 := by linarith
        exact ⟨le_trans ih1 key, le_trans ih2 key⟩
      · -- C1: the KP row from PU
        obtain ⟨e16, e17, e18⟩ := k1 h
        obtain ⟨hg, hab⟩ := c1_sound _ (hh.1 h) x hx
        rw [e16, e17, e18]
        rcases lev2_inv n hn W F ws hws' with hz | ⟨G, w, hA, hS⟩
        · rw [hz 13 rfl, hz 14 rfl, hz 15 rfl]; simp
        obtain ⟨Y, Y', -, hY', -, p15⟩ := alive G w hA hS
        obtain ⟨-, -, a13, a14, -, -⟩ := hA
        rw [a13, a14, p15]
        set kt := pre2 n W F [] 13
        set pt := pre2 n W F [] 14
        have hl1 := InF_l1 n hn _ Y' hY'
        rw [hPi] at hl1
        have hpt : 0 ≤ pt := le_trans (abs_nonneg _) lP
        have hkp : |pt * Y'.1 - kt * Y'.2| ≤ pt * (2 * Pi n (ws.length + 1) - 1) := by
          calc |pt * Y'.1 - kt * Y'.2| ≤ |pt * Y'.1| + |kt * Y'.2| := abs_sub _ _
            _ = pt * |Y'.1| + |kt| * |Y'.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hpt]
            _ ≤ pt * |Y'.1| + pt * |Y'.2| := by
                have := mul_le_mul_of_nonneg_right lP (abs_nonneg Y'.2); linarith
            _ = pt * (|Y'.1| + |Y'.2|) := by ring
            _ ≤ pt * (2 * Pi n (ws.length + 1) - 1) := mul_le_mul_of_nonneg_left hl1 hpt
        have g1 := neg_abs_le (gR (dOf q.1) x * (pt * Y'.1 - kt * Y'.2))
        rw [abs_mul] at g1
        have g2 := mul_le_mul hg hkp (abs_nonneg _) (by linarith)
        have b1 := neg_abs_le ((vR (dOf q.1) x).2 * kt)
        rw [abs_mul] at b1
        have b2 := mul_le_mul_of_nonneg_left lP (abs_nonneg (vR (dOf q.1) x).2)
        have fb : (vR (dOf q.1) x).2 * kt ≤ |(vR (dOf q.1) x).2| * pt := by
          have := le_abs_self ((vR (dOf q.1) x).2 * kt); rw [abs_mul] at this; linarith
        have fg : -(x * (pt * (2 * Pi n (ws.length + 1) - 1))) ≤ gR (dOf q.1) x * (pt * Y'.1 - kt * Y'.2) := by
          linarith
        have eq1 : x * (2 * Pi n (ws.length + 1) + 1) = x * (2 * Pi n (ws.length + 1) - 1) + 2 * x := by ring
        have hK : 1 ≤ W + (vR (dOf q.1) x).1 - |(vR (dOf q.1) x).2| - x * (2 * Pi n (ws.length + 1) - 1) := by
          linarith
        have hM := mul_le_mul_of_nonneg_left hK hpt
        have eM : pt * (W + (vR (dOf q.1) x).1 - |(vR (dOf q.1) x).2| - x * (2 * Pi n (ws.length + 1) - 1)) =
            (W + (vR (dOf q.1) x).1) * pt - |(vR (dOf q.1) x).2| * pt - x * (pt * (2 * Pi n (ws.length + 1) - 1)) := by
          ring
        have eT : -(vR (dOf q.1) x).2 * kt = -((vR (dOf q.1) x).2 * kt) := by ring
        have key : pt ≤ -(vR (dOf q.1) x).2 * kt + (W + (vR (dOf q.1) x).1) * pt +
            gR (dOf q.1) x * (pt * Y'.1 - kt * Y'.2) := by
          rw [eT]; linarith
        exact ⟨le_trans lP key, by rw [abs_of_nonneg hpt]; exact key⟩
      · -- FC: the KP row from KU
        obtain ⟨e16, e17, e18⟩ := k2 h
        obtain ⟨hg, hab⟩ := fc_sound _ (hh.2.1 h) x hx
        rw [e16, e17, e18, abs_neg, abs_neg]
        rcases lev2_inv n hn W F ws hws' with hz | ⟨G, w, hA, hS⟩
        · rw [hz 10 rfl, hz 11 rfl, hz 12 rfl]; simp
        obtain ⟨Y, Y', hY, -, p12, -⟩ := alive G w hA hS
        obtain ⟨a10, a11, -, -, -, -⟩ := hA
        rw [a10, a11, p12]
        set kt := pre2 n W F [] 10
        set pt := pre2 n W F [] 11
        have hl1 := InF_l1 n hn _ Y hY
        rw [hPi] at hl1
        have hkt : 0 ≤ kt := le_trans (abs_nonneg _) lK
        have hkp : |pt * Y.1 - kt * Y.2| ≤ kt * (2 * Pi n (ws.length + 1) - 1) := by
          calc |pt * Y.1 - kt * Y.2| ≤ |pt * Y.1| + |kt * Y.2| := abs_sub _ _
            _ = |pt| * |Y.1| + kt * |Y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hkt]
            _ ≤ kt * |Y.1| + kt * |Y.2| := by
                have := mul_le_mul_of_nonneg_right lK (abs_nonneg Y.1); linarith
            _ = kt * (|Y.1| + |Y.2|) := by ring
            _ ≤ kt * (2 * Pi n (ws.length + 1) - 1) := mul_le_mul_of_nonneg_left hl1 hkt
        have g1 := neg_abs_le (gR (dOf q.1) x * (pt * Y.1 - kt * Y.2))
        rw [abs_mul] at g1
        have g2 := mul_le_mul hg hkp (abs_nonneg _) (by linarith)
        have b1 := neg_abs_le ((vR (dOf q.1) x).1 * pt)
        rw [abs_mul] at b1
        have b2 := mul_le_mul_of_nonneg_left lK (abs_nonneg (vR (dOf q.1) x).1)
        have fa : (vR (dOf q.1) x).1 * pt ≤ |(vR (dOf q.1) x).1| * kt := by
          have := le_abs_self ((vR (dOf q.1) x).1 * pt); rw [abs_mul] at this; linarith
        have fg : gR (dOf q.1) x * (pt * Y.1 - kt * Y.2) ≤ x * (kt * (2 * Pi n (ws.length + 1) - 1)) := by
          have := le_abs_self (gR (dOf q.1) x * (pt * Y.1 - kt * Y.2)); rw [abs_mul] at this; linarith
        have eq1 : x * (2 * Pi n (ws.length + 1) + 1) = x * (2 * Pi n (ws.length + 1) - 1) + 2 * x := by ring
        have hK : 1 ≤ W + (vR (dOf q.1) x).2 - |(vR (dOf q.1) x).1| - x * (2 * Pi n (ws.length + 1) - 1) := by
          linarith
        have hM := mul_le_mul_of_nonneg_left hK hkt
        have eM : kt * (W + (vR (dOf q.1) x).2 - |(vR (dOf q.1) x).1| - x * (2 * Pi n (ws.length + 1) - 1)) =
            (W + (vR (dOf q.1) x).2) * kt - |(vR (dOf q.1) x).1| * kt - x * (kt * (2 * Pi n (ws.length + 1) - 1)) := by
          ring
        have key : kt ≤ (W + (vR (dOf q.1) x).2) * kt - (vR (dOf q.1) x).1 * pt -
            gR (dOf q.1) x * (pt * Y.1 - kt * Y.2) := by linarith
        exact ⟨by rw [abs_of_nonneg hkt]; exact key, le_trans lK key⟩
      · -- X, uT: the row is killed
        obtain ⟨e16, e17, e18⟩ := k3 h
        rw [e16, e17, e18]; simp

/-- the KP term against a last column (q_l1, q_l2, q_k) = (states 16, 17, 18) -/
theorem kp_term (π : ℕ → ℝ) (h : KPI π) (ql1 ql2 qk : ℝ) (hq : |ql1| + |ql2| ≤ qk) :
    0 ≤ π 16 * ql1 + π 17 * ql2 + π 18 * qk := by
  obtain ⟨h1, h2⟩ := h
  have hp : 0 ≤ π 18 := le_trans (abs_nonneg _) h1
  have e1 := neg_abs_le (π 16 * ql1); rw [abs_mul] at e1
  have e2 := neg_abs_le (π 17 * ql2); rw [abs_mul] at e2
  have f1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg ql1)
  have f2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg ql2)
  nlinarith

end EL.S139

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139D EL.Cones EL.Support EL.S64 EL.Path EL.PrefixKP

/-! ### the checks of the starts and of the last columns -/

/-- the leads of a start: kt ≥ |pt| (KU), pt ≥ |kt| (PU), and the KP invariant of the start row -/
def startKPOK (i : Nat) : Bool :=
  chkA (.add (fT i 10) (negE (fT i 11))) && chkA (.add (fT i 10) (fT i 11)) &&
  chkA (.add (fT i 14) (negE (fT i 13))) && chkA (.add (fT i 14) (fT i 13)) &&
  chkA (.add (fT i 18) (negE (fT i 16))) && chkA (.add (fT i 18) (fT i 16)) &&
  chkA (.add (fT i 18) (negE (fT i 17))) && chkA (.add (fT i 18) (fT i 17))

/-- KPPART of a last generator: q_k ≥ |q_l1| + |q_l2| (the four signs) -/
def kpPartOK (k : Nat) : Bool :=
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (negE (gT k 17)))) &&
  chkA (.add (gT k 18) (.add (gT k 16) (negE (gT k 17)))) &&
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (gT k 17))) &&
  chkA (.add (gT k 18) (.add (gT k 16) (gT k 17)))

set_option maxRecDepth 100000 in
theorem startKP_all : EL.S139D.starts.all startKPOK = true := by decide +kernel

end EL.S139
