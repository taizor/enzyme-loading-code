/-
  Phase 31: the dead words (Proposition S92): the chain bound of the U ratio of a dead prefix.

  A prefix with f = 1 and both K and P parts zero (π₁ = 1, π₄ = π₇ = 0) is dead: its top non-carrier letter is an
  X letter, or its first letter is a dead first letter ((0, 0), (n₀, -n₀), (-n₀, n₀)).  For a direction
  u = (u₁, u₂) ≥ 0, M = max(u₁, u₂), the ratio y of a dead prefix on tiers 0..t satisfies, for a stop tier τ ≤ t,
      -u·y ≤ Am τ t · M,   u·y ≤ Ap τ t · M                                        (`dead_inv`)
  (S92Chain).  Step by step (each letter map is read from the database, `hint_ok`):
  * an X letter at tier t + 1 is a stop: ±u·y' ≤ n_{t+1} (X_t + [t even]) M = sc (t+1) M, by the sided bounds of the
    ratios of tier t (PREM-SIDED, `horig_bounds`);
  * a carrier of ratio n - 1 is also a stop (same bound); a carrier of ratio -(n + 1) or -1 continues the chain
    (Am, Ap ≥ 1);
  * C1, FC letters make the K or P part alive, the letters without level-1 entries make f = 0.
-/
import EnzymeLoadingLean.PrefixKP
import EnzymeLoadingLean.Sided
import EnzymeLoadingLean.S92Chain

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Letters EL.KPStep EL.Support EL.PrefixKP EL.Path EL.S64

/-! ### the sided bounds in a direction with nonnegative components -/

theorem FsE_pos (X Z u1 u2 : ℝ) (hX : 0 ≤ X) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) : FsE X Z (u1, u2) ≤ X * max u1 u2 := by
  have m1 := le_max_left u1 u2
  unfold FsE; simp only
  split_ifs with a b c
  · have : u2 = 0 := by linarith
    subst this; simp only [neg_zero, mul_zero, add_zero]; exact mul_le_mul_of_nonneg_left m1 hX
  · exfalso; linarith
  · exact le_rfl

theorem FsE_neg (X Z u1 u2 : ℝ) (hX : 1 ≤ X) (hZ : 0 ≤ Z) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) :
    FsE X Z (-u1, -u2) ≤ (X - 1) * max u1 u2 := by
  have m1 := le_max_left u1 u2
  have m2 := le_max_right u1 u2
  have hX1 : 0 ≤ X - 1 := by linarith
  unfold FsE; simp only [neg_neg]
  split_ifs with a b c d e
  · have e1 : u1 = 0 := by linarith
    have e2 : u2 = 0 := by linarith
    subst e1 e2; simp
  · have e1 : u1 = 0 := by linarith
    subst e1; simp only [neg_zero, mul_zero, add_zero]; exact mul_le_mul_of_nonneg_left m2 hX1
  · exfalso; linarith
  · exfalso; linarith
  · have e2 : u2 = 0 := by linarith
    subst e2; simp only [neg_zero, mul_zero, add_zero]; exact mul_le_mul_of_nonneg_left m1 hX1
  · first | exact le_rfl | (rw [max_neg_neg, neg_neg])

/-- the parity bit of the stop -/
def eps (t : ℕ) : ℝ := if Even t then 1 else 0

theorem eps_bounds (t : ℕ) : 0 ≤ eps t ∧ eps t ≤ 1 := by unfold eps; split_ifs <;> norm_num

/-- **the ratios of tier t** in a direction u ≥ 0: u·y ≤ (X_t - 1 + [t even]) M, -u·y ≤ (X_t - [t even]) M -/
theorem horig_bounds (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (t : ℕ) (y : Row) (hy : y ∈ Horig n W t) (u1 u2 : ℝ)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    u1 * y.1 + u2 * y.2 ≤ (XT n t - 1 + eps t) * max u1 u2 ∧
      -(u1 * y.1 + u2 * y.2) ≤ (XT n t - eps t) * max u1 u2 := by
  rw [Horig_eq] at hy
  obtain ⟨-, -, hZ, -, -, hX⟩ := XZ_bounds n hn t
  have p1 := le_h (Ht n t) (Ht_ne n t) (u1, u2) y hy
  have p2 := le_h (Ht n t) (Ht_ne n t) (-u1, -u2) y hy
  have s1 := prem_sided n hn t (u1, u2)
  have s2 := prem_sided n hn t (-u1, -u2)
  unfold hT at s1 s2
  simp only [ip] at p1 p2
  have f1 := FsE_pos (XT n t) (ZT n t) u1 u2 (by linarith) hu1 hu2
  have f2 := FsE_neg (XT n t) (ZT n t) u1 u2 hX hZ hu1 hu2
  unfold Fs at s1 s2
  unfold eps
  rcases Nat.even_or_odd t with he | ho
  · have hd : decide (Odd t) = false := by simp [Nat.not_odd_iff_even.2 he]
    rw [hd] at s1 s2; simp only [Bool.false_eq_true, if_false] at s1 s2
    rw [if_pos he]; constructor <;> nlinarith
  · have hd : decide (Odd t) = true := by simp [ho]
    rw [hd] at s1 s2; simp only [if_true, Prod.neg_mk, neg_neg] at s1 s2
    rw [if_neg (Nat.not_even_iff_odd.2 ho)]; constructor <;> nlinarith

/-! ### the letter maps -/

def xMaps : List LData := [⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, -1, 0, 1⟩, ⟨0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, -1⟩,
  ⟨0, 1, 0, 1, 0, 0⟩, ⟨0, -1, 0, 0, 0, -1⟩, ⟨0, -1, 0, -1, 0, 0⟩]
def cMaps : List LData := [⟨-1, 0, 0, 0, 0, 0⟩, ⟨-1, 0, 0, -1, 0, 1⟩, ⟨-1, 1, 0, 0, 0, 1⟩, ⟨-1, 0, 0, 1, 0, -1⟩,
  ⟨-1, 1, 0, 1, 0, 0⟩, ⟨-1, -1, 0, 0, 0, -1⟩, ⟨-1, -1, 0, -1, 0, 0⟩]

def hintOK : Bool := (List.range 728).all (fun i => match midHint.lookup i with
  | some q => (q.2 != 3 || decide (dOf q.1 ∈ xMaps)) && (q.2 != 0 || decide (dOf q.1 ∈ cMaps))
  | none => true)

theorem hint_ok : hintOK = true := by decide +kernel

theorem first_dead_ok : firstHint.all (fun q => q.1 != 0 || decide (q.2 ≤ 2)) = true := by decide

/-- an X letter is a stop -/
theorem x_step (d : LData) (hd : d ∈ xMaps) (nn X ε M u1 u2 y1 y2 : ℝ) (hn : 1 ≤ nn) (hX : 1 ≤ X) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hM : M = max u1 u2) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hb1 : u1 * y1 + u2 * y2 ≤ (X - 1 + ε) * M) (hb2 : -(u1 * y1 + u2 * y2) ≤ (X - ε) * M) :
    u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2) ≤ nn * (X + ε) * M ∧
      -(u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2)) ≤ nn * (X + ε) * M := by
  have m1 : u1 ≤ M := hM ▸ le_max_left u1 u2
  have m2 : u2 ≤ M := hM ▸ le_max_right u1 u2
  have hM0 : 0 ≤ M := le_trans hu1 m1
  have q1 := mul_le_mul_of_nonneg_left hb1 (by linarith : (0 : ℝ) ≤ nn)
  have q2 := mul_le_mul_of_nonneg_left hb2 (by linarith : (0 : ℝ) ≤ nn)
  have q3 : nn * 1 * M ≤ nn * (X + ε) * M := by
    apply mul_le_mul_of_nonneg_right _ hM0; apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have q4 : 0 ≤ nn * ε * M := mul_nonneg (mul_nonneg (by linarith) hε0) hM0
  simp only [xMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vR, gR] <;> push_cast <;>
    constructor <;> nlinarith

/-- a carrier continues the chain (ratio -(n + 1) or -1) or is a stop (ratio n - 1) -/
theorem c_step (d : LData) (hd : d ∈ cMaps) (nn X ε M u1 u2 y1 y2 A B : ℝ) (hn : 1 ≤ nn) (hX : 1 ≤ X) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hM : M = max u1 u2) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hb1 : u1 * y1 + u2 * y2 ≤ (X - 1 + ε) * M) (hb2 : -(u1 * y1 + u2 * y2) ≤ (X - ε) * M)
    (hc1 : -(u1 * y1 + u2 * y2) ≤ A * M) (hc2 : u1 * y1 + u2 * y2 ≤ B * M) :
    (d.gn = 1 ∧ u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2) ≤ nn * (X + ε) * M ∧
      -(u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2)) ≤ nn * (X + ε) * M) ∨
    (d.gn ≠ 1 ∧ -(u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2)) ≤ ((nn + 1) * B + nn) * M ∧
      u1 * ((vR d nn).1 + gR d nn * y1) + u2 * ((vR d nn).2 + gR d nn * y2) ≤ (nn + 1) * A * M) := by
  have m1 : u1 ≤ M := hM ▸ le_max_left u1 u2
  have m2 : u2 ≤ M := hM ▸ le_max_right u1 u2
  have hM0 : 0 ≤ M := le_trans hu1 m1
  have q1 := mul_le_mul_of_nonneg_left hb1 (by linarith : (0 : ℝ) ≤ nn - 1)
  have q2 := mul_le_mul_of_nonneg_left hb2 (by linarith : (0 : ℝ) ≤ nn - 1)
  have q3 := mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ nn + 1)
  have q4 := mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ nn + 1)
  have q5 : 0 ≤ (X - 1 + ε) * M := mul_nonneg (by linarith) hM0
  have q6 : nn * M ≤ nn * A * M := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ nn); nlinarith
  have q7 : 0 ≤ B * M := mul_nonneg (by linarith) hM0
  have q8 : 0 ≤ A * M := mul_nonneg (by linarith) hM0
  have q9 : 0 ≤ nn * ε * M := mul_nonneg (mul_nonneg (by linarith) hε0) hM0
  have q10 : 0 ≤ (X - ε) * M := mul_nonneg (by linarith) hM0
  simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; refine ⟨by decide, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · right; refine ⟨by decide, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · left; refine ⟨rfl, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · right; refine ⟨by decide, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · left; refine ⟨rfl, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · right; refine ⟨by decide, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith
  · right; refine ⟨by decide, ?_, ?_⟩ <;> simp only [vR, gR] <;> push_cast <;> nlinarith

/-! ### the dead invariant -/

theorem hint_X (i : Nat) (hi : i < 728) (di s : Nat) (hq : midHint.lookup i = some (di, s)) :
    (s = 3 → dOf di ∈ xMaps) ∧ (s = 0 → dOf di ∈ cMaps) := by
  have h := List.all_eq_true.1 hint_ok i (List.mem_range.2 hi)
  rw [hq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun hs => h1.resolve_left (by simp [hs]), fun hs => h2.resolve_left (by simp [hs])⟩

open EL.Path in
/-- **the dead invariant** (DEAD-BELLMAN, chain form): a prefix with f = 1 and K, P parts zero has a stop tier τ with
-u·y ≤ Am τ t M and u·y ≤ Ap τ t M -/
theorem dead_inv (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (u1 u2 : ℝ) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (F : Ent)
    (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s ≤ ws.length, n s ≤ W) →
      pre n W F ws 1 = 1 → pre n W F ws 4 = 0 → pre n W F ws 7 = 0 →
      ∃ τ ≤ ws.length, -(u1 * pre n W F ws 2 + u2 * pre n W F ws 3) ≤ Am n τ ws.length * max u1 u2 ∧
        u1 * pre n W F ws 2 + u2 * pre n W F ws 3 ≤ Ap n τ ws.length * max u1 u2
  | [], _, _, hf, h4, h7 => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1 := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (pt (firstHint.getD i (9, 9)).2).1 (pt (firstHint.getD i (9, 9)).2).2
          (firstHint.getD i (9, 9)).1) y) := by
      intro y h1 h9
      simp only [pre, show lev1 y = true by simp [lev1]; omega, if_true]
      exact row_sound _ _ hrow _ _ y h1 h9
    have hdead : (firstHint.getD i (9, 9)).1 = 0 → (firstHint.getD i (9, 9)).2 ≤ 2 := by
      intro h0
      have hm : firstHint.getD i (9, 9) ∈ firstHint := by
        rw [List.getD_eq_getElem _ _ (by rw [hfa.2.2]; exact hi)]; exact List.getElem_mem _
      have := List.all_eq_true.1 first_dead_ok _ hm
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
      exact this.resolve_left (fun h => h h0)
    generalize hq : firstHint.getD i (9, 9) = q at hv hs hp hdead
    obtain ⟨s, pi⟩ := q
    simp only at hv hs hp hdead
    have hM0 : 0 ≤ max u1 u2 := le_trans hu1 (le_max_left _ _)
    have m1 := le_max_left u1 u2
    have m2 := le_max_right u1 u2
    have hn0 := hn 0
    interval_cases s
    · have hpi := hdead rfl
      have e2 := hv 2 (by norm_num) (by norm_num)
      have e3 := hv 3 (by norm_num) (by norm_num)
      simp only [flook, fspec] at e2 e3
      refine ⟨0, le_rfl, ?_⟩
      simp only [List.length_nil, Am_self, Ap_self, sc_zero]
      rw [e2, e3]
      have hnM := mul_nonneg (by linarith : (0 : ℝ) ≤ n 0) hM0
      have k1 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ n 0)
      have k2 := mul_le_mul_of_nonneg_left m2 (by linarith : (0 : ℝ) ≤ n 0)
      have k3 := mul_nonneg hu1 (by linarith : (0 : ℝ) ≤ n 0)
      have k4 := mul_nonneg hu2 (by linarith : (0 : ℝ) ≤ n 0)
      interval_cases pi <;> simp [pt, ptsP, eval_aff] <;> first | nlinarith | (refine ⟨?_, ?_⟩ <;> nlinarith)
    · exfalso; have := hv 4 (by norm_num) (by norm_num); rw [h4] at this
      simp [flook, fspec, eval_cst] at this
    · exfalso; have := hv 7 (by norm_num) (by norm_num); rw [h7] at this
      simp [flook, fspec, eval_cst] at this
    · exfalso; have := hv 1 le_rfl (by norm_num); rw [hf] at this; simp [flook, fspec, Poly.eval] at this
    · exfalso; have := hv 1 le_rfl (by norm_num); rw [hf] at this; simp [flook, fspec, Poly.eval] at this
    · exfalso; have := hv 1 le_rfl (by norm_num); rw [hf] at this; simp [flook, fspec, Poly.eval] at this
  | M :: ws, hws, hnW, hf, h4, h7 => by
    set t := ws.length with htdef
    have hlen : (M :: ws).length = t + 1 := by simp [htdef]
    have hws' : ∀ M' ∈ ws, M' ∈ TierDB.midL := fun M' h => hws M' (List.mem_cons_of_mem _ h)
    have hnW' : ∀ s ≤ t, n s ≤ W := fun s hs => hnW s (by simp [hlen]; omega)
    have hinv := prefix_inv n hn W (2 * PiT n t - 2) 1 le_rfl F hF ws hws'
      (fun s hs => by have := PiT_mono n hn s t hs; linarith) (fun s hs => by have := hnW' s hs; linarith)
    have hU := hinv.1
    rw [hlen]
    have hnt := hn (t + 1)
    obtain ⟨-, -, -, -, -, hX⟩ := XZ_bounds n hn t
    have he := eps_bounds t
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have h1 := List.all_eq_true.1 mid_all i (List.mem_range.2 hi)
    unfold midOK1 at h1
    generalize hq : midHint.lookup i = q at h1
    cases q with
    | none =>
      exfalso
      have hz := pre_cons n W F _ ws (fun _ _ => 0) (fun x y' _ _ _ _ => ev_zero_lev11 _ h1 _ _ _ _
        (by simp [lev1]; omega) (by simp [lev1]; omega)) 1 le_rfl (by norm_num)
      rw [hf] at hz; simp [nxt] at hz
    | some q =>
      obtain ⟨di, s⟩ := q
      have hX3 := hint_X i hi di s hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
      obtain ⟨⟨⟨⟨⟨hdi, hs⟩, hdm⟩, hbl⟩, hbox⟩, hcar⟩ := h1
      set d := dOf di
      have hE := fun x y h1 h2 h3 h4 => ev_Emat _ d s hdm hbl (n (t + 1)) W x y h1 h2 h3 h4
      have hcol : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y =
          nxt (Emat d s (n (t + 1)) W) (pre n W F ws) y := pre_cons n W F _ ws _ hE
      obtain ⟨u1', u2', u3'⟩ := nxt_U d s (n (t + 1)) W (pre n W F ws) hs
      rw [← hcol 1 le_rfl (by norm_num)] at u1'; rw [← hcol 2 (by norm_num) (by norm_num)] at u2'
      rw [← hcol 3 (by norm_num) (by norm_num)] at u3'
      have hf0 : pre n W F ws 1 = 1 := by rw [← u1', hf]
      rw [hf0, mul_one] at u2' u3'
      rw [u2', u3']
      -- the ratio of tier t
      have hy : (pre n W F ws 2, pre n W F ws 3) ∈ Horig n W t := by
        rcases hU with ⟨-, -, -, e4⟩ | ⟨e1, -, -⟩
        · exact e4
        · rw [hf0] at e1; norm_num at e1
      obtain ⟨hb1, hb2⟩ := horig_bounds n hn W t _ hy u1 u2 hu1 hu2
      simp only at hb1 hb2
      interval_cases s
      · -- a carrier
        obtain ⟨k1, p1⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        have hk4 : pre n W F ws 4 = 0 := by
          have := congrArg Prod.fst k1
          simp only [kT, step] at this
          rw [← hcol 4 (by norm_num) (by norm_num), h4] at this; linarith
        have hp7 : pre n W F ws 7 = 0 := by
          have := congrArg Prod.fst p1
          simp only [pT, step] at this
          rw [← hcol 7 (by norm_num) (by norm_num), h7] at this; linarith
        obtain ⟨τ, hτ, hc1, hc2⟩ := dead_inv n hn W u1 u2 hu1 hu2 F hF ws hws' hnW' hf0 hk4 hp7
        rcases c_step d (hX3.2 rfl) (n (t + 1)) (XT n t) (eps t) (max u1 u2) u1 u2 _ _ (Am n τ t) (Ap n τ t) hnt hX
            he.1 he.2 rfl hu1 hu2 (Am_ge n hn τ t) (Ap_ge n hn τ t) hb1 hb2 hc1 hc2 with
          ⟨-, r1, r2⟩ | ⟨-, r1, r2⟩
        · refine ⟨t + 1, le_rfl, ?_, ?_⟩
          · rw [Am_self, sc_stop]; unfold eps at r2; linarith
          · rw [Ap_self, sc_stop]; unfold eps at r1; linarith
        · refine ⟨τ, by omega, ?_, ?_⟩
          · rw [Am_succ n τ t hτ]; linarith
          · rw [Ap_succ n τ t hτ]; linarith
      · exfalso
        have := congrArg Prod.fst (nxt_C1 d (n (t + 1)) W (pre n W F ws)).1
        simp only [kT] at this
        rw [← hcol 4 (by norm_num) (by norm_num), h4, hf0] at this; norm_num at this
      · exfalso
        have := congrArg Prod.fst (nxt_FC d (n (t + 1)) W (pre n W F ws)).2
        simp only [pT] at this
        rw [← hcol 7 (by norm_num) (by norm_num), h7, hf0] at this; norm_num at this
      · -- an X letter: a stop
        obtain ⟨r1, r2⟩ := x_step d (hX3.1 rfl) (n (t + 1)) (XT n t) (eps t) (max u1 u2) u1 u2 _ _ hnt hX he.1 he.2 rfl
          hu1 hu2 hb1 hb2
        refine ⟨t + 1, le_rfl, ?_, ?_⟩
        · rw [Am_self, sc_stop]; unfold eps at r2; linarith
        · rw [Ap_self, sc_stop]; unfold eps at r1; linarith

/-- **the dead bound at the cut**: -u·y ≤ Am τ m · max(u₁, u₂) for a stop tier τ ≤ m -/
theorem dead_bound (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (u1 u2 : ℝ) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (hf : pre n W F ws 1 = 1) (h4 : pre n W F ws 4 = 0) (h7 : pre n W F ws 7 = 0) :
    ∃ τ ≤ ws.length, -(u1 * pre n W F ws 2 + u2 * pre n W F ws 3) ≤ Am n τ ws.length * max u1 u2 := by
  have hnW : ∀ s ≤ ws.length, n s ≤ W := by
    intro s hs
    have h1 := n_le_sig n hn s ws.length hs
    have h2 := sig_le n hn ws.length
    have h3 := PiT_pos n hn ws.length
    linarith
  obtain ⟨τ, hτ, h, -⟩ := dead_inv n hn W u1 u2 hu1 hu2 F hF ws hws hnW hf h4 h7
  exact ⟨τ, hτ, h⟩

end EL.S92
