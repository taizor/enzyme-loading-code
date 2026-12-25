/-
  Phase 42: closed words that rise at 1 ≤ j ≤ L - 3, the level-1 prefix before the rise.

  `dead_joint`: a dead prefix (f = 1, K and P parts zero) has one stop tier τ with
      -y_i ≤ Am τ t,  y_i ≤ Ap τ t  (i = 1, 2)   and   |y₁ - y₂| + 1 ≤ (2 n_τ Π_τ + 1) Π_{τ < u ≤ t} (n_u + 1).
  `chain_prod`: V (D - V) ≤ X_t Z_t for V = Am τ t, Ap τ t and D = the bound of |y₁ - y₂|.
  `kp_quant`: an alive K row has |D₂| (W - X_t) ≤ X_t D₁, |c| (W - X_t) ≤ D₁ and, for f = 1, D₁ ≥ W - X_t; at most one of
  the K and P rows matters below, both satisfy the bounds.
-/
import EnzymeLoadingLean.S135Last

set_option Elab.async false

namespace EL.S135
open Finset EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters EL.KPStep

/-! ### the reachable ratios -/

theorem horig_InF (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (t : ℕ) (y : Row) (hy : y ∈ Horig n W t) : InF n t y := by
  intro u
  rw [Horig_eq] at hy
  have p1 := le_h (Ht n t) (Ht_ne n t) u y hy
  have s1 := prem_sided n hn t u
  unfold hT at s1; linarith

/-- |y₁ - y₂| ≤ X + Z -/
theorem inF_diff (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) : |y.1 - y.2| ≤ 2 * PiT n t - 1 := by
  have hs := XZ_sum n t
  have h1 := hy (1, -1); have h2 := hy (-1, 1)
  have e1 : FsE (XT n t) (ZT n t) (1, -1) = XT n t + ZT n t := by simp [FsE]
  have e2 : FsE (XT n t) (ZT n t) (-1, 1) = XT n t + ZT n t := by simp [FsE]
  simp only [ip, Fs] at h1 h2
  rw [show (-(1, -1) : Row) = (-1, 1) by simp, e1, e2] at h1
  rw [show (-(-1, 1) : Row) = (1, -1) by simp, e1, e2] at h2
  simp only [ite_self] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### the joint dead invariant -/

/-- the bound of |y₁ - y₂| + 1 of a dead prefix with the last stop tier τ -/
def Dd (n : ℕ → ℝ) (τ t : ℕ) : ℝ := (2 * n τ * Pi n τ + 1) * prI n (τ + 1) (t + 1)

def DeadJ (n : ℕ → ℝ) (t τ : ℕ) (y : Row) : Prop :=
  -y.1 ≤ Am n τ t ∧ y.1 ≤ Ap n τ t ∧ -y.2 ≤ Am n τ t ∧ y.2 ≤ Ap n τ t ∧ |y.1 - y.2| + 1 ≤ Dd n τ t

theorem Dd_ge (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (τ t : ℕ) : 2 ≤ Dd n τ t := by
  have h1 := hn τ
  have h2 : 1 ≤ Pi n τ := prI_ge_one n (n0' n hn) 0 τ
  have h3 := prI_ge_one n (n0' n hn) (τ + 1) (t + 1)
  unfold Dd; nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

theorem Dd_succ (n : ℕ → ℝ) (τ t : ℕ) (h : τ ≤ t) : Dd n τ (t + 1) = (n (t + 1) + 1) * Dd n τ t := by
  unfold Dd; rw [prI_succ n _ _ (by omega)]; ring

/-- one letter of a dead prefix: a stop at t + 1 or a step of the chains -/
theorem deadJ_step (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (y : Row) (hy : InF n t y) (d : LData)
    (hd : d ∈ xMaps ∨ (d ∈ cMaps ∧ ∃ τ ≤ t, DeadJ n t τ y)) :
    ∃ τ ≤ t + 1, DeadJ n (t + 1) τ ((vR d (n (t + 1))).1 + gR d (n (t + 1)) * y.1, (vR d (n (t + 1))).2 + gR d (n (t + 1)) * y.2) := by
  have hx := hn (t + 1)
  have hD := inF_diff n hn t y hy
  have hP := (XZ_bounds n hn t).1
  set x := n (t + 1) with hxd
  have eP : Dd n (t + 1) (t + 1) = 2 * x * PiT n t + 1 := by unfold Dd; rw [prI_self]; simp only [hxd]; unfold Pi PiT; ring
  have hD0 := abs_nonneg (y.1 - y.2)
  have aD := abs_le.1 hD
  have b1 := mul_le_mul_of_nonneg_left aD.1 (by linarith : 0 ≤ x)
  have b2 := mul_le_mul_of_nonneg_left aD.2 (by linarith : 0 ≤ x)
  have b3 : x * 2 ≤ x * PiT n t := mul_le_mul_of_nonneg_left hP (by linarith)
  rcases hd with hd | ⟨hd, τ, hτ, h1, h2, h3, h4, h5⟩
  · obtain ⟨r1, r2⟩ := coord_x n hn t y hy d hd
    have a1 := abs_le.1 r1; have a2 := abs_le.1 r2
    refine ⟨t + 1, le_rfl, ?_⟩
    unfold DeadJ; rw [Am_self, Ap_self, eP]
    refine ⟨by linarith [a1.1], a1.2, by linarith [a2.1], a2.2, ?_⟩
    simp only [xMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
    have : |(vR d x).1 + gR d x * y.1 - ((vR d x).2 + gR d x * y.2)| ≤ 2 * x * PiT n t := by
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vR, gR] <;> push_cast <;>
        rw [abs_le] <;> constructor <;> nlinarith
    linarith
  · by_cases hg : d.gn = 1
    · -- ratio n - 1: a stop
      have h : |(vR d x).1 + gR d x * y.1| ≤ sc n (t + 1) ∧ |(vR d x).2 + gR d x * y.2| ≤ sc n (t + 1) := by
        obtain ⟨⟨a1, a2⟩, ⟨c1, c2⟩⟩ := inF_coord n hn t y hy
        obtain ⟨-, -, -, -, -, hX⟩ := XZ_bounds n hn t
        have he := eps_bounds t
        have hsc : sc n (t + 1) = x * (XT n t + eps t) := by rw [sc_stop]; rfl
        obtain ⟨k1, k2⟩ := cMaps_CP d hd x
        have gg : gR d x = x - 1 := by
          simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg <;> simp [gR] <;> ring
        have s1 := stop_core x (XT n t) (eps t) 1 y.1 0 hx hX he.1 he.2 zero_le_one le_rfl (by linarith) (by linarith) _ _ (Or.inr ⟨gg, k1⟩)
        have s2 := stop_core x (XT n t) (eps t) 1 y.2 0 hx hX he.1 he.2 zero_le_one le_rfl (by linarith) (by linarith) _ _ (Or.inr ⟨gg, k2⟩)
        rw [hsc]
        exact ⟨abs_le.2 ⟨by linarith [s1.2], by linarith [s1.1]⟩, abs_le.2 ⟨by linarith [s2.2], by linarith [s2.1]⟩⟩
      have a1 := abs_le.1 h.1; have a2 := abs_le.1 h.2
      refine ⟨t + 1, le_rfl, ?_⟩
      unfold DeadJ; rw [Am_self, Ap_self, eP]
      refine ⟨by linarith [a1.1], a1.2, by linarith [a2.1], a2.2, ?_⟩
      have : |(vR d x).1 + gR d x * y.1 - ((vR d x).2 + gR d x * y.2)| ≤ 2 * x * PiT n t := by
        simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg <;> simp only [vR, gR] <;> push_cast <;>
          rw [abs_le] <;> constructor <;> nlinarith
      linarith
    · -- ratio -(n + 1) or -1: the chains go on
      refine ⟨τ, by omega, ?_⟩
      have hA := Am_ge n hn τ t; have hB := Ap_ge n hn τ t; have hDd := Dd_ge n hn τ t
      obtain ⟨⟨a1, a2⟩, ⟨b1', b2'⟩⟩ := inF_coord n hn t y hy
      have hX := (XZ_bounds n hn t).2.2.2.2.2
      have he := eps_bounds t
      obtain ⟨k1, k2⟩ := cMaps_CP d hd x
      have gg : gR d x ≠ x - 1 := by
        simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg <;> simp [gR] <;> intro h <;> linarith
      have s1 := (c_chain x (XT n t) (eps t) 1 y.1 0 hx hX he.1 he.2 zero_le_one le_rfl (by linarith) (by linarith) _ _
        (Am n τ t) (Ap n τ t) 0 k1 hA hB le_rfl (by linarith) (by linarith)).resolve_left (fun h => gg h.1)
      have s2 := (c_chain x (XT n t) (eps t) 1 y.2 0 hx hX he.1 he.2 zero_le_one le_rfl (by linarith) (by linarith) _ _
        (Am n τ t) (Ap n τ t) 0 k2 hA hB le_rfl (by linarith) (by linarith)).resolve_left (fun h => gg h.1)
      have aD' := abs_le.1 (by linarith : |y.1 - y.2| ≤ Dd n τ t - 1)
      have c7 := mul_le_mul_of_nonneg_left aD'.1 (by linarith : 0 ≤ x)
      have c8 := mul_le_mul_of_nonneg_left aD'.2 (by linarith : 0 ≤ x)
      have c9 := mul_le_mul_of_nonneg_left hDd (by linarith : 0 ≤ x)
      unfold DeadJ
      rw [Am_succ n τ t hτ, Ap_succ n τ t hτ, Dd_succ n τ t hτ]
      refine ⟨by linarith [s1.2], by linarith [s1.1], by linarith [s2.2], by linarith [s2.1], ?_⟩
      have key : |(vR d x).1 + gR d x * y.1 - ((vR d x).2 + gR d x * y.2)| ≤ (x + 1) * Dd n τ t - 1 := by
        generalize Dd n τ t = K at aD' c7 c8 c9 hDd ⊢
        clear s1 s2 k1 k2 h1 h2 h3 h4 h5 b1 b2 b3 aD hD hD0 a1 a2 b1' b2' hA hB
        simp only [cMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
        rw [abs_le]
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [vR, gR]; push_cast; constructor <;> nlinarith
        · simp only [vR, gR]; push_cast; constructor <;> nlinarith
        · simp at hg
        · simp only [vR, gR]; push_cast; constructor <;> nlinarith
        · simp at hg
        · simp only [vR, gR]; push_cast; constructor <;> nlinarith
        · simp only [vR, gR]; push_cast; constructor <;> nlinarith
      linarith

theorem dead_start (N a b : ℝ) (hN : 1 ≤ N) (h : (a = 0 ∧ b = 0) ∨ (a = N ∧ b = -N) ∨ (a = -N ∧ b = N)) :
    -a ≤ N ∧ a ≤ N ∧ -b ≤ N ∧ b ≤ N ∧ |a - b| + 1 ≤ 2 * N + 1 := by
  have : |a - b| ≤ 2 * N := by rw [abs_le]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **the joint dead invariant** -/
theorem dead_joint (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s ≤ ws.length, n s ≤ W) →
      pre n W F ws 1 = 1 → pre n W F ws 4 = 0 → pre n W F ws 7 = 0 →
      ∃ τ ≤ ws.length, DeadJ n ws.length τ (pre n W F ws 2, pre n W F ws 3)
  | [], _, _, hf, h4, h7 => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1 := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt (firstHint.getD i (9, 9)).2).1 (EL.PrefixKP.pt (firstHint.getD i (9, 9)).2).2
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
    have hn0 := hn 0
    interval_cases s
    · have hpi := hdead rfl
      have e2 := hv 2 (by norm_num) (by norm_num)
      have e3 := hv 3 (by norm_num) (by norm_num)
      simp only [flook, fspec] at e2 e3
      refine ⟨0, le_rfl, ?_⟩
      have eD : Dd n 0 0 = 2 * n 0 + 1 := by unfold Dd Pi; rw [prI_self, prI_self]; ring
      unfold DeadJ
      simp only [List.length_nil, Am_self, Ap_self, sc_zero]
      rw [e2, e3, eD]
      refine dead_start _ _ _ hn0 ?_
      interval_cases pi <;> simp [EL.PrefixKP.pt, ptsP, eval_aff]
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
      have hy : (pre n W F ws 2, pre n W F ws 3) ∈ Horig n W t := by
        rcases hU with ⟨-, -, -, e4⟩ | ⟨e1, -, -⟩
        · exact e4
        · rw [hf0] at e1; norm_num at e1
      have hI := horig_InF n hn W t _ hy
      interval_cases s
      · obtain ⟨k1, p1⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        have hk4 : pre n W F ws 4 = 0 := by
          have := congrArg Prod.fst k1
          simp only [kT, step] at this
          rw [← hcol 4 (by norm_num) (by norm_num), h4] at this; linarith
        have hp7 : pre n W F ws 7 = 0 := by
          have := congrArg Prod.fst p1
          simp only [pT, step] at this
          rw [← hcol 7 (by norm_num) (by norm_num), h7] at this; linarith
        exact deadJ_step n hn t _ hI d (Or.inr ⟨hX3.2 rfl, dead_joint n hn W F hF ws hws' hnW' hf0 hk4 hp7⟩)
      · exfalso
        have := congrArg Prod.fst (nxt_C1 d (n (t + 1)) W (pre n W F ws)).1
        simp only [kT] at this
        rw [← hcol 4 (by norm_num) (by norm_num), h4, hf0] at this; norm_num at this
      · exfalso
        have := congrArg Prod.fst (nxt_FC d (n (t + 1)) W (pre n W F ws)).2
        simp only [pT] at this
        rw [← hcol 7 (by norm_num) (by norm_num), h7, hf0] at this; norm_num at this
      · exact deadJ_step n hn t _ hI d (Or.inl (hX3.1 rfl))

/-! ### the product of the chain bounds -/

/-- V ≤ X, D - V ≤ X and V (D - V) ≤ X Z for V = Am, Ap, with D = Dd - 1 -/
theorem chain_prod (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (τ t : ℕ) (h : τ ≤ t) :
    Am n τ t ≤ XT n t ∧ Ap n τ t ≤ XT n t ∧ 0 ≤ Dd n τ t - 1 - Ap n τ t ∧ Dd n τ t - 1 - Ap n τ t ≤ XT n t ∧
      Ap n τ t * (Dd n τ t - 1 - Ap n τ t) ≤ XT n t * ZT n t ∧ (Even t → Dd n τ t - 1 - Ap n τ t ≤ ZT n t) := by
  have h0 := n0' n hn
  have hso := same_oth n t (τ + 1) (t + 1) (by omega)
  have hOE := odd_even n (τ + 1) (t + 1) (by omega)
  have hO := odd0 n hn (τ + 1) (t + 1); have hE := even0 n hn (τ + 1) (t + 1)
  have hp := prI_ge_one n h0 (τ + 1) (t + 1)
  have eX := XT_split n τ t h; have eZ := ZT_split n τ t h
  have hXc := XT_cd n τ; have hZc := ZT_cd n τ
  have hPi : Pi n τ = c n τ + d n τ := by unfold c; ring
  have hc1 := (cd_bounds n hn τ).1
  have hd0 := d_nonneg n hn τ
  have hx := hn τ
  have he := eps_bounds τ
  set p := prI n (τ + 1) (t + 1)
  -- D - Ap = n c p + same
  have e2 : Dd n τ t - 1 - Ap n τ t = n τ * c n τ * p + WSI n (sameW n t) (τ + 1) (t + 1) := by
    unfold Dd Ap sc; rw [hPi]; linarith
  have e3 : Am n τ t = n τ * (c n τ + 2 * d n τ) * p + WSI n (sameW n t) (τ + 1) (t + 1) := by unfold Am sc; ring
  have e4 : Ap n τ t = n τ * (c n τ + 2 * d n τ) * p + WSI n (othW n t) (τ + 1) (t + 1) := by unfold Ap sc; ring
  rw [e2, e3, e4]
  set O := WSI n (oddW n) (τ + 1) (t + 1); set E := WSI n (evenW n) (τ + 1) (t + 1)
  set x := n τ; set C := c n τ; set D := d n τ
  have hxCp : 0 ≤ x * C * p := by positivity
  have hxDp : 0 ≤ x * D * p := by positivity
  -- the two orders of the sums
  have main : ∀ S S' : ℝ, ((S = O ∧ S' = E) ∨ (S = E ∧ S' = O)) →
      x * (C + 2 * D) * p + S ≤ XT n t ∧ (x * (C + 2 * D) * p + S) * (x * C * p + S') ≤ XT n t * ZT n t := by
    intro S S' hS
    have hS0 : 0 ≤ S ∧ 0 ≤ S' ∧ S + S' = p - 1 := by rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption, by linarith⟩
    have hX0 : 0 ≤ XT n t := by linarith [(XZ_bounds n hn t).2.2.2.2.2]
    have hZ0 := (XZ_bounds n hn t).2.2.1
    rcases Nat.eq_zero_or_pos τ with h00 | hpos
    · -- τ = 0: c = 1, d = 0
      have hC : C = 1 ∧ D = 0 := by simp only [C, D]; rw [h00]; simp [c, d, Pi, prI_self]
      have he1 : eps τ = 1 := by rw [h00]; simp [eps]
      rw [he1, hC.1, hC.2] at hXc
      rw [he1, hC.1] at hZc
      have eX' : XT n t = (x + 1) * p + O := by rw [eX, hXc]; ring
      have eZ' : ZT n t = x * p + E := by rw [eZ, show ZT n τ = x by linarith]
      rw [hC.1, hC.2, eX', eZ']
      rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by linarith, mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)⟩
      · refine ⟨by linarith, ?_⟩
        rw [mul_comm ((x + 1) * p + O)]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    · -- the first factor ≤ X, the second ≤ Z (or C = 1 at odd τ)
      have hd1 : 1 ≤ D := (cd_bounds n hn τ).2.resolve_left (by omega)
      have hCp : p ≤ C * p := by nlinarith
      have hDp : p ≤ D * p := by nlinarith
      have hX' : x * (C + 2 * D) * p + S ≤ XT n t := by
        rw [eX, hXc]
        have : 0 ≤ eps τ * p := mul_nonneg he.1 (by linarith)
        linarith [show ((x + 1) * (C + 2 * D) - (1 - eps τ)) * p = x * (C + 2 * D) * p + C * p + 2 * (D * p) - p + eps τ * p by ring]
      have hZ' : x * C * p + S' ≤ ZT n t := by
        have eZc : ZT n τ = (x + 1) * C - eps τ := by linarith
        rw [eZ, eZc]
        rcases Nat.even_or_odd τ with hev | hod
        · have he1 : eps τ = 1 := by simp [eps, hev]
          have hC2 : 2 ≤ C := by
            obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
            have hk : Odd k := by rcases Nat.even_or_odd k with h | h; exact absurd hev (Nat.not_even_iff_odd.2 h.add_one); exact h
            show 2 ≤ c n (k + 1)
            rw [c_succ, Odd.neg_one_pow hk]; have := (cd_bounds n hn k).1; have := hn k; nlinarith
          have q2 : 2 * p ≤ C * p := mul_le_mul_of_nonneg_right hC2 (by linarith)
          rw [he1]; linarith [show ((x + 1) * C - 1) * p = x * C * p + C * p - p by ring]
        · have he1 : eps τ = 0 := by simp [eps, Nat.not_even_iff_odd.2 hod]
          rw [he1]; linarith [show ((x + 1) * C - 0) * p = x * C * p + C * p by ring]
      exact ⟨hX', mul_le_mul hX' hZ' (by linarith) hX0⟩
  have m1 := main _ _ (Or.inl ⟨rfl, rfl⟩); have m2 := main _ _ (Or.inr ⟨rfl, rfl⟩)
  have hsub : ∀ S, x * C * p + S ≤ x * (C + 2 * D) * p + S := fun S => by
    linarith [show x * (C + 2 * D) * p = x * C * p + 2 * (x * D * p) by ring]
  rcases so_cases n hn t with ⟨h1, h2, hev⟩ | ⟨h1, h2, hod⟩
  · rw [h1, h2]
    refine ⟨m2.1, m1.1, by positivity, le_trans (hsub _) m2.1, m1.2, fun _ => ?_⟩
    have hz : x * C ≤ ZT n τ := by linarith [show (x + 1) * C = x * C + C by ring, he.2]
    rw [eZ]; linarith [mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ p)]
  · rw [h1, h2]
    exact ⟨m1.1, m2.1, by positivity, le_trans (hsub _) m1.1, m2.2, fun he => absurd hod (Nat.not_odd_iff_even.2 he)⟩

/-! ### the K and P rows, with the size of the lead -/

/-- the bounds of a K triple (c, D₁, D₂) (or of a mirrored P triple) at a tier with X = X_t -/
def Kq (X W f : ℝ) (v : Tri) : Prop :=
  0 ≤ v.2.1 ∧ |v.2.2| * (W - X) ≤ X * v.2.1 ∧ |v.1| * (W - X) ≤ v.2.1 ∧ (v = (0, 0, 0) ∨ f = 0 ∨ W - X ≤ v.2.1)

theorem kq_zero (X W f : ℝ) : Kq X W f (0, 0, 0) := ⟨le_rfl, by simp, by simp, Or.inl rfl⟩

/-- an entry (f, (W + a) f + g y₁, b f + g y₂) with |a + g y₁|, |b + g y₂| ≤ X -/
theorem kq_entry (X W a b : ℝ) (hX : 1 ≤ X) (hW : 4 * X ≤ W) (ha : |a| ≤ X) (hb : |b| ≤ X) : Kq X W 1 (1, W + a, b) := by
  have a1 := abs_le.1 ha
  have hD : W - X ≤ W + a := by linarith
  refine ⟨by simp only; linarith, ?_, ?_, Or.inr (Or.inr hD)⟩
  · have e1 := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ W - X)
    have e2 := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ X)
    simp only; linarith
  · simp only [abs_one, one_mul]; exact hD

theorem kq_carrier (X X' W f g a b x : ℝ) (hx : 1 ≤ x) (hX : 1 ≤ X) (hX' : (x + 1) * X ≤ X') (hW : 4 * X' ≤ W)
    (hg : g ≤ x - 1) (ha : |a| ≤ x) (hb : |b| ≤ x) (v : Tri) (hv : Kq X W f v) :
    Kq X' W f (step W (.carrier g a b x) v) := by
  obtain ⟨c, D1, D2⟩ := v
  obtain ⟨h0, h1, h2, h3⟩ := hv
  simp only at h0 h1 h2 h3
  have hxX : x ≤ X' := by nlinarith
  have hXX : X ≤ X' := by nlinarith
  have hV : 0 < W - X := by linarith
  have hG : 0 ≤ W - g := by linarith
  -- |c| ≤ D₁ / (W - X), the cross terms
  have hc1 : x * |c| ≤ D1 := by
    have : x * |c| * (W - X) ≤ D1 * (W - X) := by
      have q1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x)
      have q2 := mul_le_mul_of_nonneg_right (by linarith : x ≤ W - X) h0
      linarith
    exact le_of_mul_le_mul_right this hV
  have hac : |a * c| ≤ D1 := by rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hc1
  have hbc : |b * c| * (W - X) ≤ x * D1 := by
    rw [abs_mul]
    have q1 := mul_le_mul_of_nonneg_right hb (abs_nonneg c)
    have q2 := mul_le_mul_of_nonneg_right q1 hV.le
    have q3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x)
    linarith
  have hac' := abs_le.1 hac
  have hD1 : (W - g - 1) * D1 ≤ (W - g) * D1 - a * c := by linarith [show (W - g - 1) * D1 = (W - g) * D1 - D1 by ring]
  have hgrow : D1 ≤ (W - g) * D1 - a * c := by
    have : 1 * D1 ≤ (W - g - 1) * D1 := mul_le_mul_of_nonneg_right (by linarith) h0
    linarith
  refine ⟨by simp only [step]; linarith, ?_, ?_, ?_⟩
  · simp only [step]
    have t1 : |(W - g) * D2 - b * c| ≤ (W - g) * |D2| + |b * c| := by
      have := abs_sub ((W - g) * D2) (b * c); rw [abs_mul, abs_of_nonneg hG] at this; exact this
    have t2 := mul_le_mul_of_nonneg_right t1 hV.le
    have t3 := mul_le_mul_of_nonneg_left h1 hG
    have t4 : |(W - g) * D2 - b * c| * (W - X') ≤ |(W - g) * D2 - b * c| * (W - X) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have t5 := mul_le_mul_of_nonneg_left hD1 (by linarith : 0 ≤ X')
    have t6 : (W - g) * X + x ≤ X' * (W - g - 1) := by
      have u1 : X * (x * (W - g)) + X * (W - g) ≤ X' * (W - g) := by
        have := mul_le_mul_of_nonneg_right hX' hG; linarith
      have u2 : 2 * X' ≤ X * (x * (W - g)) := by
        have v1 : 2 * X' ≤ W - g := by linarith
        have v2 : 1 * (W - g) ≤ x * (W - g) := mul_le_mul_of_nonneg_right hx hG
        have v3 : 1 * (x * (W - g)) ≤ X * (x * (W - g)) := mul_le_mul_of_nonneg_right hX (by linarith)
        linarith
      linarith
    have t7 := mul_le_mul_of_nonneg_right t6 h0
    linarith
  · simp only [step, abs_neg]
    have : |c| * (W - X') ≤ |c| * (W - X) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  · rcases h3 with h | h | h
    · left; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [step]
    · exact Or.inr (Or.inl h)
    · right; right; simp only [step]; linarith

set_option maxHeartbeats 1000000 in
/-- **the K and P rows of a prefix** -/
theorem kp_quant (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s ≤ ws.length, 4 * XT n s ≤ W) →
      Kq (XT n ws.length) W (pre n W F ws 1) (kT (pre n W F ws)) ∧ Kq (XT n ws.length) W (pre n W F ws 1) (pT (pre n W F ws))
  | [], _, hX4 => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1 := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt (firstHint.getD i (9, 9)).2).1 (EL.PrefixKP.pt (firstHint.getD i (9, 9)).2).2
          (firstHint.getD i (9, 9)).1) y) := by
      intro y h1 h9
      simp only [pre, show lev1 y = true by simp [lev1]; omega, if_true]
      exact row_sound _ _ hrow _ _ y h1 h9
    have hkp : ((firstHint.getD i (9, 9)).1 = 1 → (firstHint.getD i (9, 9)).2 = 3 ∨ (firstHint.getD i (9, 9)).2 = 5 ∨
        (firstHint.getD i (9, 9)).2 = 7) ∧ ((firstHint.getD i (9, 9)).1 = 2 → (firstHint.getD i (9, 9)).2 = 4 ∨
        (firstHint.getD i (9, 9)).2 = 6 ∨ (firstHint.getD i (9, 9)).2 = 8) := by
      have hm : firstHint.getD i (9, 9) ∈ firstHint := by
        rw [List.getD_eq_getElem _ _ (by rw [hfa.2.2]; exact hi)]; exact List.getElem_mem _
      have := List.all_eq_true.1 first_kp_ok _ hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
      exact ⟨fun h => this.1.resolve_left (fun h' => h' h), fun h => this.2.resolve_left (fun h' => h' h)⟩
    generalize hq : firstHint.getD i (9, 9) = q at hv hs hp hkp
    obtain ⟨s, pi⟩ := q
    simp only at hv hs hp hkp
    have hX0 := hX4 0 (by simp)
    have hn0 := hn 0
    have eX : XT n 0 = n 0 + 1 := (XZ_init n).2.1
    rw [List.length_nil, eX]; rw [eX] at hX0
    have hk : kT (pre n W (TierDB.firstL.getD i []) []) = (Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 4),
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 5),
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 6)) := by
      simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
        hv 6 (by norm_num) (by norm_num)]
    have hp' : pT (pre n W (TierDB.firstL.getD i []) []) = (Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 7),
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 9),
        Poly.eval (xs (n 0) W) (flook (fspec (EL.PrefixKP.pt pi).1 (EL.PrefixKP.pt pi).2 s) 8)) := by
      simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
        hv 9 (by norm_num) (by norm_num)]
    have hf := hv 1 le_rfl (by norm_num)
    rw [hk, hp', hf]
    have ent : ∀ a b : ℝ, |a| ≤ n 0 + 1 → |b| ≤ n 0 + 1 → Kq (n 0 + 1) W 1 (1, W + a, b) :=
      fun a b ha hb => kq_entry _ _ _ _ (by linarith) hX0 ha hb
    have one : Kq (n 0 + 1) W 0 (0, 1, 0) := ⟨by simp, by simp; linarith, by simp, Or.inr (Or.inl rfl)⟩
    have ab : ∀ a : ℝ, -(n 0 + 1) ≤ a → a ≤ n 0 + 1 → |a| ≤ n 0 + 1 := fun a h1 h2 => abs_le.2 ⟨h1, h2⟩
    interval_cases s
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst] <;> exact kq_zero _ _ _
    · rcases hkp.1 rfl with rfl | rfl | rfl <;> simp [flook, fspec, Poly.eval_append, eval_Wp, eval_cst, EL.PrefixKP.pt, ptsP,
        eval_aff, Poly.eval] <;> refine ⟨?_, kq_zero _ _ _⟩ <;>
        first | (refine ent _ _ (ab _ ?_ ?_) (ab _ ?_ ?_) <;> linarith) |
          (have h := ent 0 0 (ab _ (by linarith) (by linarith)) (ab _ (by linarith) (by linarith)); simpa using h)
    · rcases hkp.2 rfl with rfl | rfl | rfl <;> simp [flook, fspec, Poly.eval_append, eval_Wp, eval_cst, EL.PrefixKP.pt, ptsP,
        eval_aff, Poly.eval] <;> refine ⟨kq_zero _ _ _, ?_⟩ <;>
        first | (refine ent _ _ (ab _ ?_ ?_) (ab _ ?_ ?_) <;> linarith) |
          (have h := ent 0 0 (ab _ (by linarith) (by linarith)) (ab _ (by linarith) (by linarith)); simpa using h)
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst] <;> first | exact kq_zero _ _ _ | exact one
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst] <;> first | exact kq_zero _ _ _ | exact one
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst] <;> first | exact kq_zero _ _ _ | exact one
  | M :: ws, hws, hX4 => by
    set t := ws.length with htdef
    have hlen : (M :: ws).length = t + 1 := by simp [htdef]
    have hws' : ∀ M' ∈ ws, M' ∈ TierDB.midL := fun M' h => hws M' (List.mem_cons_of_mem _ h)
    have hX4' : ∀ s ≤ t, 4 * XT n s ≤ W := fun s hs => hX4 s (by simp [hlen]; omega)
    obtain ⟨ihK, ihP⟩ := kp_quant n hn W F hF ws hws' hX4'
    have hPX : ∀ s, PiT n s ≤ XT n s := fun s => (XZ_bounds n hn s).2.1
    have hnP : ∀ s, n s ≤ PiT n s := fun s => by
      have : PiT n s = (n s + 1) * Pi n s := by unfold PiT Pi; rw [prI_succ n 0 s (by omega)]; ring
      rw [this]; have := prI_ge_one n (n0' n hn) 0 s; have := hn s; unfold Pi; nlinarith
    have hinv := prefix_inv n hn W (2 * PiT n t - 2) 1 le_rfl F hF ws hws'
      (fun s hs => by have := PiT_mono n hn s t hs; linarith)
      (fun s hs => by have := hX4' s hs; have := hPX s; have := hnP s; have := hn s; linarith)
    have hU := hinv.1
    have hnt := hn (t + 1)
    have h4 := hX4 (t + 1) (by simp [hlen])
    have hXt := (XZ_bounds n hn t).2.2.2.2.2
    have hXs : (n (t + 1) + 1) * XT n t ≤ XT n (t + 1) := by
      rw [XT_next]; have := mul_nonneg (by linarith : 0 ≤ n (t + 1)) (eps_bounds t).1; linarith
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have h1 := List.all_eq_true.1 mid_all i (List.mem_range.2 hi)
    unfold midOK1 at h1
    rw [hlen]
    generalize hq : midHint.lookup i = q at h1
    cases q with
    | none =>
      have hz : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y = 0 := by
        intro y hy1 hy9
        rw [pre_cons n W F _ ws (fun _ _ => 0) (fun x y' _ _ _ _ => ev_zero_lev11 _ h1 _ _ _ _ (by simp [lev1]; omega)
          (by simp [lev1]; omega)) y hy1 hy9]
        simp [nxt]
      constructor
      · simp only [kT]; rw [hz 4 (by norm_num) (by norm_num), hz 5 (by norm_num) (by norm_num),
          hz 6 (by norm_num) (by norm_num)]; exact kq_zero _ _ _
      · simp only [pT]; rw [hz 7 (by norm_num) (by norm_num), hz 8 (by norm_num) (by norm_num),
          hz 9 (by norm_num) (by norm_num)]; exact kq_zero _ _ _
    | some q =>
      obtain ⟨di, s⟩ := q
      have hX3 := hint_X i hi di s hq
      have hS3 := hint_S i hi di s hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
      obtain ⟨⟨⟨⟨⟨hdi, hs⟩, hdm⟩, hbl⟩, hbox⟩, hcar⟩ := h1
      set d := dOf di
      have hE := fun x y h1 h2 h3 h4 => ev_Emat _ d s hdm hbl (n (t + 1)) W x y h1 h2 h3 h4
      have hcol : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y =
          nxt (Emat d s (n (t + 1)) W) (pre n W F ws) y := pre_cons n W F _ ws _ hE
      have hkT : kT (pre n W F (TierDB.midL.getD i [] :: ws)) = kT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [kT]; rw [hcol 4 (by norm_num) (by norm_num), hcol 5 (by norm_num) (by norm_num),
          hcol 6 (by norm_num) (by norm_num)]
      have hpT : pT (pre n W F (TierDB.midL.getD i [] :: ws)) = pT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [pT]; rw [hcol 7 (by norm_num) (by norm_num), hcol 8 (by norm_num) (by norm_num),
          hcol 9 (by norm_num) (by norm_num)]
      have hf1 : pre n W F (TierDB.midL.getD i [] :: ws) 1 = pre n W F ws 1 := by
        rw [hcol 1 le_rfl (by norm_num)]; exact (nxt_U d s (n (t + 1)) W (pre n W F ws) hs).1
      rw [hkT, hpT, hf1]
      -- an entry: the two coordinates of a stop, one of them moved by 1
      have entry : ∀ d' ∈ xMaps, ∀ (y : Row), y ∈ Horig n W t →
          |(vR d' (n (t + 1))).1 + gR d' (n (t + 1)) * y.1| + 1 ≤ XT n (t + 1) ∧
          |(vR d' (n (t + 1))).2 + gR d' (n (t + 1)) * y.2| + 1 ≤ XT n (t + 1) := by
        intro d' hd' y hy
        obtain ⟨r1, r2⟩ := coord_x n hn t y (horig_InF n hn W t y hy) d' hd'
        have hsc : sc n (t + 1) + 1 ≤ XT n (t + 1) := by
          rw [sc_stop, XT_next]; unfold eps; split_ifs <;> linarith
        exact ⟨by linarith, by linarith⟩
      interval_cases s
      · obtain ⟨k1, p1⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        obtain ⟨c1, c2⟩ := cMaps_CP d (hX3.2 rfl) (n (t + 1))
        have hg : gR d (n (t + 1)) ≤ n (t + 1) - 1 := by
          rcases c1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
        rw [k1, p1]
        exact ⟨kq_carrier _ _ _ _ _ _ _ _ hnt hXt hXs h4 hg (CP_abs hnt c1) (CP_abs hnt c2) _ ihK,
          kq_carrier _ _ _ _ _ _ _ _ hnt hXt hXs h4 hg (CP_abs hnt c2) (CP_abs hnt c1) _ ihP⟩
      · obtain ⟨k1, p1⟩ := nxt_C1 d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]
        refine ⟨?_, kq_zero _ _ _⟩
        rcases hU with ⟨e1, -, -, e4⟩ | ⟨e1, e2, e3⟩
        · obtain ⟨ev, eg⟩ := subA_v d (n (t + 1))
          obtain ⟨r1, r2⟩ := entry _ (hS3.1 rfl) _ e4
          rw [e1, eg]
          have q1 : (vR d (n (t + 1))).1 = (vR (subA d) (n (t + 1))).1 + 1 := by rw [ev]
          have q2 : (vR d (n (t + 1))).2 = (vR (subA d) (n (t + 1))).2 := by rw [ev]
          have := kq_entry (XT n (t + 1)) W ((vR (subA d) (n (t + 1))).1 + gR (subA d) (n (t + 1)) * pre n W F ws 2 + 1)
            ((vR (subA d) (n (t + 1))).2 + gR (subA d) (n (t + 1)) * pre n W F ws 3) (XZ_bounds n hn (t + 1)).2.2.2.2.2 h4
            (by have := abs_add_le ((vR (subA d) (n (t + 1))).1 + gR (subA d) (n (t + 1)) * pre n W F ws 2) 1
                rw [abs_one] at this; linarith) (by linarith)
          rw [q1, q2]; convert this using 3 <;> ring
        · rw [e1, e2, e3]; simp only [mul_zero, add_zero]; exact kq_zero _ _ _
      · obtain ⟨k1, p1⟩ := nxt_FC d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]
        refine ⟨kq_zero _ _ _, ?_⟩
        rcases hU with ⟨e1, -, -, e4⟩ | ⟨e1, e2, e3⟩
        · obtain ⟨ev, eg⟩ := subB_v d (n (t + 1))
          obtain ⟨r1, r2⟩ := entry _ (hS3.2 rfl) _ e4
          rw [e1, eg]
          have q1 : (vR d (n (t + 1))).1 = (vR (subB d) (n (t + 1))).1 := by rw [ev]
          have q2 : (vR d (n (t + 1))).2 = (vR (subB d) (n (t + 1))).2 + 1 := by rw [ev]
          have := kq_entry (XT n (t + 1)) W ((vR (subB d) (n (t + 1))).2 + gR (subB d) (n (t + 1)) * pre n W F ws 3 + 1)
            ((vR (subB d) (n (t + 1))).1 + gR (subB d) (n (t + 1)) * pre n W F ws 2) (XZ_bounds n hn (t + 1)).2.2.2.2.2 h4
            (by have := abs_add_le ((vR (subB d) (n (t + 1))).2 + gR (subB d) (n (t + 1)) * pre n W F ws 3) 1
                rw [abs_one] at this; linarith) (by linarith)
          rw [q1, q2]; convert this using 3 <;> ring
        · rw [e1, e2, e3]; simp only [mul_zero, add_zero]; exact kq_zero _ _ _
      · obtain ⟨k1, p1⟩ := nxt_X d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]; exact ⟨kq_zero _ _ _, kq_zero _ _ _⟩

end EL.S135
