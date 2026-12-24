/-
  Phase 34: Step 1 of Proposition S139 (closed words that rise at tier 0): for every start (23 two-variable first
  generators), every prefix of length m + 2 and every last generator of Step 1 (the 29 level-2 last generators other
  than 175, 181, 247, 255), the non-KP terms of the value are ≥ 0 (`S139_step1`, T = m + 4 ≥ 4, W ≥ W*).

  Route: the level-2 prefix is zero or alive with one affine map y ↦ G y + w and the sided invariant (`lev2_inv`);
  a start ratio Y₀ in the body of the tier 0 (`start_ratio`) gives the ratio G Y₀ + w in the body of the cut
  L - 1 = m + 2 (`ratio_body`), and the non-KP value is t_f + t_U·Y (`kp_ratio`; a split start: one ratio per row,
  the KU and PU parts separately).  Every Step 1 vector lies in the cone of 12 vectors (6 certified at the cut L - 1
  and their mirrors, `cone_C1F`, `memC_C1F`), or has t_U = 0 and t_f ≥ 0.  The Kronecker domain
  Dom(n₀, 1, c, W) follows from β₀ ≥ 4 n₀ (c + 2) + c + 1 (`dom_S139`).
-/
import EnzymeLoadingLean.S139Step1Def
import EnzymeLoadingLean.S139Step1CertA
import EnzymeLoadingLean.S139Step1CertB
import EnzymeLoadingLean.S136

set_option Elab.async false

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139D EL.Cones EL.Support EL.S64 EL.Path EL.PrefixKP EL.S91U
open Finset

/-! ### the checks -/

set_option maxRecDepth 100000 in
theorem start_all : EL.S139D.starts.all startOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ctri_all : (List.range ctris.length).all ctriOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_all : EL.S139D.starts.all (fun i => EL.S139D.lasts.all (fun k => pairOK i k)) = true := by
  decide +kernel

/-! ### the Kronecker domain -/

theorem dom_S139 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    Dom (n 0) 1 (n (m + 3)) W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hb := beta_le_W n hn m W hW 0 (by omega)
  have hc0 : c n 0 = 1 := by simp [c, Pi, d, prI_self]
  have hd0 : d n 0 = 0 := by simp [d]
  have hM : 4 ≤ M n (m + 3) 0 := by
    unfold M
    rw [show (0 : ℕ) + 1 = 1 from rfl, prI_succ n 1 (m + 2) (by omega), prI_succ n 1 (m + 1) (by omega)]
    have := prI_ge_one n h0 1 (m + 1)
    have e1 := hn (m + 1); have e2 := hn (m + 2)
    nlinarith [mul_le_mul this (by linarith : (2 : ℝ) ≤ n (m + 1) + 1) (by norm_num) (by linarith)]
  have hS : n (m + 2) * (n (m + 3) + 1) ≤
      ∑ j ∈ Ico (0 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) := by
    have hmem : m + 2 ∈ Ico (0 + 1) (m + 3) := by simp
    have hterm : n (m + 2) * (if (m + 2) % 2 = (m + 3 - 1) % 2 then P n (m + 3) (m + 2 + 1) else M n (m + 3) (m + 2))
        = n (m + 2) * (n (m + 3) + 1) := by
      rw [if_pos (by omega)]
      unfold P; rw [show m + 2 + 1 = m + 3 from rfl, prI_succ n (m + 3) (m + 3) le_rfl, prI_self]; ring
    rw [← hterm]
    refine Finset.single_le_sum (f := fun j => n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1)
      else M n (m + 3) j)) (fun j _ => ?_) hmem
    apply mul_nonneg (h0 j); split_ifs
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
  unfold beta at hb
  rw [hc0, hd0] at hb
  have hn0 := hn 0; have hc := hn (m + 3); have hbb := hn (m + 2)
  refine ⟨hn0, le_rfl, hc, ?_⟩
  have e1 : 4 * n 0 * (n (m + 3) + 2) ≤ n 0 * (1 * M n (m + 3) 0 * (n (m + 3) + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hM (mul_nonneg (h0 0) (by linarith : (0 : ℝ) ≤ n (m + 3) + 2))]
  nlinarith

/-! ### the start ratios -/

noncomputable def ratioY (a W : ℝ) (q : Poly × Poly × Poly) : Row :=
  (Poly.eval (xs a W) q.2.1 / Poly.eval (xs a W) q.1, Poly.eval (xs a W) q.2.2 / Poly.eval (xs a W) q.1)

theorem evR_fT (a b c W : ℝ) (i y : Nat) : evR (yv a b c W) (fT i y) = ev (TierDB.firstL.getD i []) a W 1 y := by
  simp only [fT, evR, yv0, ev]

theorem evR_gT (a b c W : ℝ) (k x : Nat) : evR (yv a b c W) (gT k x) = ev (TierDB.lastL.getD k []) c W x 19 := by
  simp only [gT, evR, yv2, ev]

theorem F0_ray (a : ℝ) (r : Fin 8) : Fs false (a + 1) a (ray r) = Poly.eval (xs a 0) (F0P r.val) := by
  fin_cases r <;> simp [Fs, FsE, ray, rayZ, F0P, eval_aff] <;> norm_num <;> ring

theorem ratio_sound (i s : Nat) (q : Poly × Poly × Poly) (h : ratioOK i s q = true) (a c W : ℝ) (hD : Dom a 1 c W) :
    (∀ u, ip u (ratioY a W q) ≤ Fs false (a + 1) a u) ∧
      ev (TierDB.firstL.getD i []) a W 1 (s + 2) = ev (TierDB.firstL.getD i []) a W 1 (s + 1) * (ratioY a W q).1 -
        ev (TierDB.firstL.getD i []) a W 1 s * (ratioY a W q).2 := by
  simp only [ratioOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hp, he1⟩, he2⟩, hr⟩ := h
  set D := Poly.eval (xs a W) q.1
  set P1 := Poly.eval (xs a W) q.2.1
  set P2 := Poly.eval (xs a W) q.2.2
  have hD0 := posA_sound _ hp a 1 c W hD
  simp only [evR, yv0] at hD0
  have e1 := chkA_sound _ he1 a 1 c W hD
  have e2 := chkA_sound _ he2 a 1 c W hD
  simp only [evR, negE, yv0, yv3, ev_cP, evR_fT] at e1 e2
  push_cast at e1 e2
  refine ⟨?_, ?_⟩
  · intro u
    have hc : ConeLin (fun u => ip u (ratioY a W q)) := by
      have := ip_coneLin (ratioY a W q); intro k α β hα hβ
      simp only [ip_comm _ (ratioY a W q)]; exact this k α β hα hβ
    refine ray_reduce (fun u => ip u (ratioY a W q)) _ hc (Fs_coneLin false _ _) (fun r => ?_) u
    have h1 := chkA_sound _ (hr r.val r.isLt) a 1 c W hD
    simp only [evR, negE, yv0, yv3, ev_cP, rayP, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at h1
    push_cast at h1
    rw [F0_ray]
    have hF : Poly.eval (xs a 0) (F0P r.val) = Poly.eval (xs a W) (F0P r.val) := by
      unfold F0P; split_ifs <;> simp [eval_aff]
    rw [hF]
    simp only [ip, ratioY, ray]
    rw [show ((rayZ r).1 : ℝ) * (P1 / D) + (rayZ r).2 * (P2 / D) = ((rayZ r).1 * P1 + (rayZ r).2 * P2) / D by
      field_simp]
    rw [div_le_iff₀ hD0]; linarith
  · simp only [ratioY]
    field_simp
    linarith

theorem start_ratio (i : Nat) (hi : i ∈ EL.S139D.starts) (a c W : ℝ) (hD : Dom a 1 c W) :
    ∃ YK YP : Row, (∀ u, ip u YK ≤ Fs false (a + 1) a u) ∧ (∀ u, ip u YP ≤ Fs false (a + 1) a u) ∧
      ev (TierDB.firstL.getD i []) a W 1 12 =
        ev (TierDB.firstL.getD i []) a W 1 11 * YK.1 - ev (TierDB.firstL.getD i []) a W 1 10 * YK.2 ∧
      ev (TierDB.firstL.getD i []) a W 1 15 =
        ev (TierDB.firstL.getD i []) a W 1 14 * YP.1 - ev (TierDB.firstL.getD i []) a W 1 13 * YP.2 ∧
      (splitStarts.contains i = false → YK = YP) := by
  have h := List.all_eq_true.1 start_all i hi
  simp only [startOK] at h
  cases hq : rHint.find? (fun q => q.1 == i) with
  | none => rw [hq] at h; simp at h
  | some q =>
    rw [hq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨r1, s1⟩ := ratio_sound i 10 q.2.1 h1 a c W hD
    obtain ⟨r2, s2⟩ := ratio_sound i 13 q.2.2 h2 a c W hD
    refine ⟨ratioY a W q.2.1, ratioY a W q.2.2, r1, r2, s1, s2, fun hs => ?_⟩
    rcases h3 with h3 | h3
    · rw [hs] at h3; exact absurd h3 (by decide)
    · rw [h3]

/-! ### the cone -/

noncomputable def cv (j m : Nat) (a b c W : ℝ) : ℝ := Poly.eval (v3 a b c W) (cvP j m)

theorem evR_cvT (a b c W : ℝ) (j m : Nat) : evR (yv a b c W) (cvT j m) = cv j m a b c W := by
  simp only [cvT, evR, yv3, cv]

theorem certN_all (j : Nat) (hj : j < 6) : certsOKN (cvD j) (cCs.getD j []) = true := by
  interval_cases j
  · exact certN_0
  · exact certN_1
  · exact certN_2
  · exact certN_3
  · exact certN_4
  · exact certN_5

theorem v3_v4 (a b c W : ℝ) : v3 a b c W = EL.U44.v4 a b c W := by funext j; simp only [v3, EL.U44.v4]

/-- (C1) on the sided body of the cut L - 1 of the 12 cone vectors -/
theorem cone_C1F (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (j : Nat)
    (hj : j < 12) :
    C1F n (m + 2) (cv j 0 (n 0) 1 (n (m + 3)) W) (cv j 1 (n 0) 1 (n (m + 3)) W) (cv j 2 (n 0) 1 (n (m + 3)) W) := by
  have base : ∀ j < 6, C1F n (m + 2) (cv j 0 (n 0) 1 (n (m + 3)) W) (cv j 1 (n 0) 1 (n (m + 3)) W)
      (cv j 2 (n 0) 1 (n (m + 3)) W) := by
    intro j hj
    have := C1F_of_certsN (cvD j) (cCs.getD j []) (certN_all j hj) n hn m W hW
    simpa only [cv, cvP, if_pos hj, v3_v4, if_pos rfl, show (1 : Nat) ≠ 0 from by decide,
      show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, if_false, if_true] using this
  by_cases h6 : j < 6
  · exact base j h6
  · have hb := C1F_mirror _ _ _ _ _ (base (j - 6) (by omega))
    have hd : cvD j = cvD (j - 6) := by simp only [cvD]; congr 1; omega
    simp only [cv, cvP, if_neg h6, hd, if_pos (show j - 6 < 6 by omega), if_pos rfl,
      show (1 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide,
      if_false, if_true] at hb ⊢
    exact hb

theorem memC_C1F (n : ℕ → ℝ) (t : ℕ) (a b c W : ℝ) (hD : Dom a b c W) (v : Nat → KE) (tq : Nat)
    (h : memC v tq = true) (hB : ∀ j < 12, C1F n t (cv j 0 a b c W) (cv j 1 a b c W) (cv j 2 a b c W)) :
    C1F n t (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2)) := by
  simp only [memC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, h1⟩, h2⟩, h3⟩ := h
  have hT := List.all_eq_true.1 ctri_all tq (List.mem_range.2 ht)
  simp only [ctriOK, Bool.and_eq_true, decide_eq_true_eq] at hT
  generalize ctriT tq = q at h1 h2 h3 hT
  obtain ⟨i, j, k, o⟩ := q
  simp only at h1 h2 h3 hT
  obtain ⟨⟨⟨hi, hj⟩, hk⟩, hT⟩ := hT
  have hD0 := posA_sound _ hT a b c W hD
  have n1 := chkA_sound _ h1 a b c W hD
  have n2 := chkA_sound _ h2 a b c W hD
  have n3 := chkA_sound _ h3 a b c W hD
  simp only [evR_orE, evR_det3T, evR_cvT] at hD0 n1 n2 n3
  intro Y hY
  have X1 := hB i hi Y hY
  have X2 := hB j hj Y hY
  have X3 := hB k hk Y hY
  have key := cramerL 1 Y.1 Y.2 (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2))
    (cv i 0 a b c W) (cv i 1 a b c W) (cv i 2 a b c W) (cv j 0 a b c W) (cv j 1 a b c W) (cv j 2 a b c W)
    (cv k 0 a b c W) (cv k 1 a b c W) (cv k 2 a b c W)
  simp only [one_mul] at key
  rw [mul_comm (cv i 1 a b c W), mul_comm (cv i 2 a b c W)] at X1
  rw [mul_comm (cv j 1 a b c W), mul_comm (cv j 2 a b c W)] at X2
  rw [mul_comm (cv k 1 a b c W), mul_comm (cv k 2 a b c W)] at X3
  rw [mul_comm (evR (yv a b c W) (v 1)), mul_comm (evR (yv a b c W) (v 2))]
  refine finish3 _ _ _ _ _ _ _ _ key X1 X2 X3 ?_
  cases o
  · right; simp at hD0 n1 n2 n3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 n1 n2 n3; exact ⟨hD0, n1, n2, n3⟩

theorem partOK_sound (n : ℕ → ℝ) (t : ℕ) (a b c W : ℝ) (hD : Dom a b c W) (v : Nat → KE) (tq : Nat)
    (h : partOK v tq = true) (hB : ∀ j < 12, C1F n t (cv j 0 a b c W) (cv j 1 a b c W) (cv j 2 a b c W)) :
    C1F n t (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2)) := by
  unfold partOK at h
  split_ifs at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩ := h
    have f0 := chkA_sound _ e0 a b c W hD
    have f1 := chkA_sound _ e1 a b c W hD
    have f2 := chkA_sound _ e2 a b c W hD
    have f3 := chkA_sound _ e3 a b c W hD
    have f4 := chkA_sound _ e4 a b c W hD
    simp only [evR, negE, yv3, ev_cP] at f2 f4
    push_cast at f2 f4
    intro Y _
    have z1 : evR (yv a b c W) (v 1) = 0 := by linarith
    have z2 : evR (yv a b c W) (v 2) = 0 := by linarith
    rw [z1, z2]; linarith
  · exact memC_C1F n t a b c W hD v tq h hB

/-! ### Step 1 -/

/-- the non-KP terms of the value of a closed word that rises at tier 0 (states 10..15 against the last column) -/
noncomputable def val01 (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (k : Nat) : ℝ :=
  ((List.range' 10 6).map (fun x => pre2 n W F ws x * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W x 19)).sum

theorem vT_eval (a c W : ℝ) (i k : Nat) :
    let f := fun y => ev (TierDB.firstL.getD i []) a W 1 y
    let g := fun x => ev (TierDB.lastL.getD k []) c W x 19
    (evR (yv a 1 c W) (vT i k 1 0) = f 10 * g 10 + f 11 * g 11 ∧
     evR (yv a 1 c W) (vT i k 1 1) = g 12 * f 11 ∧ evR (yv a 1 c W) (vT i k 1 2) = -(g 12 * f 10)) ∧
    (evR (yv a 1 c W) (vT i k 2 0) = f 13 * g 13 + f 14 * g 14 ∧
     evR (yv a 1 c W) (vT i k 2 1) = g 15 * f 14 ∧ evR (yv a 1 c W) (vT i k 2 2) = -(g 15 * f 13)) ∧
    (evR (yv a 1 c W) (vT i k 0 0) = f 10 * g 10 + f 11 * g 11 + (f 13 * g 13 + f 14 * g 14) ∧
     evR (yv a 1 c W) (vT i k 0 1) = g 12 * f 11 + g 15 * f 14 ∧
     evR (yv a 1 c W) (vT i k 0 2) = -(g 12 * f 10) + -(g 15 * f 13)) := by
  intro f g
  simp only [vT, evR, negE, yv3, ev_cP, evR_fT, evR_gT, f, g, show (1 : Nat) ≠ 0 from by decide,
    show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, show (0 : Nat) ≠ 1 from by decide,
    show (0 : Nat) ≠ 2 from by decide, if_true, if_false]
  push_cast
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> first | trivial | rfl | ring

/-- **Proposition S139, Step 1**: for T = m + 4 ≥ 4 and W ≥ W*, every start, every prefix of length m + 2 and every
last generator of Step 1, the non-KP terms of the value of the closed word are ≥ 0 -/
theorem S139_step1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (i : Nat) (hi : i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ EL.S139D.lasts) :
    0 ≤ val01 n W (TierDB.firstL.getD i []) ws k := by
  have hD := dom_S139 n hn m W hW
  set F := TierDB.firstL.getD i []
  set f := fun y => ev F (n 0) W 1 y
  set g := fun x => ev (TierDB.lastL.getD k []) (n (m + 3)) W x 19
  have hval : val01 n W F ws k = pre2 n W F ws 10 * g 10 + pre2 n W F ws 11 * g 11 + pre2 n W F ws 12 * g 12 +
      pre2 n W F ws 13 * g 13 + pre2 n W F ws 14 * g 14 + pre2 n W F ws 15 * g 15 := by
    simp only [val01, hlen, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, g]; ring
  rw [hval]
  rcases lev2_inv n hn W F ws hws with hz | ⟨G, w, hA, hS⟩
  · rw [hz 10 rfl, hz 11 rfl, hz 12 rfl, hz 13 rfl, hz 14 rfl, hz 15 rfl]; ring_nf; exact le_rfl
  rw [hlen] at hS
  obtain ⟨YK, YP, hYK, hYP, eK, eP, hsame⟩ := start_ratio i hi (n 0) (n (m + 3)) W hD
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = f y := fun y hy => by simp [pre2, hy, f]
  have iK := ratio_body n (m + 2) G w hS YK hYK
  have iP := ratio_body n (m + 2) G w hS YP hYP
  obtain ⟨kK, -⟩ := kp_ratio _ _ G w hA YK
  obtain ⟨-, kP⟩ := kp_ratio _ _ G w hA YP
  rw [h0 12 rfl, h0 11 rfl, h0 10 rfl] at kK
  rw [h0 15 rfl, h0 14 rfl, h0 13 rfl] at kP
  have p12 := kK eK
  have p15 := kP eP
  obtain ⟨a1, a2, a3, a4, -, -⟩ := hA
  rw [h0 10 rfl] at a1; rw [h0 11 rfl] at a2; rw [h0 13 rfl] at a3; rw [h0 14 rfl] at a4
  rw [a1, a2, a3, a4, p12, p15]
  have hB := cone_C1F n hn m W hW
  obtain ⟨⟨vK0, vK1, vK2⟩, ⟨vP0, vP1, vP2⟩, ⟨v0, v1, v2⟩⟩ := vT_eval (n 0) (n (m + 3)) W i k
  have hp := List.all_eq_true.1 (List.all_eq_true.1 pair_all i hi) k hk
  simp only [pairOK] at hp
  cases hq : pairHint i k with
  | none => rw [hq] at hp; simp at hp
  | some q =>
    rw [hq] at hp
    dsimp only at hp
    by_cases hs : splitStarts.contains i = true
    · rw [if_pos hs, Bool.and_eq_true] at hp
      have cK := partOK_sound n (m + 2) _ _ _ W hD _ _ hp.1 hB _ iK
      have cP := partOK_sound n (m + 2) _ _ _ W hD _ _ hp.2 hB _ iP
      rw [vK0, vK1, vK2] at cK; rw [vP0, vP1, vP2] at cP
      simp only [f, g] at cK cP ⊢
      nlinarith
    · rw [if_neg hs] at hp
      have hYe := hsame (by simpa using hs)
      have c0 := partOK_sound n (m + 2) _ _ _ W hD _ _ hp hB _ iK
      rw [v0, v1, v2] at c0
      rw [← hYe] at p15 ⊢
      simp only [f, g] at c0 ⊢
      nlinarith

end EL.S139
