/-
  Phase 38: Proposition S139 for the special last generators 175, 181, 247, 255, dead words.

  `S139_dead`: for every start and special last generator, a closed word whose KP row is zero at the cut has
  val01 ≥ 0 (the U part of the value; the KP part is zero).  The chain invariant `uchain_inv` (Phase 37), the dead
  values `dead_val_*` and the per-pair kernel checks `dead_all` (S139DeadData) give it; the explicit start ratios lie
  in the hexagon of the body F₀ (`hex_body`).
-/
import EnzymeLoadingLean.S139DeadData

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### evaluation of the trees -/

section
variable (a c W : ℝ)

theorem evR_cE (k : Int) : evR (yv a 1 c W) (cE k) = k := by simp [cE, evR, yv3, ev_cP]
theorem evR_c1E : evR (yv a 1 c W) c1E = c + 1 := by
  simp [c1E, evR, yv3, Poly.eval_append, ev_cP, yc, Poly.eval, monoEval, v3]
theorem evR_xE : evR (yv a 1 c W) xE = (c + 1) * (W + 2) - 1 := by
  simp only [xE, evR, yv3, xP, eval_mulF, Poly.eval_append, ev_cP, yc, yW, Poly.eval, monoEval, v3]; push_cast; ring
theorem evR_zE : evR (yv a 1 c W) zE = W + 1 := by
  simp only [zE, evR, yv3, zP, Poly.eval_append, ev_cP, yW, Poly.eval, monoEval, v3]; push_cast; ring
theorem evR_aE : evR (yv a 1 c W) aE = a := by simp [aE, evR, yv3, ya, Poly.eval, monoEval, v3]
theorem evR_negE' (x : KE) : evR (yv a 1 c W) (negE x) = -evR (yv a 1 c W) x :=
  evR_negE _ x (fun k => by rw [yv3, ev_cP])
theorem evR_subE (p q : KE) : evR (yv a 1 c W) (subE p q) = evR (yv a 1 c W) p - evR (yv a 1 c W) q := by
  simp only [subE, evR, evR_negE']; ring

theorem evR_brE (L k : KE) (θ sh : Int) : evR (yv a 1 c W) (brE L k θ sh) =
    brP c W a (evR (yv a 1 c W) L) (evR (yv a 1 c W) k) θ sh := by
  simp only [brE, evR_subE, evR, evR_aE, evR_cE, evR_xE, evR_zE, brP]; ring

theorem evR_coreE (V L k : KE) (G θ sh : Int) : evR (yv a 1 c W) (coreE V L k G θ sh) =
    coreP c W (evR (yv a 1 c W) V) (evR (yv a 1 c W) L) (evR (yv a 1 c W) k) G
      (brP c W a (evR (yv a 1 c W) L) (evR (yv a 1 c W) k) θ sh) := by
  simp only [coreE, evR_subE, evR, evR_c1E, evR_cE, evR_xE, evR_zE, evR_brE, coreP]; ring

theorem zeroC_sound (e : KE) (h : zeroC e = true) (hD : Dom a 1 c W) : evR (yv a 1 c W) e = 0 := by
  simp only [zeroC, Bool.and_eq_true] at h
  have h1 := chkA_sound e h.1 a 1 c W hD
  have h2 := chkA_sound _ h.2 a 1 c W hD
  rw [evR_negE'] at h2; linarith

end

/-! ### the hexagon of the body F₀ -/

theorem hex_body (a : ℝ) (_ha : 0 ≤ a) (Y : Row) (h1 : -a ≤ Y.1) (h2 : Y.1 ≤ a + 1) (h3 : -a ≤ Y.2)
    (h4 : Y.2 ≤ a + 1) (h5 : -a ≤ Y.1 + Y.2) (h6 : Y.1 + Y.2 ≤ a + 1) : ∀ u, ip u Y ≤ Fs false (a + 1) a u := by
  rintro ⟨u1, u2⟩
  simp only [ip, Fs, FsE, Bool.false_eq_true, if_false]
  split_ifs with g1 g2 g3 g4 g5
  · nlinarith [mul_le_mul_of_nonneg_left h2 g1, mul_le_mul_of_nonpos_left h3 g2]
  · nlinarith [mul_le_mul_of_nonneg_left h2 g1, mul_le_mul_of_nonpos_left h3 g2]
  · push Not at g2
    rcases le_total u1 u2 with g | g
    · rw [max_eq_right g]
      nlinarith [mul_le_mul_of_nonneg_left h6 g1, mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ u2 - u1)]
    · rw [max_eq_left g]
      nlinarith [mul_le_mul_of_nonneg_left h6 g2.le, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ u1 - u2)]
  · push Not at g1
    nlinarith [mul_le_mul_of_nonneg_left h4 g4, mul_le_mul_of_nonpos_left h1 g1.le]
  · push Not at g1
    nlinarith [mul_le_mul_of_nonneg_left h4 g4, mul_le_mul_of_nonpos_left h1 g1.le]
  · push Not at g1 g4
    rcases le_total (-u1) (-u2) with g | g
    · rw [max_eq_right g]
      nlinarith [mul_le_mul_of_nonpos_left h5 g1.le, mul_le_mul_of_nonpos_left h3 (by linarith : u2 - u1 ≤ 0)]
    · rw [max_eq_left g]
      nlinarith [mul_le_mul_of_nonpos_left h5 g4.le, mul_le_mul_of_nonpos_left h1 (by linarith : u1 - u2 ≤ 0)]

/-! ### the dead words -/

/-- the KP invariant along every prefix of a start (Phase 35) -/
theorem kpi_all (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (i : Nat)
    (hi : i ∈ EL.S139D.starts) : ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) →
      (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) → (∀ s ≤ ws.length, 3 * n s ≤ W) →
      KPI (pre2 n W (TierDB.firstL.getD i []) ws) := by
  have hD := dom_S139 n hn m W hW
  set F := TierDB.firstL.getD i []
  obtain ⟨YK, YP, hYK, hYP, eK, eP, -⟩ := start_ratio i hi (n 0) (n (m + 3)) W hD
  obtain ⟨l1, l2, l3, l4⟩ := start_kp i hi (n 0) (n (m + 3)) W hD
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = ev F (n 0) W 1 y := fun y hy => by simp [pre2, hy]
  exact kp_inv n hn W F YK YP hYK hYP
    (by rw [h0 12 rfl, h0 11 rfl, h0 10 rfl]; exact eK) (by rw [h0 15 rfl, h0 14 rfl, h0 13 rfl]; exact eP)
    (by rw [h0 11 rfl, h0 10 rfl]; exact l1) (by rw [h0 13 rfl, h0 14 rfl]; exact l2)
    ⟨by rw [h0 16 rfl, h0 18 rfl]; exact l3, by rw [h0 17 rfl, h0 18 rfl]; exact l4⟩

theorem dead_setup (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent) (Y : Row)
    (hY : ∀ u, ip u Y ≤ Fs false (n 0 + 1) (n 0) u) (hY0 : KPz (pre2 n W F []) → |Y.1| ≤ n 0 ∧ |Y.2| ≤ n 0)
    (hKPI : ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) →
      (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) → (∀ s ≤ ws.length, 3 * n s ≤ W) →
      KPI (pre2 n W F ws))
    (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2) (hz : KPz (pre2 n W F ws)) :
    (∀ y, lev2 y = true → pre2 n W F ws y = 0) ∨
      ∃ G : ℝ, ∃ w : Row, ∃ τ, τ ≤ m + 2 ∧ ∃ e1 e2 : ℝ, Alive2 (pre2 n W F []) (pre2 n W F ws) G w ∧
        KPc (pre2 n W F []) (pre2 n W F ws) e1 e2 ∧ UChain n (m + 2) τ e1 e2 (G • Y + w) := by
  rcases uchain_inv n hn W F Y hY hY0 hKPI ws hws (fun s h1 h2 => W_ge_entry n hn m W hW s h1 (by omega))
    (fun s hs => W_ge_3n n hn m W hW s (by omega)) with h | ⟨G, w, hA, -, τ, hτ, e1, e2, hK, hU⟩
  · exact Or.inl h
  · right
    rcases hK with hK | ⟨-, -, -, -, hnz, -⟩
    · rw [hlen] at hU hτ; exact ⟨G, w, τ, hτ, e1, e2, hA, hK, hU⟩
    · exact absurd hz hnz

/-- the explicit start ratio (ε₁ n₀, ε₂ n₀) -/
theorem ratio_hex (a : ℝ) (ha : 0 ≤ a) (e1 e2 : Int) (h : -1 ≤ e1 ∧ e1 ≤ 1 ∧ -1 ≤ e2 ∧ e2 ≤ 1 ∧ -1 ≤ e1 + e2 ∧ e1 + e2 ≤ 1) :
    (∀ u, ip u ((e1 : ℝ) * a, (e2 : ℝ) * a) ≤ Fs false (a + 1) a u) ∧ |(e1 : ℝ) * a| ≤ a ∧ |(e2 : ℝ) * a| ≤ a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have r1 : (-1 : ℝ) ≤ e1 := by exact_mod_cast h1
  have r2 : (e1 : ℝ) ≤ 1 := by exact_mod_cast h2
  have r3 : (-1 : ℝ) ≤ e2 := by exact_mod_cast h3
  have r4 : (e2 : ℝ) ≤ 1 := by exact_mod_cast h4
  have r5 : (-1 : ℝ) ≤ e1 + e2 := by exact_mod_cast h5
  have r6 : (e1 : ℝ) + e2 ≤ 1 := by exact_mod_cast h6
  refine ⟨hex_body a ha _ ?_ ?_ ?_ ?_ ?_ ?_, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith


theorem sh_facts (sh : Int) (b : Bool) (h1 : (sh == 0 || sh == 1) = true) (h2 : (sh == 1 || b) = true) :
    (0 : ℝ) ≤ sh ∧ (1 ≤ (sh : ℝ) ∨ b = true) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with rfl | rfl
  · refine ⟨by norm_num, Or.inr ?_⟩
    rcases h2 with h | h
    · norm_num at h
    · exact h
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩

/-- the start ratio of the chain invariant -/
theorem start_Y (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (i : Nat)
    (hi : i ∈ EL.S139D.starts) (ku : Bool) (ym : Option (Int × Int))
    (h : (match ym with
      | none => posA (fT i 18)
      | some (e1, e2) => decide (-1 ≤ e1 ∧ e1 ≤ 1 ∧ -1 ≤ e2 ∧ e2 ≤ 1 ∧ -1 ≤ e1 + e2 ∧ e1 + e2 ≤ 1) &&
        (if ku = true then zeroC (subE (fT i 12) (.add (.mul (cE e1) (.mul aE (fT i 11))) (negE (.mul (cE e2) (.mul aE (fT i 10))))))
         else zeroC (subE (fT i 15) (.add (.mul (cE e1) (.mul aE (fT i 14))) (negE (.mul (cE e2) (.mul aE (fT i 13)))))))) = true) :
    ∃ Y : Row, (∀ u, ip u Y ≤ Fs false (n 0 + 1) (n 0) u) ∧
      (KPz (pre2 n W (TierDB.firstL.getD i []) []) → |Y.1| ≤ n 0 ∧ |Y.2| ≤ n 0) ∧
      (ku = true → pre2 n W (TierDB.firstL.getD i []) [] 12 = pre2 n W (TierDB.firstL.getD i []) [] 11 * Y.1 -
        pre2 n W (TierDB.firstL.getD i []) [] 10 * Y.2) ∧
      (ku = false → pre2 n W (TierDB.firstL.getD i []) [] 15 = pre2 n W (TierDB.firstL.getD i []) [] 14 * Y.1 -
        pre2 n W (TierDB.firstL.getD i []) [] 13 * Y.2) := by
  have hD := dom_S139 n hn m W hW
  have hn0 : 0 ≤ n 0 := by linarith [hn 0]
  set F := TierDB.firstL.getD i []
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = ev F (n 0) W 1 y := fun y hy => by simp [pre2, hy]
  rcases ym with _ | ⟨e1, e2⟩
  · simp only at h
    have h18 := posA_sound _ h (n 0) 1 (n (m + 3)) W hD
    rw [evR_fT] at h18
    obtain ⟨YK, YP, hYK, hYP, eK, eP, -⟩ := start_ratio i hi (n 0) (n (m + 3)) W hD
    have hY0 : ∀ Y : Row, KPz (pre2 n W F []) → |Y.1| ≤ n 0 ∧ |Y.2| ≤ n 0 := fun Y hz => by
      exfalso; have := hz.2.2; rw [h0 18 rfl] at this; linarith
    cases ku
    · exact ⟨YP, hYP, hY0 YP, fun h => absurd h (by simp), fun _ => by rw [h0 15 rfl, h0 14 rfl, h0 13 rfl]; exact eP⟩
    · exact ⟨YK, hYK, hY0 YK, fun _ => by rw [h0 12 rfl, h0 11 rfl, h0 10 rfl]; exact eK, fun h => absurd h (by simp)⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hz⟩ := h
    obtain ⟨hY, b1, b2⟩ := ratio_hex (n 0) hn0 e1 e2 hb
    refine ⟨((e1 : ℝ) * n 0, (e2 : ℝ) * n 0), hY, fun _ => ⟨b1, b2⟩, ?_, ?_⟩
    · intro hk; subst hk; simp only [if_true] at hz
      have := zeroC_sound (n 0) (n (m + 3)) W _ hz hD
      simp only [evR_subE, evR, evR_negE', evR_cE, evR_aE, evR_fT] at this
      rw [h0 12 rfl, h0 11 rfl, h0 10 rfl]; linarith
    · intro hk; subst hk; simp only [Bool.false_eq_true, if_false] at hz
      have := zeroC_sound (n 0) (n (m + 3)) W _ hz hD
      simp only [evR_subE, evR, evR_negE', evR_cE, evR_aE, evR_fT] at this
      rw [h0 15 rfl, h0 14 rfl, h0 13 rfl]; linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition S139, special last generators, dead words**: for T = m + 4 ≥ 4 and W ≥ W*, every closed word
that rises at tier 0 and whose KP row is zero at the cut has a U part val01 ≥ 0 (23 starts × the lasts 175, 181, 247,
255) -/
theorem S139_dead (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (p : DPair) (hp : p ∈ deadPairs) (hi : p.i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL)
    (hlen : ws.length = m + 2) (hz : KPz (pre2 n W (TierDB.firstL.getD p.i []) ws)) :
    0 ≤ val01 n W (TierDB.firstL.getD p.i []) ws p.k := by
  have hok := List.all_eq_true.1 dead_all p hp
  have hD := dom_S139 n hn m W hW
  have hn0 : 0 ≤ n 0 := by linarith [hn 0]
  rcases p with ⟨i, k, ku, triv, neg, sh, ym⟩
  simp only at hi hz hok ⊢
  set F := TierDB.firstL.getD i []
  set c := n (m + 3) with hc
  have hcl : n (ws.length + 1) = c := by rw [hlen]
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = ev F (n 0) W 1 y := fun y hy => by simp [pre2, hy]
  set π0 := pre2 n W F [] with hπ0
  set π := pre2 n W F ws with hπ
  set q := fun x => ev (TierDB.lastL.getD k []) c W x 19 with hq
  have hval : val01 n W F ws k = π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 + π 14 * q 14 + π 15 * q 15 := by
    simp only [val01, hcl, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq]; ring
  rw [hval]
  have Z := fun e (h : zeroC e = true) => zeroC_sound (n 0) c W e h hD
  have E := fun e (h : chkA e = true) => chkA_sound e h (n 0) 1 c W hD
  have P := fun e (h : posA e = true) => posA_sound e h (n 0) 1 c W hD
  have f : ∀ y, lev2 y = true → evR (yv (n 0) 1 c W) (fT i y) = π0 y := fun y hy => by rw [evR_fT, h0 y hy]
  have g : ∀ x, evR (yv (n 0) 1 c W) (gT k x) = q x := fun x => by rw [evR_gT]
  -- the alive or zero form of the prefix (for the measured row zero)
  have hzero : (∀ y, lev2 y = true → π y = 0) → 0 ≤ π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 +
      π 14 * q 14 + π 15 * q 15 := fun h => by
    rw [h 10 rfl, h 11 rfl, h 12 rfl, h 13 rfl, h 14 rfl, h 15 rfl]; simp
  cases ku
  · -- measured row PU (lasts 175, 181)
    simp only [deadOK, Bool.false_eq_true, if_false, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      and_assoc] at hok
    obtain ⟨z10, z11, z12, z15, hok⟩ := hok
    have q10 := Z _ z10; have q11 := Z _ z11; have q12 := Z _ z12; have q15 := Z _ z15
    rw [g] at q10 q11 q12; rw [evR_subE, g, evR_c1E] at q15
    cases triv
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok
      obtain ⟨hL, hk, hsh01, hshO, hok⟩ := hok
      obtain ⟨hsh0, hsh⟩ := sh_facts sh _ hsh01 hshO
      have hL' := P _ hL; rw [f 14 rfl] at hL'
      have hshr : 1 ≤ (sh : ℝ) ∨ π0 10 ≠ 0 := by
        rcases hsh with h | h
        · exact Or.inl h
        · right; have := P _ h; rw [f 10 rfl] at this; exact this.ne'
      have hV : evR (yv (n 0) 1 c W) (.add (.mul (gT k 13) (fT i 13)) (.mul (gT k 14) (fT i 14))) =
          q 13 * π0 13 + q 14 * π0 14 := by simp only [evR, g, f 13 rfl, f 14 rfl]
      cases neg
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok hk
        obtain ⟨hb, hcA, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, -, hYr⟩ := start_Y n hn m W hW i hi false ym hym
        have hk' := E _ hk; rw [f 13 rfl] at hk'
        have hb' := E _ hb; have hcA' := E _ hcA; have hcB' := E _ hcB
        rw [evR_brE, f 14 rfl, f 13 rfl] at hb'
        rw [evR_coreE, hV, f 14 rfl, f 13 rfl] at hcA' hcB'
        push_cast at hb' hcA' hcB'
        rcases dead_setup n hn m W hW F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hlen hz with h | ⟨G, w, τ, hτ, e1, e2, hA, hK, hU⟩
        · exact hzero h
        · have := dead_val_Ppos n hn m W hW π0 π G w Y τ hτ e1 e2 hA hK hz hU (hYr rfl) _ sh hL' hk' hsh0 hshr
            hb' hcA' hcB'
          obtain ⟨-, -, a3, a4, -, -⟩ := hA
          simp only [← hπ, ← hπ0] at a3 a4
          rw [a3, a4, q10, q11, q12, show q 15 = c + 1 by linarith]; linarith
      · simp only [if_true, Bool.and_eq_true, and_assoc] at hok hk
        obtain ⟨hb, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, -, hYr⟩ := start_Y n hn m W hW i hi false ym hym
        have hk' := E _ hk; rw [evR_negE', f 13 rfl] at hk'
        have hb' := E _ hb; have hcB' := E _ hcB
        rw [evR_brE, f 14 rfl, evR_negE', f 13 rfl] at hb'
        rw [evR_coreE, hV, f 14 rfl, evR_negE', f 13 rfl] at hcB'
        push_cast at hb' hcB'
        rcases dead_setup n hn m W hW F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hlen hz with h | ⟨G, w, τ, hτ, e1, e2, hA, hK, hU⟩
        · exact hzero h
        · have := dead_val_Pneg n hn m W hW π0 π G w Y τ hτ e1 e2 hA hK hz hU (hYr rfl) _ sh hL' (by linarith)
            hsh0 hshr hb' hcB'
          obtain ⟨-, -, a3, a4, -, -⟩ := hA
          simp only [← hπ, ← hπ0] at a3 a4
          rw [a3, a4, q10, q11, q12, show q 15 = c + 1 by linarith]; linarith
    · simp only [if_true, Bool.and_eq_true] at hok
      obtain ⟨⟨zL, zs⟩, zk⟩ := hok
      have l14 := Z _ zL; have l13 := Z _ zs; have l15 := Z _ zk
      rw [f 14 rfl] at l14; rw [f 13 rfl] at l13; rw [f 15 rfl] at l15
      rcases lev2_inv n hn W F ws hws with h | ⟨G, w, ⟨-, -, a3, a4, -, a6⟩, -⟩
      · exact hzero h
      · simp only [← hπ, ← hπ0] at a3 a4 a6
        rw [a3, a4, a6, l13, l14, l15, q10, q11, q12]; simp
  · -- measured row KU (lasts 247, 255)
    simp only [deadOK, if_true, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, and_assoc] at hok
    obtain ⟨z13, z14, z15, z12, hok⟩ := hok
    have q13 := Z _ z13; have q14 := Z _ z14; have q15 := Z _ z15; have q12 := Z _ z12
    rw [g] at q13 q14 q15; simp only [evR, g, evR_c1E] at q12
    cases triv
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok
      obtain ⟨hL, hk, hsh01, hshO, hok⟩ := hok
      obtain ⟨hsh0, hsh⟩ := sh_facts sh _ hsh01 hshO
      have hL' := P _ hL; rw [f 10 rfl] at hL'
      have hshr : 1 ≤ (sh : ℝ) ∨ π0 14 ≠ 0 := by
        rcases hsh with h | h
        · exact Or.inl h
        · right; have := P _ h; rw [f 14 rfl] at this; exact this.ne'
      have hV : evR (yv (n 0) 1 c W) (.add (.mul (gT k 10) (fT i 10)) (.mul (gT k 11) (fT i 11))) =
          q 10 * π0 10 + q 11 * π0 11 := by simp only [evR, g, f 10 rfl, f 11 rfl]
      cases neg
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok hk
        obtain ⟨hb, hcA, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, hYr, -⟩ := start_Y n hn m W hW i hi true ym hym
        have hk' := E _ hk; rw [f 11 rfl] at hk'
        have hb' := E _ hb; have hcA' := E _ hcA; have hcB' := E _ hcB
        rw [evR_brE, f 10 rfl, f 11 rfl] at hb'
        rw [evR_coreE, hV, f 10 rfl, f 11 rfl] at hcA' hcB'
        push_cast at hb' hcA' hcB'
        rcases dead_setup n hn m W hW F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hlen hz with h | ⟨G, w, τ, hτ, e1, e2, hA, hK, hU⟩
        · exact hzero h
        · have := dead_val_Kpos n hn m W hW π0 π G w Y τ hτ e1 e2 hA hK hz hU (hYr rfl) _ sh hL' hk' hsh0 hshr
            hb' hcA' hcB'
          obtain ⟨a1, a2, -, -, -, -⟩ := hA
          simp only [← hπ, ← hπ0] at a1 a2
          rw [a1, a2, q13, q14, q15, show q 12 = -(c + 1) by linarith]; linarith
      · simp only [if_true, Bool.and_eq_true, and_assoc] at hok hk
        obtain ⟨hb, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, hYr, -⟩ := start_Y n hn m W hW i hi true ym hym
        have hk' := E _ hk; rw [evR_negE', f 11 rfl] at hk'
        have hb' := E _ hb; have hcB' := E _ hcB
        rw [evR_brE, f 10 rfl, evR_negE', f 11 rfl] at hb'
        rw [evR_coreE, hV, f 10 rfl, evR_negE', f 11 rfl] at hcB'
        push_cast at hb' hcB'
        rcases dead_setup n hn m W hW F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hlen hz with h | ⟨G, w, τ, hτ, e1, e2, hA, hK, hU⟩
        · exact hzero h
        · have := dead_val_Kneg n hn m W hW π0 π G w Y τ hτ e1 e2 hA hK hz hU (hYr rfl) _ sh hL' (by linarith)
            hsh0 hshr hb' hcB'
          obtain ⟨a1, a2, -, -, -, -⟩ := hA
          simp only [← hπ, ← hπ0] at a1 a2
          rw [a1, a2, q13, q14, q15, show q 12 = -(c + 1) by linarith]; linarith
    · simp only [if_true, Bool.and_eq_true] at hok
      obtain ⟨⟨zL, zs⟩, zk⟩ := hok
      have l10 := Z _ zL; have l11 := Z _ zs; have l12 := Z _ zk
      rw [f 10 rfl] at l10; rw [f 11 rfl] at l11; rw [f 12 rfl] at l12
      rcases lev2_inv n hn W F ws hws with h | ⟨G, w, ⟨a1, a2, -, -, a5, -⟩, -⟩
      · exact hzero h
      · simp only [← hπ, ← hπ0] at a1 a2 a5
        rw [a1, a2, a5, l10, l11, l12, q13, q14, q15]; simp

end EL.S139

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-- **Proposition S139, special last generators, dead words** (by start and last generator) -/
theorem S139_dead_ik (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (i : Nat) (hi : i ∈ EL.S139D.starts) (k : Nat) (hk : k ∈ [175, 181, 247, 255]) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (hz : KPz (pre2 n W (TierDB.firstL.getD i []) ws)) :
    0 ≤ val01 n W (TierDB.firstL.getD i []) ws k := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 dead_cover i hi) k hk
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨rfl, rfl⟩ := hpe
  exact S139_dead n hn m W hW p hp hi ws hws hlen hz

end EL.S139
