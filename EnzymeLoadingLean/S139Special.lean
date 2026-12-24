/-
  Phase 39: Proposition S139 for the special last generators (every word) and the class.

  `special_*`: the value Σ π_x q_x ≥ 0 of one pair from the chain invariant, the weight of the shifts (`pick_P`,
  `pick_K`), the U part (`alive_val_*`), the KP part ≥ W π₁₈ and (c + 1) Π ≤ W (`combine`).  `aliveOK`: the extra data
  of a record (q₁₈ − |q₁₆| − |q₁₇| ≥ W, the other lead ≥ k when there is no shift, π₀,₁₈ ≥ L + k for a start with a KP
  row, π₀,₁₈ = 0 for a start without one), one kernel check `alive_all`.  `S139_special`, `S139_class`.
-/
import EnzymeLoadingLean.S139Alive

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-! ### the KP part -/

theorem kp_W (π q : ℕ → ℝ) (W : ℝ) (hK : KPI π) (h : |q 16| + |q 17| + W ≤ q 18) :
    W * π 18 ≤ π 16 * q 16 + π 17 * q 17 + π 18 * q 18 := by
  obtain ⟨h16, h17⟩ := hK
  have p0 : 0 ≤ π 18 := le_trans (abs_nonneg _) h16
  have a1 := neg_abs_le (π 16 * q 16); have a2 := neg_abs_le (π 17 * q 17)
  rw [abs_mul] at a1 a2
  have b1 := mul_le_mul_of_nonneg_right h16 (abs_nonneg (q 16))
  have b2 := mul_le_mul_of_nonneg_right h17 (abs_nonneg (q 17))
  have b3 := mul_le_mul_of_nonneg_left h p0
  nlinarith

/-! ### one pair (real form) -/

section
variable (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
include hn hW

theorem W_nonneg' : 0 ≤ W := by
  obtain ⟨h1, -, h3, h4⟩ := dom_S139 n hn m W hW
  nlinarith [hn 0, hn (m + 3)]

/-- **one pair, row PU** (both signs of the second component, through the U bound) -/
theorem special_P (π0 π q : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 k sh : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2 ∨ (e1 = 1 ∧ e2 = 1 ∧ π0 14 + k ≤ π 18))
    (hKPI : KPI π) (q10 : q 10 = 0) (q11 : q 11 = 0) (q12 : q 12 = 0) (q15 : q 15 = n (m + 3) + 1)
    (hqW : |q 16| + |q 17| + W ≤ q 18) (hsh : sh = 0 ∨ sh = 1) (hko : sh = 1 ∨ k ≤ π0 10)
    (hL : 0 < π0 14) (hk : 0 ≤ k) (hO : 0 ≤ π0 10)
    (hUb : ∀ r, 0 ≤ e1 → e1 ≤ 1 → 0 ≤ e2 → e2 ≤ sh + r → 0 ≤ r →
      0 ≤ q 13 * π0 13 + q 14 * π0 14 + (n (m + 3) + 1) * π 15 +
        (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (π0 14 * e1 + k * r)) :
    0 ≤ π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 + π 14 * q 14 + π 15 * q 15 +
      (π 16 * q 16 + π 17 * q 17 + π 18 * q 18) := by
  obtain ⟨r, he1, he1', he2, -, hr, he2', hX0, hX⟩ :=
    pick_P π0 π e1 e2 sh (π0 14) k (π0 10) rfl rfl hL.le hk hO hKPI hsh hko hK
  have hU := hUb r he1 he1' he2 he2' hr
  have hKP := kp_W π q W hKPI hqW
  obtain ⟨-, -, a3, a4, -, -⟩ := hA
  rw [q10, q11, q12, q15, a3, a4]
  have := combine (q 13 * π0 13 + q 14 * π0 14 + (n (m + 3) + 1) * π 15) _ _ _ _ W _ hU hKP hX hX0
    (W_ge_Pi n hn m W hW τ hτ) (W_nonneg' n hn m W hW)
  linarith

/-- **one pair, row KU** -/
theorem special_K (π0 π q : ℕ → ℝ) (G : ℝ) (w Y : Row) (τ : ℕ) (hτ : τ ≤ m + 2) (e1 e2 k sh : ℝ)
    (hA : Alive2 π0 π G w) (hK : KPc π0 π e1 e2 ∨ (e1 = 1 ∧ e2 = 1 ∧ π0 10 + k ≤ π 18))
    (hKPI : KPI π) (q13 : q 13 = 0) (q14 : q 14 = 0) (q15 : q 15 = 0) (q12 : q 12 = -(n (m + 3) + 1))
    (hqW : |q 16| + |q 17| + W ≤ q 18) (hsh : sh = 0 ∨ sh = 1) (hko : sh = 1 ∨ k ≤ π0 14)
    (hL : 0 < π0 10) (hk : 0 ≤ k) (hO : 0 ≤ π0 14)
    (hUb : ∀ r, 0 ≤ e2 → e2 ≤ 1 → 0 ≤ e1 → e1 ≤ sh + r → 0 ≤ r →
      0 ≤ q 10 * π0 10 + q 11 * π0 11 - (n (m + 3) + 1) * π 12 +
        (n (m + 3) + 1) * prI n (τ + 1) (m + 3) * (π0 10 * e2 + k * r)) :
    0 ≤ π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 + π 14 * q 14 + π 15 * q 15 +
      (π 16 * q 16 + π 17 * q 17 + π 18 * q 18) := by
  obtain ⟨r, he1, -, he2, he2', hr, he1', hX0, hX⟩ :=
    pick_K π0 π e1 e2 sh (π0 10) k (π0 14) rfl rfl hL.le hk hO hKPI hsh hko hK
  have hU := hUb r he2 he2' he1 he1' hr
  have hKP := kp_W π q W hKPI hqW
  obtain ⟨a1, a2, -, -, -, -⟩ := hA
  rw [q13, q14, q15, q12, a1, a2]
  have := combine (q 10 * π0 10 + q 11 * π0 11 - (n (m + 3) + 1) * π 12) _ _ _ _ W _ hU hKP hX hX0
    (W_ge_Pi n hn m W hW τ hτ) (W_nonneg' n hn m W hW)
  linarith

end

/-! ### the extra data of the records -/

def kpWOK (k : Nat) : Bool :=
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (.add (negE (gT k 17)) (negE (.fac 3 yW))))) &&
  chkA (.add (gT k 18) (.add (gT k 16) (.add (negE (gT k 17)) (negE (.fac 3 yW))))) &&
  chkA (.add (gT k 18) (.add (negE (gT k 16)) (.add (gT k 17) (negE (.fac 3 yW))))) &&
  chkA (.add (gT k 18) (.add (gT k 16) (.add (gT k 17) (negE (.fac 3 yW)))))

def aliveOK (p : DPair) : Bool :=
  let L := if p.ku then fT p.i 10 else fT p.i 14
  let s := if p.ku then fT p.i 11 else fT p.i 13
  let O := if p.ku then fT p.i 14 else fT p.i 10
  let kk := if p.neg then negE s else s
  kpWOK p.k && (p.triv || ((p.sh == 1 || chkA (subE O kk)) &&
    (match p.ym with
     | none => chkA (subE (fT p.i 18) (.add L kk))
     | some _ => zeroC (fT p.i 18))))

set_option maxRecDepth 100000 in
theorem alive_all : deadPairs.all aliveOK = true := by decide +kernel

theorem kpW_sound (k : Nat) (h : kpWOK k = true) (a c W : ℝ) (hD : Dom a 1 c W) :
    |ev (TierDB.lastL.getD k []) c W 16 19| + |ev (TierDB.lastL.getD k []) c W 17 19| + W ≤
      ev (TierDB.lastL.getD k []) c W 18 19 := by
  simp only [kpWOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
  have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
  have f1 := E _ e1; have f2 := E _ e2; have f3 := E _ e3; have f4 := E _ e4
  simp only [evR, evR_negE', evR_gT, yv3, yW, Poly.eval, monoEval, v3] at f1 f2 f3 f4
  push_cast at f1 f2 f3 f4
  rcases abs_cases (ev (TierDB.lastL.getD k []) c W 16 19) with ⟨a1, -⟩ | ⟨a1, -⟩ <;>
    rcases abs_cases (ev (TierDB.lastL.getD k []) c W 17 19) with ⟨a2, -⟩ | ⟨a2, -⟩ <;>
    rw [a1, a2] <;> linarith

/-- the left case of the chain invariant (the KP row alive since the start): π₀,₁₈ ≥ L + k -/
theorem left_bound (a c W : ℝ) (i : Nat) (ym : Option (Int × Int)) (L kk : KE) (hD : Dom a 1 c W) (π0 : ℕ → ℝ)
    (f : ∀ y, lev2 y = true → evR (yv a 1 c W) (fT i y) = π0 y) (hK : KPI π0)
    (h : (match ym with
      | none => chkA (subE (fT i 18) (.add L kk))
      | some _ => zeroC (fT i 18)) = true) (hnz : ¬ KPz π0) :
    evR (yv a 1 c W) L + evR (yv a 1 c W) kk ≤ π0 18 := by
  rcases ym with _ | ⟨e1, e2⟩
  · have := chkA_sound _ h a 1 c W hD; simp only [evR_subE, evR, f 18 rfl] at this; linarith
  · exfalso; apply hnz
    have h18 := zeroC_sound a c W _ h hD; rw [f 18 rfl] at h18
    obtain ⟨k16, k17⟩ := hK
    rw [h18] at k16 k17
    exact ⟨abs_eq_zero.1 (le_antisymm k16 (abs_nonneg _)), abs_eq_zero.1 (le_antisymm k17 (abs_nonneg _)), h18⟩

/-! ### Proposition S139 for the special last generators -/

set_option maxHeartbeats 2000000 in
/-- **Proposition S139, special last generators**: for T = m + 4 ≥ 4 and W ≥ W*, every closed word that rises at
tier 0 (start × last 175, 181, 247, 255, every prefix of length m + 2, alive or dead KP row) has value ≥ 0 -/
theorem S139_special (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (p : DPair) (hp : p ∈ deadPairs) (hi : p.i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL)
    (hlen : ws.length = m + 2) : 0 ≤ classVal0 n W (TierDB.firstL.getD p.i []) ws p.k := by
  have hok := List.all_eq_true.1 dead_all p hp
  have hok2 := List.all_eq_true.1 alive_all p hp
  have hD := dom_S139 n hn m W hW
  have hn0 : 0 ≤ n 0 := by linarith [hn 0]
  have hW0 := W_nonneg' n hn m W hW
  rcases p with ⟨i, k, ku, triv, neg, sh, ym⟩
  simp only at hi hok hok2 ⊢
  obtain ⟨l1, l2, -, -⟩ := start_kp i hi (n 0) (n (m + 3)) W hD
  beta_reduce at l1 l2
  set F := TierDB.firstL.getD i []
  set c := n (m + 3) with hc
  have hcl : n (ws.length + 1) = c := by rw [hlen]
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = ev F (n 0) W 1 y := fun y hy => by simp [pre2, hy]
  have hE : ∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W :=
    fun s h1 h2 => W_ge_entry n hn m W hW s h1 (by omega)
  have h3 : ∀ s ≤ ws.length, 3 * n s ≤ W := fun s hs => W_ge_3n n hn m W hW s (by omega)
  have hKPIe := kpi_all n hn m W hW i hi ws hws hE h3
  have hKPI0 := kpi_all n hn m W hW i hi [] (by simp) (fun s h1 h2 => by simp at h2; omega)
    (fun s hs => W_ge_3n n hn m W hW s (by simp at hs; omega))
  set π0 := pre2 n W F [] with hπ0
  set π := pre2 n W F ws with hπ
  set q := fun x => ev (TierDB.lastL.getD k []) c W x 19 with hq
  have hval : classVal0 n W F ws k = π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 + π 14 * q 14 +
      π 15 * q 15 + (π 16 * q 16 + π 17 * q 17 + π 18 * q 18) := by
    simp only [classVal0, hcl, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq]; ring
  rw [hval]
  have Z := fun e (h : zeroC e = true) => zeroC_sound (n 0) c W e h hD
  have E := fun e (h : chkA e = true) => chkA_sound e h (n 0) 1 c W hD
  have P := fun e (h : posA e = true) => posA_sound e h (n 0) 1 c W hD
  have f : ∀ y, lev2 y = true → evR (yv (n 0) 1 c W) (fT i y) = π0 y := fun y hy => by rw [evR_fT, h0 y hy]
  have g : ∀ x, evR (yv (n 0) 1 c W) (gT k x) = q x := fun x => by rw [evR_gT]
  rw [← h0 10 rfl, ← h0 11 rfl] at l1; rw [← h0 13 rfl, ← h0 14 rfl] at l2
  have hO10 : 0 ≤ π0 10 := le_trans (abs_nonneg _) l1
  have hO14 : 0 ≤ π0 14 := le_trans (abs_nonneg _) l2
  simp only [aliveOK, Bool.and_eq_true, Bool.or_eq_true] at hok2
  obtain ⟨hkW, hok2⟩ := hok2
  have hqW := kpW_sound k hkW (n 0) c W hD
  have hKP := kp_W π q W hKPIe hqW
  have p18 : 0 ≤ π 18 := le_trans (abs_nonneg _) hKPIe.1
  have hzero : (∀ y, lev2 y = true → π y = 0) → 0 ≤ π 10 * q 10 + π 11 * q 11 + π 12 * q 12 + π 13 * q 13 +
      π 14 * q 14 + π 15 * q 15 + (π 16 * q 16 + π 17 * q 17 + π 18 * q 18) := fun h => by
    rw [h 10 rfl, h 11 rfl, h 12 rfl, h 13 rfl, h 14 rfl, h 15 rfl, h 16 rfl, h 17 rfl, h 18 rfl]; simp
  have hleft := fun L kk h hnz => left_bound (n 0) c W i ym L kk hD π0 f hKPI0 h hnz
  cases ku
  · -- measured row PU (lasts 175, 181)
    simp only [deadOK, Bool.false_eq_true, if_false, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      and_assoc] at hok
    obtain ⟨z10, z11, z12, z15, hok⟩ := hok
    have q10 := Z _ z10; have q11 := Z _ z11; have q12 := Z _ z12; have q15 := Z _ z15
    rw [g] at q10 q11 q12; rw [evR_subE, g, evR_c1E] at q15
    cases triv
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok
      simp only [Bool.false_eq_true, false_or, if_false] at hok2
      obtain ⟨hko, hym2⟩ := hok2
      obtain ⟨hL, hk, hsh01, hshO, hok⟩ := hok
      have hL' := P _ hL; rw [f 14 rfl] at hL'
      have hshv : (sh : ℝ) = 0 ∨ (sh : ℝ) = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hsh01; rcases hsh01 with rfl | rfl <;> simp
      have hsh0 : (0 : ℝ) ≤ sh := by rcases hshv with h | h <;> rw [h] <;> norm_num
      have hV : evR (yv (n 0) 1 c W) (.add (.mul (gT k 13) (fT i 13)) (.mul (gT k 14) (fT i 14))) =
          q 13 * π0 13 + q 14 * π0 14 := by simp only [evR, g, f 13 rfl, f 14 rfl]
      cases neg
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok hk hko hym2
        obtain ⟨hb, hcA, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, -, hYr⟩ := start_Y n hn m W hW i hi false ym hym
        have hk' := E _ hk; rw [f 13 rfl] at hk'
        have hb' := E _ hb; have hcA' := E _ hcA; have hcB' := E _ hcB
        rw [evR_brE, f 14 rfl, f 13 rfl] at hb'
        rw [evR_coreE, hV, f 14 rfl, f 13 rfl] at hcA' hcB'
        push_cast at hb' hcA' hcB'
        have hkor : (sh : ℝ) = 1 ∨ π0 13 ≤ π0 10 := by
          rcases hko with h | h
          · left; simp only [beq_iff_eq] at h; rw [h]; norm_num
          · right; have := E _ h; rw [evR_subE, f 10 rfl, f 13 rfl] at this; linarith
        have hl := hleft (fT i 14) (fT i 13) hym2
        rw [f 14 rfl, f 13 rfl] at hl
        rcases uchain_inv n hn W F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hE h3 with h |
          ⟨G, w, hA, -, τ, hτ, e1, e2, hK, hU⟩
        · exact hzero h
        · rw [hlen] at hU hτ
          have he15 := (kp_ratio π0 π G w hA Y).2 (hYr rfl)
          refine special_P n hn m W hW π0 π q G w Y τ hτ e1 e2 (π0 13) sh hA ?_ hKPIe q10 q11 q12 (by linarith) hqW
            hshv hkor hL' hk' hO10 ?_
          · rcases hK with hK | ⟨-, rfl, rfl, hz0, -, h18⟩
            · exact Or.inl hK
            · exact Or.inr ⟨rfl, rfl, by linarith [hl hz0]⟩
          · intro r he1 _ _ he2 hr
            have := alive_val_Ppos n hn m W hW (G • Y + w) (π 15) τ hτ e1 e2 r hU (π0 14) (π0 13) _ sh he15
              hL'.le hk' hsh0 he1 he2 hb' hcA' hcB'
            linarith
      · simp only [if_true, Bool.and_eq_true, and_assoc] at hok hk hko hym2
        obtain ⟨hb, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, -, hYr⟩ := start_Y n hn m W hW i hi false ym hym
        have hk' := E _ hk; rw [evR_negE', f 13 rfl] at hk'
        have hb' := E _ hb; have hcB' := E _ hcB
        rw [evR_brE, f 14 rfl, evR_negE', f 13 rfl] at hb'
        rw [evR_coreE, hV, f 14 rfl, evR_negE', f 13 rfl] at hcB'
        push_cast at hb' hcB'
        have hkor : (sh : ℝ) = 1 ∨ -π0 13 ≤ π0 10 := by
          rcases hko with h | h
          · left; simp only [beq_iff_eq] at h; rw [h]; norm_num
          · right; have := E _ h; rw [evR_subE, f 10 rfl, evR_negE', f 13 rfl] at this; linarith
        have hl := hleft (fT i 14) (negE (fT i 13)) hym2
        rw [f 14 rfl, evR_negE', f 13 rfl] at hl
        rcases uchain_inv n hn W F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hE h3 with h |
          ⟨G, w, hA, -, τ, hτ, e1, e2, hK, hU⟩
        · exact hzero h
        · rw [hlen] at hU hτ
          have he15 := (kp_ratio π0 π G w hA Y).2 (hYr rfl)
          refine special_P n hn m W hW π0 π q G w Y τ hτ e1 e2 (-π0 13) sh hA ?_ hKPIe q10 q11 q12 (by linarith) hqW
            hshv hkor hL' (by linarith) hO10 ?_
          · rcases hK with hK | ⟨-, rfl, rfl, hz0, -, h18⟩
            · exact Or.inl hK
            · exact Or.inr ⟨rfl, rfl, by linarith [hl hz0]⟩
          · intro r he1 _ _ he2 hr
            have := alive_val_Pneg n hn m W hW (G • Y + w) (π 15) τ hτ e1 e2 r hU (π0 14) (-π0 13) _ sh
              (by rw [he15]; ring) hL'.le (by linarith) hsh0 he1 he2 hb' hcB'
            linarith
    · simp only [if_true, Bool.and_eq_true] at hok
      obtain ⟨⟨zL, zs⟩, zk⟩ := hok
      have l14 := Z _ zL; have l13 := Z _ zs; have l15 := Z _ zk
      rw [f 14 rfl] at l14; rw [f 13 rfl] at l13; rw [f 15 rfl] at l15
      rcases lev2_inv n hn W F ws hws with h | ⟨G, w, ⟨-, -, a3, a4, -, a6⟩, -⟩
      · exact hzero h
      · simp only [← hπ, ← hπ0] at a3 a4 a6
        rw [a3, a4, a6, l13, l14, l15, q10, q11, q12]
        have : 0 ≤ W * π 18 := mul_nonneg hW0 p18
        simp only [zero_mul, mul_zero, zero_add, add_zero, mul_zero]; linarith
  · -- measured row KU (lasts 247, 255)
    simp only [deadOK, if_true, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, and_assoc] at hok
    obtain ⟨z13, z14, z15, z12, hok⟩ := hok
    have q13 := Z _ z13; have q14 := Z _ z14; have q15 := Z _ z15; have q12 := Z _ z12
    rw [g] at q13 q14 q15; simp only [evR, g, evR_c1E] at q12
    cases triv
    · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok
      simp only [Bool.false_eq_true, false_or, if_true] at hok2
      obtain ⟨hko, hym2⟩ := hok2
      obtain ⟨hL, hk, hsh01, hshO, hok⟩ := hok
      have hL' := P _ hL; rw [f 10 rfl] at hL'
      have hshv : (sh : ℝ) = 0 ∨ (sh : ℝ) = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hsh01; rcases hsh01 with rfl | rfl <;> simp
      have hsh0 : (0 : ℝ) ≤ sh := by rcases hshv with h | h <;> rw [h] <;> norm_num
      have hV : evR (yv (n 0) 1 c W) (.add (.mul (gT k 10) (fT i 10)) (.mul (gT k 11) (fT i 11))) =
          q 10 * π0 10 + q 11 * π0 11 := by simp only [evR, g, f 10 rfl, f 11 rfl]
      cases neg
      · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, and_assoc] at hok hk hko hym2
        obtain ⟨hb, hcA, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, hYr, -⟩ := start_Y n hn m W hW i hi true ym hym
        have hk' := E _ hk; rw [f 11 rfl] at hk'
        have hb' := E _ hb; have hcA' := E _ hcA; have hcB' := E _ hcB
        rw [evR_brE, f 10 rfl, f 11 rfl] at hb'
        rw [evR_coreE, hV, f 10 rfl, f 11 rfl] at hcA' hcB'
        push_cast at hb' hcA' hcB'
        have hkor : (sh : ℝ) = 1 ∨ π0 11 ≤ π0 14 := by
          rcases hko with h | h
          · left; simp only [beq_iff_eq] at h; rw [h]; norm_num
          · right; have := E _ h; rw [evR_subE, f 14 rfl, f 11 rfl] at this; linarith
        have hl := hleft (fT i 10) (fT i 11) hym2
        rw [f 10 rfl, f 11 rfl] at hl
        rcases uchain_inv n hn W F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hE h3 with h |
          ⟨G, w, hA, -, τ, hτ, e1, e2, hK, hU⟩
        · exact hzero h
        · rw [hlen] at hU hτ
          have he12 := (kp_ratio π0 π G w hA Y).1 (hYr rfl)
          refine special_K n hn m W hW π0 π q G w Y τ hτ e1 e2 (π0 11) sh hA ?_ hKPIe q13 q14 q15 (by linarith) hqW
            hshv hkor hL' hk' hO14 ?_
          · rcases hK with hK | ⟨-, rfl, rfl, hz0, -, h18⟩
            · exact Or.inl hK
            · exact Or.inr ⟨rfl, rfl, by linarith [hl hz0]⟩
          · intro r he2 _ _ he1 hr
            have := alive_val_Kpos n hn m W hW (G • Y + w) (π 12) τ hτ e1 e2 r hU (π0 10) (π0 11) _ sh he12
              hL'.le hk' hsh0 he2 he1 hb' hcA' hcB'
            linarith
      · simp only [if_true, Bool.and_eq_true, and_assoc] at hok hk hko hym2
        obtain ⟨hb, hcB, hym⟩ := hok
        obtain ⟨Y, hY, hY0, hYr, -⟩ := start_Y n hn m W hW i hi true ym hym
        have hk' := E _ hk; rw [evR_negE', f 11 rfl] at hk'
        have hb' := E _ hb; have hcB' := E _ hcB
        rw [evR_brE, f 10 rfl, evR_negE', f 11 rfl] at hb'
        rw [evR_coreE, hV, f 10 rfl, evR_negE', f 11 rfl] at hcB'
        push_cast at hb' hcB'
        have hkor : (sh : ℝ) = 1 ∨ -π0 11 ≤ π0 14 := by
          rcases hko with h | h
          · left; simp only [beq_iff_eq] at h; rw [h]; norm_num
          · right; have := E _ h; rw [evR_subE, f 14 rfl, evR_negE', f 11 rfl] at this; linarith
        have hl := hleft (fT i 10) (negE (fT i 11)) hym2
        rw [f 10 rfl, evR_negE', f 11 rfl] at hl
        rcases uchain_inv n hn W F Y hY hY0 (kpi_all n hn m W hW i hi) ws hws hE h3 with h |
          ⟨G, w, hA, -, τ, hτ, e1, e2, hK, hU⟩
        · exact hzero h
        · rw [hlen] at hU hτ
          have he12 := (kp_ratio π0 π G w hA Y).1 (hYr rfl)
          refine special_K n hn m W hW π0 π q G w Y τ hτ e1 e2 (-π0 11) sh hA ?_ hKPIe q13 q14 q15 (by linarith) hqW
            hshv hkor hL' (by linarith) hO14 ?_
          · rcases hK with hK | ⟨-, rfl, rfl, hz0, -, h18⟩
            · exact Or.inl hK
            · exact Or.inr ⟨rfl, rfl, by linarith [hl hz0]⟩
          · intro r he2 _ _ he1 hr
            have := alive_val_Kneg n hn m W hW (G • Y + w) (π 12) τ hτ e1 e2 r hU (π0 10) (-π0 11) _ sh
              (by rw [he12]; ring) hL'.le (by linarith) hsh0 he2 he1 hb' hcB'
            linarith
    · simp only [if_true, Bool.and_eq_true] at hok
      obtain ⟨⟨zL, zs⟩, zk⟩ := hok
      have l10 := Z _ zL; have l11 := Z _ zs; have l12 := Z _ zk
      rw [f 10 rfl] at l10; rw [f 11 rfl] at l11; rw [f 12 rfl] at l12
      rcases lev2_inv n hn W F ws hws with h | ⟨G, w, ⟨a1, a2, -, -, a5, -⟩, -⟩
      · exact hzero h
      · simp only [← hπ, ← hπ0] at a1 a2 a5
        rw [a1, a2, a5, l10, l11, l12, q13, q14, q15]
        have : 0 ≤ W * π 18 := mul_nonneg hW0 p18
        simp only [zero_mul, mul_zero, zero_add, add_zero, mul_zero]; linarith

end EL.S139

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.Support EL.S64 EL.Path EL.PrefixKP EL.Letters

/-- the 33 last generators of the class of Proposition S139 (29 of Step 1, 4 special) -/
def lastsAll : List Nat := EL.S139D.lasts ++ [175, 181, 247, 255]

theorem lastsAll_card : lastsAll.length = 33 ∧ lastsAll.Nodup := by decide

/-- **Proposition S139** (the class): for T = m + 4 ≥ 4 and W ≥ W*, every closed word that rises at tier 0 — one of
the 23 starts, every prefix of length m + 2 of middle letters, one of the 33 last generators — has value ≥ 0 -/
theorem S139_class (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (i : Nat) (hi : i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ lastsAll) : 0 ≤ classVal0 n W (TierDB.firstL.getD i []) ws k := by
  rcases List.mem_append.1 hk with hk | hk
  · exact S139_value n hn m W hW i hi ws hws hlen k hk
  · have h := List.all_eq_true.1 (List.all_eq_true.1 dead_cover i hi) k hk
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact S139_special n hn m W hW p hp hi ws hws hlen

end EL.S139
