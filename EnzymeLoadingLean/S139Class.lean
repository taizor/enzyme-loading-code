/-
  Phase 35: Proposition S139 for the last generators of Step 1 (all but 175, 181, 247, 255): the value of every closed
  word that rises at tier 0 is ≥ 0 (`S139_value`), as the sum of the non-KP terms (Step 1, `S139_step1`) and the KP
  terms (Lemma S138 (d), `kp_inv`, and KPPART, `kp_term`).
-/
import EnzymeLoadingLean.S139KP

set_option Elab.async false

namespace EL.S139
open EL EL.S88 EL.Deriv EL.Kron EL.S91 EL.S92 EL.S139D EL.Cones EL.Support EL.S64 EL.Path EL.PrefixKP

/-- the value of a closed word that rises at tier 0: the level-2 prefix row against the level-2 column of the last
letter -/
noncomputable def classVal0 (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (k : Nat) : ℝ :=
  ((List.range' 10 9).map (fun x => pre2 n W F ws x * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W x 19)).sum

theorem classVal0_split (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (k : Nat) :
    classVal0 n W F ws k = val01 n W F ws k +
      (pre2 n W F ws 16 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 16 19 +
       pre2 n W F ws 17 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 17 19 +
       pre2 n W F ws 18 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 18 19) := by
  simp only [classVal0, val01, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

set_option maxRecDepth 100000 in
theorem kpPart_all : EL.S139D.lasts.all kpPartOK = true := by decide +kernel

/-- the facts of a start used by the KP invariant -/
theorem start_kp (i : Nat) (hi : i ∈ EL.S139D.starts) (a c W : ℝ) (hD : Dom a 1 c W) :
    let f := fun y => ev (TierDB.firstL.getD i []) a W 1 y
    |f 11| ≤ f 10 ∧ |f 13| ≤ f 14 ∧ |f 16| ≤ f 18 ∧ |f 17| ≤ f 18 := by
  intro f
  have h := List.all_eq_true.1 startKP_all i hi
  simp only [startKPOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := h
  have E := fun e (h : chkA e = true) => chkA_sound e h a 1 c W hD
  have f1 := E _ e1; have f2 := E _ e2; have f3 := E _ e3; have f4 := E _ e4
  have f5 := E _ e5; have f6 := E _ e6; have f7 := E _ e7; have f8 := E _ e8
  simp only [evR, negE, yv3, ev_cP, evR_fT] at f1 f2 f3 f4 f5 f6 f7 f8
  push_cast at f1 f2 f3 f4 f5 f6 f7 f8
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- the KP terms of a closed word that rises at tier 0 are ≥ 0 (every start, every last generator with KPPART) -/
theorem S139_KP (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (i : Nat) (hi : i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : kpPartOK k = true) :
    0 ≤ pre2 n W (TierDB.firstL.getD i []) ws 16 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 16 19 +
      pre2 n W (TierDB.firstL.getD i []) ws 17 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 17 19 +
      pre2 n W (TierDB.firstL.getD i []) ws 18 * ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 18 19 := by
  have hD := dom_S139 n hn m W hW
  set F := TierDB.firstL.getD i []
  obtain ⟨YK, YP, hYK, hYP, eK, eP, -⟩ := start_ratio i hi (n 0) (n (m + 3)) W hD
  obtain ⟨l1, l2, l3, l4⟩ := start_kp i hi (n 0) (n (m + 3)) W hD
  have h0 : ∀ y, lev2 y = true → pre2 n W F [] y = ev F (n 0) W 1 y := fun y hy => by simp [pre2, hy]
  have hK := kp_inv n hn W F YK YP hYK hYP
    (by rw [h0 12 rfl, h0 11 rfl, h0 10 rfl]; exact eK) (by rw [h0 15 rfl, h0 14 rfl, h0 13 rfl]; exact eP)
    (by rw [h0 11 rfl, h0 10 rfl]; exact l1) (by rw [h0 13 rfl, h0 14 rfl]; exact l2)
    ⟨by rw [h0 16 rfl, h0 18 rfl]; exact l3, by rw [h0 17 rfl, h0 18 rfl]; exact l4⟩ ws hws
    (fun s h1 h2 => W_ge_entry n hn m W hW s h1 (by omega))
    (fun s hs => W_ge_3n n hn m W hW s (by omega))
  -- KPPART
  have hD' : Dom (n 0) 1 (n (ws.length + 1)) W := by rw [hlen]; exact hD
  simp only [kpPartOK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hk
  have E := fun e (h : chkA e = true) => chkA_sound e h (n 0) 1 (n (ws.length + 1)) W hD'
  have f1 := E _ e1; have f2 := E _ e2; have f3 := E _ e3; have f4 := E _ e4
  simp only [evR, negE, yv3, ev_cP, evR_gT] at f1 f2 f3 f4
  push_cast at f1 f2 f3 f4
  refine kp_term _ hK _ _ _ ?_
  rcases abs_cases (ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 16 19) with ⟨a1, -⟩ | ⟨a1, -⟩ <;>
    rcases abs_cases (ev (TierDB.lastL.getD k []) (n (ws.length + 1)) W 17 19) with ⟨a2, -⟩ | ⟨a2, -⟩ <;>
    rw [a1, a2] <;> linarith

/-- **Proposition S139 for the last generators of Step 1**: for T = m + 4 ≥ 4 and W ≥ W*, the value of every closed
word that rises at tier 0 (23 starts, every prefix of length m + 2, the 29 last generators of Step 1) is ≥ 0 -/
theorem S139_value (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (i : Nat) (hi : i ∈ EL.S139D.starts) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ EL.S139D.lasts) :
    0 ≤ classVal0 n W (TierDB.firstL.getD i []) ws k := by
  rw [classVal0_split]
  have h1 := S139_step1 n hn m W hW i hi ws hws hlen k hk
  have h2 := S139_KP n hn m W hW i hi ws hws hlen k (List.all_eq_true.1 kpPart_all k hk)
  linarith

end EL.S139
