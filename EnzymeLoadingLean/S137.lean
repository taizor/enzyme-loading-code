/-
  Phase 32: Proposition S137 (closed words without a rise), part 1: the class value and its K and P terms.

  A closed connected word that stays at level 1: first letter, middle letters on tiers 1..L-1 (the prefix, length
  m + 2 with T = m + 4), last letter on tier L.  Its value is Σ_x π_x · E_k(x, final) for the level-1 column of a last
  generator k (42 generators, `genL1`); split into U, K, P terms (`classVal1_split`).
  * S137-KP: for the 42 generators, t_K1 ≥ |t_K2| and t_K1 ≥ |t_c| (K row and mirrored P row; Kronecker checks).
  * With Lemma S136 (c) (`boxe_inv`, the rule bounds W ≥ 3 n_t, W ≥ n_s (2 Π_s + 1) from W ≥ W*), the K and P terms
    are ≥ 0, and ≥ t_K1 - |t_c| when the K (P) part is alive (`S137_KP`).
  The U term ((C1) at the cut L - 1) and the coupled generators are part 2.
-/
import EnzymeLoadingLean.S136
import EnzymeLoadingLean.S91Alive

set_option Elab.async false

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.S91 EL.PrefixKP EL.Path EL.S82 EL.KPStep

/-- the 42 level-1 last generators (indices of TierDB.lastL) -/
def genL1 : List Nat := [26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 50, 52, 53, 54, 60, 61,
  62, 63, 64, 65, 67, 69, 110, 111, 113, 117, 136, 141, 190, 191, 193, 197, 215, 218]

/-- the level-1 column of a last letter, as a tree (n ↦ c) -/
def colT (k x : Nat) : KE := .fac 2 (entryP (EL.Cone.letterOf 2 k) x 19)

/-- S137-KP for a generator: t_K1 ≥ |t_K2|, t_K1 ≥ |t_c| (K: states 5, 6, 4), q₂ ≥ |q₁|, q₂ ≥ |p| (P: 9, 8, 7) -/
def kpOK1 (k : Nat) : Bool :=
  chkA (.add (colT k 5) (negE (colT k 6))) && chkA (.add (colT k 5) (colT k 6)) &&
  chkA (.add (colT k 5) (negE (colT k 4))) && chkA (.add (colT k 5) (colT k 4)) &&
  chkA (.add (colT k 9) (negE (colT k 8))) && chkA (.add (colT k 9) (colT k 8)) &&
  chkA (.add (colT k 9) (negE (colT k 7))) && chkA (.add (colT k 9) (colT k 7))

set_option maxRecDepth 100000 in
theorem kp1_all : genL1.all kpOK1 = true := by decide +kernel

/-- the value of a closed level-1 word: prefix (first letter, middle letters ws), last letter k -/
noncomputable def classVal1 (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (k : Nat) : ℝ :=
  ((List.range' 1 9).map (fun x => pre n W F ws x * ev (EL.Cone.letterOf 2 k) (n (ws.length + 1)) W x 19)).sum

theorem classVal1_split (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (k : Nat) :
    let t := fun x => ev (EL.Cone.letterOf 2 k) (n (ws.length + 1)) W x 19
    classVal1 n W F ws k = Ut (pre n W F ws) t + Kt (pre n W F ws) t + Pt (pre n W F ws) t := by
  intro t; unfold classVal1; rw [sum9]; unfold Ut Kt Pt; ring

theorem evR_colT (a b c W : ℝ) (k x : Nat) :
    evR (yv a b c W) (colT k x) = ev (EL.Cone.letterOf 2 k) c W x 19 := by
  simp only [colT, evR, yv2, ev]

/-- **Proposition S137, the K and P terms**: for T = m + 4 ≥ 4 and W ≥ W*, against every prefix of length m + 2, the
K and P terms of the 42 level-1 last generators are ≥ 0, and ≥ t_K1 - |t_c| (q₂ - |p|) when the K (P) part is alive -/
theorem S137_KP (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 2)
    (k : Nat) (hk : k ∈ genL1) :
    let t := fun x => ev (EL.Cone.letterOf 2 k) (n (ws.length + 1)) W x 19
    0 ≤ Kt (pre n W F ws) t ∧ 0 ≤ Pt (pre n W F ws) t ∧
      (pre n W F ws 4 ≠ 0 → t 5 - |t 4| ≤ Kt (pre n W F ws) t) ∧
      (pre n W F ws 7 ≠ 0 → t 9 - |t 7| ≤ Pt (pre n W F ws) t) := by
  intro t
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  obtain ⟨bK, bP⟩ := boxe_inv n hn W F hF ws hws (fun s hs => W_ge_3n n hn m W hW s (by omega))
    (fun s h1 h2 => W_ge_entry n hn m W hW s h1 (by omega))
  have hc1 := List.all_eq_true.1 kp1_all k hk
  simp only [kpOK1, Bool.and_eq_true] at hc1
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hc1
  have E := fun e (h : chkA e = true) => chkA_sound e h _ _ _ W hD
  have e1 := E _ c1; have e2 := E _ c2; have e3 := E _ c3; have e4 := E _ c4
  have e5 := E _ c5; have e6 := E _ c6; have e7 := E _ c7; have e8 := E _ c8
  simp only [evR, negE, ev_cP, evR_colT] at e1 e2 e3 e4 e5 e6 e7 e8
  have hT : ∀ x, t x = ev (EL.Cone.letterOf 2 k) (n (m + 3)) W x 19 := by intro x; simp only [t, hlen]
  have kK := kterm_boxe _ bK (t 4) (t 5) (t 6) (abs_le.2 ⟨by rw [hT, hT]; push_cast at e1 e2; linarith,
    by rw [hT, hT]; push_cast at e1 e2; linarith⟩) (abs_le.2 ⟨by rw [hT, hT]; push_cast at e3 e4; linarith,
    by rw [hT, hT]; push_cast at e3 e4; linarith⟩)
  have kP := kterm_boxe _ bP (t 7) (t 9) (t 8) (abs_le.2 ⟨by rw [hT, hT]; push_cast at e5 e6; linarith,
    by rw [hT, hT]; push_cast at e5 e6; linarith⟩) (abs_le.2 ⟨by rw [hT, hT]; push_cast at e7 e8; linarith,
    by rw [hT, hT]; push_cast at e7 e8; linarith⟩)
  simp only [kT, pT] at kK kP
  unfold Kt Pt
  refine ⟨by linarith [kK.1], by linarith [kP.1], fun h => by linarith [kK.2 h], fun h => by linarith [kP.2 h]⟩

end EL.S92
