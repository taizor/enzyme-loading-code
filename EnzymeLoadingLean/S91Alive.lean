/-
  Phase 30: Proposition S92, alive words: the value of a word whose tail is one of the 48 coupled tails is ≥ 0 when
  the prefix has f = 0, or a live K part, or a live P part.

  * Alive K part (KPStep `Good`, |c| = 1): the K term is ≥ E - |s_c| with E = k₁ (W - m - 1) - |k₂| (m + 1) ≥ 0,
    m = 2 Π' - 2 (`kp_alive`, `prefix_K_alive`; the P part mirrored).
  * Ka (E - |s_c|) ≥ k₁ Dz - s₁ s_c Ka - s₂ k₂ Q for the signs of s_c, k₂, since Ka Π' + b c ≤ W + 1 (`alive_weak`).
  * The alive vector (Ka t₁ + k₁ Dz - s₁ s_c Ka - s₂ k₂ Q, Ka t₂, Ka t₃) lies in a U triangle of the 42 base vectors
    (S91AliveCheck), so it satisfies (C1) (`alive_side`); with the U term t₁ + y·(t₂, t₃) the U and K terms together
    are ≥ 0.  No certificate beyond the 21 base certificates of Phase 28 is used.
  The remaining case (f = 1, K and P parts both dormant: the dead words) is Proposition S92 proper (next phase).
-/
import EnzymeLoadingLean.S91AliveCheck
import EnzymeLoadingLean.S91UExc

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone EL.PrefixKP EL.Path EL.S82 EL.S91U EL.KPStep

theorem chkA_sound (e : KE) (h : chkA e = true) (a b c W : ℝ) (hD : Dom a b c W) : 0 ≤ evR (yv a b c W) e := by
  simp only [chkA, boundA, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hdg, hH⟩, hk⟩ := h
  exact tree_cnV img himg SA wA (by decide) e (by decide) hdg hH hk _ (xv_nonneg a b c W hD)

theorem evR_trT (a b c W : ℝ) (r s e x : Nat) : evR (yv a b c W) (trT r s e x) = tailR r s e x a b c W := by
  simp only [trT, tailR, evR_sumE, evR, yv0, evR_v2T, ev]

/-- the side expression k₁ Dz - s₁ s_c Ka - s₂ k₂ Q -/
noncomputable def sideV (r s e side : Nat) (s1 s2 : Int) (a b c W : ℝ) : ℝ :=
  tailR r s e (rowX side 1) a b c W * Dz a b c W - s1 * (tailR r s e (rowX side 0) a b c W * Ka a b c) -
    s2 * (tailR r s e (rowX side 2) a b c W * Qv a b c W)

theorem evR_sideT (a b c W : ℝ) (r s e side : Nat) (s1 s2 : Int) :
    evR (yv a b c W) (sideT r s e side s1 s2) = sideV r s e side s1 s2 a b c W := by
  simp only [sideT, evR, evR_trT, yv3, ev_dzP, ev_kaP, ev_qP, ev_cP, sideV]; push_cast; ring

theorem evR_avT0 (a b c W : ℝ) (r s e side : Nat) (s1 s2 : Int) :
    evR (yv a b c W) (avT r s e side s1 s2 0) = Ka a b c * tailR r s e 1 a b c W + sideV r s e side s1 s2 a b c W := by
  simp only [avT, if_true, evR, yv3, ev_kaP, evR_trT, evR_sideT]

theorem evR_avT (a b c W : ℝ) (r s e side : Nat) (s1 s2 : Int) (j : Nat) (hj : j ≠ 0) :
    evR (yv a b c W) (avT r s e side s1 s2 j) = Ka a b c * tailR r s e (1 + j) a b c W := by
  simp only [avT, if_neg hj, evR, yv3, ev_kaP, evR_trT]

theorem memA_C1p (n : ℕ → ℝ) (W : ℝ) (m : ℕ) (a b c : ℝ) (hD : Dom a b c W) (v : Nat → KE) (t : Nat)
    (h : memA v t = true) (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) :
    C1p n W m (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2)) := by
  simp only [memA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, h1⟩, h2⟩, h3⟩ := h
  have hT := List.all_eq_true.1 atri_all t (List.mem_range.2 ht)
  simp only [atriOK] at hT
  generalize atriT t = q at h1 h2 h3 hT
  obtain ⟨i, j, k, o⟩ := q
  simp only at h1 h2 h3 hT
  have hD0 := posU_sound _ hT a b c W hD
  have n1 := chkA_sound _ h1 a b c W hD
  have n2 := chkA_sound _ h2 a b c W hD
  have n3 := chkA_sound _ h3 a b c W hD
  simp only [evR_orE, evR_det3T, evR_bvT] at hD0 n1 n2 n3
  intro y hy
  have X1 := hB i y hy
  have X2 := hB j y hy
  have X3 := hB k y hy
  have key := cramerL 1 y.1 y.2 (evR (yv a b c W) (v 0)) (evR (yv a b c W) (v 1)) (evR (yv a b c W) (v 2))
    (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W) (bv j 0 a b c W) (bv j 1 a b c W) (bv j 2 a b c W)
    (bv k 0 a b c W) (bv k 1 a b c W) (bv k 2 a b c W)
  simp only [one_mul] at key
  refine finish3 _ _ _ _ _ _ _ _ key X1 X2 X3 ?_
  cases o
  · right; simp at hD0 n1 n2 n3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; simp at hD0 n1 n2 n3; exact ⟨hD0, n1, n2, n3⟩

/-- **a side of a coupled tail**: k₁ Dz ∓ k₂ Q ≥ 0, and (C1) of the four alive vectors -/
theorem alive_side (r k side : Nat) (tl : List Nat) (h : aliveOK1 r k side tl = true) (n : ℕ → ℝ) (W : ℝ) (m : ℕ)
    (a b c : ℝ) (hD : Dom a b c W) (hB : ∀ i, C1p n W m (bv i 0 a b c W) (bv i 1 a b c W) (bv i 2 a b c W)) :
    0 ≤ sideV r (k / 33) (k % 33) side 0 1 a b c W ∧ 0 ≤ sideV r (k / 33) (k % 33) side 0 (-1) a b c W ∧
    ∀ σ ∈ signs, C1p n W m (Ka a b c * tailR r (k / 33) (k % 33) 1 a b c W + sideV r (k / 33) (k % 33) side σ.1 σ.2 a b c W)
      (Ka a b c * tailR r (k / 33) (k % 33) 2 a b c W) (Ka a b c * tailR r (k / 33) (k % 33) 3 a b c W) := by
  simp only [aliveOK1, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨e1, e2⟩, h4⟩ := h
  have E1 := chkA_sound _ e1 a b c W hD
  have E2 := chkA_sound _ e2 a b c W hD
  rw [evR_sideT] at E1 E2
  refine ⟨E1, E2, ?_⟩
  have gen : ∀ i < 4, C1p n W m
      (Ka a b c * tailR r (k / 33) (k % 33) 1 a b c W +
        sideV r (k / 33) (k % 33) side (signs.getD i (0, 0)).1 (signs.getD i (0, 0)).2 a b c W)
      (Ka a b c * tailR r (k / 33) (k % 33) 2 a b c W) (Ka a b c * tailR r (k / 33) (k % 33) 3 a b c W) := by
    intro i hi
    have hm := memA_C1p n W m a b c hD _ _ (h4 i hi) hB
    rw [evR_avT0, evR_avT _ _ _ _ _ _ _ _ _ _ 1 one_ne_zero, evR_avT _ _ _ _ _ _ _ _ _ _ 2 two_ne_zero] at hm
    exact hm
  intro σ hσ
  simp only [signs, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact gen 0 (by norm_num)
  · exact gen 1 (by norm_num)
  · exact gen 2 (by norm_num)
  · exact gen 3 (by norm_num)

/-! ### the K term of an alive prefix -/

/-- an alive K triple: the K term is ≥ E - |s_c| -/
theorem kp_alive (W m c σ : ℝ) (hc : 1 ≤ c) (hσ0 : 0 ≤ σ) (hσ : σ ≤ c) (v : Tri) (hv : Good W m c σ v)
    (hx : v.1 ≠ 0) (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hE : 0 ≤ k1 * (W - m - 1) - |k2| * (m + 1)) :
    k1 * (W - m - 1) - |k2| * (m + 1) - |sc| ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  rcases hv with ⟨h1, -, -⟩ | ⟨Λ, y1, y2, hΛ, hy1, hy2, hxx, hd1, hd2⟩
  · exact absurd h1 hx
  · have hc0 : 0 < c := by linarith
    have hq : Λ * σ / c ≤ Λ := by rw [div_le_iff₀ hc0]; nlinarith
    have hm0 : 0 ≤ m := le_trans (abs_nonneg _) hy1
    have p1 : -|sc| ≤ sc * v.1 := by
      have : |sc * v.1| = |sc| := by rw [abs_mul, hxx, mul_one]
      linarith [neg_abs_le (sc * v.1)]
    have p2 : k1 * (Λ * (W - m) - Λ) ≤ k1 * v.2.1 := by
      apply mul_le_mul_of_nonneg_left _ hk1
      have := (abs_le.1 hd1).1; have := (abs_le.1 hy1).1; nlinarith
    have p3 : -(|k2| * (Λ * m + Λ)) ≤ k2 * v.2.2 := by
      have hz : |v.2.2| ≤ Λ * m + Λ := by
        have := abs_sub_abs_le_abs_sub v.2.2 (Λ * y2)
        have : |Λ * y2| ≤ Λ * m := by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
        linarith
      have : |k2 * v.2.2| ≤ |k2| * (Λ * m + Λ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      linarith [neg_abs_le (k2 * v.2.2)]
    have hL := mul_nonneg (sub_nonneg.2 hΛ) hE
    nlinarith

/-- **the K term of an alive single-variable prefix** (KTERM): K part alive (π₄ ≠ 0) -/
theorem prefix_K_alive (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (hx : pre n W F ws 4 ≠ 0)
    (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1)
    (hE : 0 ≤ k1 * (W - (2 * PiT n ws.length - 2) - 1) - |k2| * (2 * PiT n ws.length - 2 + 1)) :
    k1 * (W - (2 * PiT n ws.length - 2) - 1) - |k2| * (2 * PiT n ws.length - 2 + 1) - |sc| ≤
      sc * pre n W F ws 4 + k1 * pre n W F ws 5 + k2 * pre n W F ws 6 := by
  set L := ws.length
  set N := sig n L
  have hN := sig_le n hn L
  have hP2 := PiT_pos n hn L
  have hc : 1 ≤ W - N + 1 := by linarith
  have hinv := prefix_inv n hn W (2 * PiT n L - 2) (W - N + 1) hc F hF ws hws
    (fun t ht => by have := PiT_mono n hn t L ht; linarith)
    (fun t ht => by have := n_le_sig n hn t L ht; linarith)
  exact kp_alive W _ (W - N + 1) N hc (sig_nonneg n hn L) (by linarith) _ hinv.2.1 hx sc k1 k2 hk1 hE

/-- **the P term of an alive prefix** (mirrored): P part alive (π₇ ≠ 0), P row (p, q₁, q₂) with lead q₂ -/
theorem prefix_P_alive (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (hx : pre n W F ws 7 ≠ 0)
    (p q1 q2 : ℝ) (hq2 : 0 ≤ q2)
    (hE : 0 ≤ q2 * (W - (2 * PiT n ws.length - 2) - 1) - |q1| * (2 * PiT n ws.length - 2 + 1)) :
    q2 * (W - (2 * PiT n ws.length - 2) - 1) - |q1| * (2 * PiT n ws.length - 2 + 1) - |p| ≤
      p * pre n W F ws 7 + q1 * pre n W F ws 8 + q2 * pre n W F ws 9 := by
  set L := ws.length
  set N := sig n L
  have hN := sig_le n hn L
  have hP2 := PiT_pos n hn L
  have hc : 1 ≤ W - N + 1 := by linarith
  have hinv := prefix_inv n hn W (2 * PiT n L - 2) (W - N + 1) hc F hF ws hws
    (fun t ht => by have := PiT_mono n hn t L ht; linarith)
    (fun t ht => by have := n_le_sig n hn t L ht; linarith)
  have := kp_alive W _ (W - N + 1) N hc (sig_nonneg n hn L) (by linarith) _ hinv.2.2 hx p q2 q1 hq2 hE
  simp only [pT] at this; linarith

/-- the bound with m = 2 Π' - 2 from the side expressions (Ka Π' + b c ≤ W + 1) -/
theorem alive_weak (a b c W P sc k1 k2 : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha : 1 ≤ a) (hP : 2 ≤ P)
    (hreg : Ka a b c * P + b * c ≤ W + 1)
    (h1 : 0 ≤ k1 * Dz a b c W - (0 : ℤ) * (sc * Ka a b c) - (1 : ℤ) * (k2 * Qv a b c W))
    (h2 : 0 ≤ k1 * Dz a b c W - (0 : ℤ) * (sc * Ka a b c) - (-1 : ℤ) * (k2 * Qv a b c W)) :
    0 ≤ k1 ∧ 0 ≤ k1 * (W - (2 * P - 2) - 1) - |k2| * (2 * P - 2 + 1) ∧
    ∃ σ ∈ signs, k1 * Dz a b c W - σ.1 * (sc * Ka a b c) - σ.2 * (k2 * Qv a b c W) ≤
      Ka a b c * (k1 * (W - (2 * P - 2) - 1) - |k2| * (2 * P - 2 + 1) - |sc|) := by
  push_cast at h1 h2
  have hK : 6 ≤ Ka a b c := by unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ c + 2) (by norm_num) (by linarith)]
  set K := Ka a b c with hKdef
  set z := W + 1 - b * c with hz
  have hzP : K * P ≤ z := by rw [hz]; linarith
  have hQ : Qv a b c W = 2 * z - K := by simp [Qv, hz, hKdef]
  have hDz : Dz a b c W = K * (W + 1) - 2 * z := by simp [Dz, hz, hKdef]
  rw [hQ, hDz] at h1 h2 ⊢
  have hbc : 0 ≤ b * c := by nlinarith
  have hW1 : 0 < W + 1 := by nlinarith
  have hDz0 : 0 < K * (W + 1) - 2 * z := by rw [hz]; nlinarith [mul_le_mul_of_nonneg_right hK hW1.le]
  have hk : 0 ≤ k1 := by
    by_contra hneg; push Not at hneg
    have : k1 * (K * (W + 1) - 2 * z) < 0 := mul_neg_of_neg_of_pos hneg hDz0
    linarith
  have hQ0 : 0 ≤ 2 * z - K := by nlinarith
  have e1 : k1 * (K * (W + 1) - 2 * z) ≤ k1 * (K * (W + 1) - 2 * (K * P)) := mul_le_mul_of_nonneg_left (by linarith) hk
  have e2 : |k2| * (2 * (K * P) - K) ≤ |k2| * (2 * z - K) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have key : K * (k1 * (W - (2 * P - 2) - 1) - |k2| * (2 * P - 2 + 1)) =
      k1 * (K * (W + 1) - 2 * (K * P)) - |k2| * (2 * (K * P) - K) := by ring
  have hab : 0 ≤ k1 * (K * (W + 1) - 2 * z) - |k2| * (2 * z - K) := by
    rcases abs_cases k2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have hK0 : 0 < K := by linarith
  refine ⟨hk, ?_, ?_⟩
  · have : 0 ≤ K * (k1 * (W - (2 * P - 2) - 1) - |k2| * (2 * P - 2 + 1)) := by rw [key]; linarith
    exact nonneg_of_mul_nonneg_right (by linarith) hK0
  · rcases abs_cases sc with ⟨hs, hs0⟩ | ⟨hs, hs0⟩ <;> rcases abs_cases k2 with ⟨hk2, hk20⟩ | ⟨hk2, hk20⟩
    · refine ⟨(1, 1), by simp [signs], ?_⟩; simp only [Int.cast_one]; rw [hs]; rw [hk2] at e2 key; nlinarith
    · refine ⟨(1, -1), by simp [signs], ?_⟩; simp only [Int.cast_one, Int.cast_neg]; rw [hs]; rw [hk2] at e2 key
      nlinarith
    · refine ⟨(-1, 1), by simp [signs], ?_⟩; simp only [Int.cast_one, Int.cast_neg]; rw [hs]; rw [hk2] at e2 key
      nlinarith
    · refine ⟨(-1, -1), by simp [signs], ?_⟩; simp only [Int.cast_one, Int.cast_neg]; rw [hs]; rw [hk2] at e2 key
      nlinarith

/-- the alive entry of a coupled tail -/
theorem alive_entry (r s e : Nat) (hr : r < 144) (hcp : coupled r s e) :
    ∃ q ∈ S91AliveData.aliveH, q.1 = r ∧ q.2.1 = 33 * s + e := by
  have h1 := List.all_eq_true.1 alive_cover r (List.mem_range.2 hr)
  have h2 := List.all_eq_true.1 h1 _ hcp
  simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨q, hq, h3, h4⟩ := h2
  exact ⟨q, hq, h3, h4⟩

/-- **Proposition S92, alive words**: for T = m + 4 ≥ 4 and W ≥ W*, the value of a word whose tail is one of the 48
coupled tails is ≥ 0 when the prefix has f = 0 (π₁ = 0), a live K part (π₄ ≠ 0) or a live P part (π₇ ≠ 0) -/
theorem S92_alive (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33) (hcp : coupled r s e)
    (hcase : pre n W F ws 1 = 0 ∨ pre n W F ws 4 ≠ 0 ∨ pre n W F ws 7 ≠ 0) :
    0 ≤ classVal2 n W F ws r s e := by
  obtain ⟨hK, hPt⟩ := S91_KP n hn m W hW F hF ws hws hlen r s e hr hs he
  obtain ⟨h1, -, -, h4, -⟩ := S89_all n m hn W hW
  have ha : 1 ≤ n (m + 1) := hn _
  have hb : 1 ≤ n (m + 2) := hn _
  have hc : 1 ≤ n (m + 3) := hn _
  have hP := PiT_pos n hn m
  have hD : Dom (n (m + 1)) (n (m + 2)) (n (m + 3)) W := ⟨ha, hb, hc, by nlinarith⟩
  have hreg : Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) * PiT n m + n (m + 2) * n (m + 3) ≤ W + 1 := by
    unfold Ka; linarith
  have hKa : 6 ≤ Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) := by
    unfold Ka; nlinarith [mul_le_mul hb (by linarith : (3 : ℝ) ≤ n (m + 3) + 2) (by norm_num) (by linarith)]
  have hWP : 2 * PiT n m - 3 ≤ W := by
    have e1 : 6 * PiT n m ≤ Ka (n (m + 1)) (n (m + 2)) (n (m + 3)) * PiT n m :=
      mul_le_mul_of_nonneg_right hKa (by linarith)
    have e2 : 0 ≤ n (m + 2) * n (m + 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hB := fun i => base_C1p n hn m W hW i
  obtain ⟨q, hq, hq1, hq2⟩ := alive_entry r s e hr hcp
  have hal := alive_all q hq
  simp only [aliveOK, Bool.and_eq_true] at hal
  rw [hq1, hq2] at hal
  have hs33 : (33 * s + e) / 33 = s := by omega
  have he33 : (33 * s + e) % 33 = e := by omega
  obtain ⟨A0, A1⟩ := hal
  have S0 := alive_side r _ 0 _ A0 n W m _ _ _ hD hB
  have S1 := alive_side r _ 1 _ A1 n W m _ _ _ hD hB
  rw [hs33, he33] at S0 S1
  subst hlen
  rw [classVal2_split]
  set a := n (ws.length + 1)
  set b := n (ws.length + 2)
  set c := n (ws.length + 3)
  set t := fun x => tailR r s e x a b c W with ht
  set K := Ka a b c
  have hK0 : 0 < K := by linarith
  rcases S82_U n hn W F hF ws hws hWP t with ⟨f1, -, -, hy, hU⟩ | ⟨-, hU⟩
  · rcases hcase with h0 | hx | hx
    · rw [f1] at h0; norm_num at h0
    · -- the K part is alive
      obtain ⟨E1, E2, C⟩ := S0
      have hS : ∀ s1 s2 : ℤ, sideV r s e 0 s1 s2 a b c W = tailR r s e 5 a b c W * Dz a b c W -
          s1 * (tailR r s e 4 a b c W * Ka a b c) - s2 * (tailR r s e 6 a b c W * Qv a b c W) := by
        intro s1 s2; simp only [sideV, rowX]; norm_num
      rw [hS] at E1 E2
      obtain ⟨hk1, hE, σ, hσ, hle⟩ := alive_weak a b c W (PiT n ws.length) (tailR r s e 4 a b c W) (tailR r s e 5 a b c W) (tailR r s e 6 a b c W) hb hc ha hP hreg E1 E2
      have hKt := prefix_K_alive n hn W F hF ws hws hWP hx (tailR r s e 4 a b c W) (tailR r s e 5 a b c W) (tailR r s e 6 a b c W) hk1 hE
      have hC := C σ hσ _ hy
      rw [hS] at hC
      simp only at hC
      have hmul := mul_le_mul_of_nonneg_left hKt hK0.le
      rw [hU]
      simp only [Kt, Pt, ht] at hK hPt ⊢
      have key : 0 ≤ K * (tailR r s e 1 a b c W + pre n W F ws 2 * tailR r s e 2 a b c W + pre n W F ws 3 * tailR r s e 3 a b c W + (tailR r s e 4 a b c W * pre n W F ws 4 +
          tailR r s e 5 a b c W * pre n W F ws 5 + tailR r s e 6 a b c W * pre n W F ws 6)) := by
        linarith
      have := nonneg_of_mul_nonneg_right key hK0
      linarith
    · -- the P part is alive
      obtain ⟨E1, E2, C⟩ := S1
      have hS : ∀ s1 s2 : ℤ, sideV r s e 1 s1 s2 a b c W = tailR r s e 9 a b c W * Dz a b c W -
          s1 * (tailR r s e 7 a b c W * Ka a b c) - s2 * (tailR r s e 8 a b c W * Qv a b c W) := by
        intro s1 s2; simp only [sideV, rowX]; norm_num
      rw [hS] at E1 E2
      obtain ⟨hk1, hE, σ, hσ, hle⟩ := alive_weak a b c W (PiT n ws.length) (tailR r s e 7 a b c W) (tailR r s e 9 a b c W) (tailR r s e 8 a b c W) hb hc ha hP hreg E1 E2
      have hKt := prefix_P_alive n hn W F hF ws hws hWP hx (tailR r s e 7 a b c W) (tailR r s e 8 a b c W) (tailR r s e 9 a b c W) hk1 hE
      have hC := C σ hσ _ hy
      rw [hS] at hC
      simp only at hC
      have hmul := mul_le_mul_of_nonneg_left hKt hK0.le
      rw [hU]
      simp only [Kt, Pt, ht] at hK hPt ⊢
      have key : 0 ≤ K * (tailR r s e 1 a b c W + pre n W F ws 2 * tailR r s e 2 a b c W + pre n W F ws 3 * tailR r s e 3 a b c W + (tailR r s e 7 a b c W * pre n W F ws 7 +
          tailR r s e 8 a b c W * pre n W F ws 8 + tailR r s e 9 a b c W * pre n W F ws 9)) := by
        linarith
      have := nonneg_of_mul_nonneg_right key hK0
      linarith
  · rw [hU]; linarith

/-- **the class that rises at L - 2, except the dead words of the coupled tails**: the value is ≥ 0 unless the tail
is coupled and the prefix has f = 1 with both K and P parts dormant (π₄ = π₇ = 0) -/
theorem S91_class_alive (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m)
    (r s e : Nat) (hr : r < 144) (hs : s < 28) (he : e < 33)
    (hnd : ¬ (coupled r s e ∧ pre n W F ws 1 ≠ 0 ∧ pre n W F ws 4 = 0 ∧ pre n W F ws 7 = 0)) :
    0 ≤ classVal2 n W F ws r s e := by
  by_cases hcp : coupled r s e
  · refine S92_alive n hn m W hW F hF ws hws hlen r s e hr hs he hcp ?_
    by_contra hc
    push Not at hc
    exact hnd ⟨hcp, hc.1, hc.2.1, hc.2.2⟩
  · exact S91_class_all n hn m W hW F hF ws hws hlen r s e hr hs he hcp

end EL.S91
