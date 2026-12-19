/-
  Phase 13 (first family, step 3): the alive compensation and the value of a first-family tail.

  * `kp_alive` (S88-KTERM): an entered K triple (|κ| = 1) gives
      s_c κ + k₁ π₅ + k₂ π₆ ≥ −|s_c| + E,   E = k₁ (W − M − 1) − |k₂| (M + 1),  M = 2 Π_t − 2,
    when k₁ ≥ 0 and the K term is ≥ 0 (if E ≥ 0 by Λ ≥ 1, otherwise by the nonnegativity).
  * `alive_le`: a multiplier certificate (`caseTGA`) of s_f − (piece bound of h_{m+1}) + E − |s_c| ≥ 0 on the region of
    `EL.ULowM` (|p| bounded by the coefficientwise absolute value `absP`) gives h_{m+1}(d) ≤ s_f + E − |s_c|.
  * `ff_value`: for a tail whose 16 keys are certified (`ffOK`: a Phase 11 certificate of (C1), or the K-alive and
    P-alive certificates with the dead entries for m ≥ 1 and m = 0), U + K + P ≥ 0 for every single-variable prefix
    (f = 0; K entered; P entered; dead: `pre_class`, `deadkey_bound`).
-/
import EnzymeLoadingLean.FFSem

namespace EL.FF
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.Support EL.S64 EL.KPCov EL.S88Asm EL.ULow
  EL.ULowDom EL.ULowM EL.Chain EL.KPStep EL.PrefixKP EL.Vx EL.S82

/-! ### the K term of an entered triple -/

theorem kp_alive (W M c σ : ℝ) (hc : 1 ≤ c) (hσ : 0 ≤ σ) (hσc : σ ≤ c) (v : Tri) (hv : Good W M c σ v)
    (hv1 : v.1 ≠ 0) (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hK : 0 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2) :
    -|sc| + (k1 * (W - M - 1) - |k2| * (M + 1)) ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  rcases hv with ⟨h1, -, -⟩ | ⟨Λ, y1, y2, hΛ, hy1, hy2, hv1', h2, h3⟩
  · exact absurd h1 hv1
  have hc0 : 0 < c := by linarith
  have hr : Λ * σ / c ≤ Λ := by rw [div_le_iff₀ hc0]; nlinarith
  have e1 : -|sc| ≤ sc * v.1 := by
    have h := abs_mul sc v.1; rw [hv1', mul_one] at h
    have := neg_abs_le (sc * v.1); linarith
  have e2 : k1 * (Λ * (W - M - 1)) ≤ k1 * v.2.1 := by
    apply mul_le_mul_of_nonneg_left _ hk1
    have := (abs_le.1 h2).1; have := (abs_le.1 hy1).1; nlinarith
  have hv3 : |v.2.2| ≤ Λ * (M + 1) := by
    have h4 := abs_sub_abs_le_abs_sub v.2.2 (Λ * y2)
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Λ)] at h4
    nlinarith [mul_le_mul_of_nonneg_left hy2 (by linarith : (0:ℝ) ≤ Λ)]
  have e3 : -(|k2| * (Λ * (M + 1))) ≤ k2 * v.2.2 := by
    have h5 := abs_mul k2 v.2.2
    have h6 := neg_abs_le (k2 * v.2.2)
    nlinarith [mul_le_mul_of_nonneg_left hv3 (abs_nonneg k2)]
  by_cases hE : 0 ≤ k1 * (W - M - 1) - |k2| * (M + 1)
  · have : k1 * (W - M - 1) - |k2| * (M + 1) ≤ Λ * (k1 * (W - M - 1) - |k2| * (M + 1)) := by nlinarith
    nlinarith
  · nlinarith [abs_nonneg sc]

/-! ### the alive certificate -/

def absP (p : Poly) : Poly := p.map (fun t => ((t.1.natAbs : Int), t.2))

theorem eval_absP (y : Nat → ℝ) (hy : ∀ i, 0 ≤ y i) : ∀ p : Poly, |Poly.eval y p| ≤ Poly.eval y (absP p)
  | [] => by simp [absP, Poly.eval]
  | (c, e) :: p => by
    have ih := eval_absP y hy p
    have hm := monoEval_nonneg e y hy
    simp only [absP, List.map_cons, Poly.eval] at ih ⊢
    have h1 : |(c : ℝ) * monoEval y e| = (((c.natAbs : Int)) : ℝ) * monoEval y e := by
      rw [abs_mul, abs_of_nonneg hm, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
    calc |(c : ℝ) * monoEval y e + Poly.eval y p| ≤ |(c : ℝ) * monoEval y e| + |Poly.eval y p| := abs_add_le _ _
      _ ≤ _ := by rw [h1]; linarith

/-- target and constraints of an alive case: s_f − piece + k₁ (W − 2Π + 1) − |k₂| (2Π − 1) − |s_c| -/
def caseTGA (sf s1 s2 sc k1 k2 : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) : Poly × List Poly :=
  let pb := pbP (neg (toM s1)) (neg (toM s2)) key.1 key.2.1 key.2.2.1 key.2.2.2
  (sub (merge (sub (toM sf) pb.1) (sub (Poly.mul (toM k1) (merge (sub mW (Poly.mul (pc_ 2) mP)) one))
      (Poly.mul (absP (toM k2)) (sub (Poly.mul (pc_ 2) mP) one)))) (absP (toM sc)), pb.2 ++ extras key.1)

/-- the region point of `EL.ULowM` on the actual path -/
theorem yM_path (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ i, 0 ≤ yM (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W i := by
  have hsum := XZ_sum n (m + 1)
  have hZe : ZT n (m + 1) = 2 * PiT n (m + 1) - 1 - XT n (m + 1) := by linarith
  have hXq := Xq_one n hn (m + 1) (by omega)
  have hZh := Zhalf n hn (m + 1)
  rw [hZe] at hZh
  exact yM_nonneg _ _ _ _ W (hn _) (hn _) hXq (by linarith) (W_link n hn m W hW)

theorem kpos_of (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (p : List (Int × Nat)) (hp : PG S3 14 p) (h : allNonneg (toM p) = true) :
    0 ≤ kEval (tv (n (m + 2)) (n (m + 3)) W) p := by
  rw [← toM_sound (n (m + 2)) (n (m + 3)) (PiT n (m + 1)) (XT n (m + 1)) W p hp]
  exact Poly.eval_nonneg _ (yM_path n hn m W hW) _ h

/-- **the alive bound**: h_{m+1}(d) ≤ s_f + E − |s_c| on a key certified by `caseTGA` -/
theorem alive_le (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (sf s1p s2p sc k1 k2 : List (Int × Nat)) (hf : PG S3 14 sf) (h1p : PG S3 14 s1p) (h2p : PG S3 14 s2p)
    (hsc : PG S3 14 sc) (hk1 : PG S3 14 k1) (hk2 : PG S3 14 k2) (D : Nat) (cert : List (List Nat × Poly))
    (h : certOK (caseTGA sf s1p s2p sc k1 k2 (decide (Odd (m + 1)),
        decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p), decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p),
        decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))).1
      (caseTGA sf s1p s2p sc k1 k2 (decide (Odd (m + 1)),
        decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s1p), decide (0 ≤ -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p),
        decide (|-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p| ≤ |-kEval (tv (n (m + 2)) (n (m + 3)) W) s2p|))).2
      D cert = true) :
    hT n (m + 1) (-kEval (tv (n (m + 2)) (n (m + 3)) W) s1p, -kEval (tv (n (m + 2)) (n (m + 3)) W) s2p) ≤
      kEval (tv (n (m + 2)) (n (m + 3)) W) sf +
        (kEval (tv (n (m + 2)) (n (m + 3)) W) k1 * (W - (2 * PiT n (m + 1) - 2) - 1) -
          |kEval (tv (n (m + 2)) (n (m + 3)) W) k2| * (2 * PiT n (m + 1) - 2 + 1)) -
        |kEval (tv (n (m + 2)) (n (m + 3)) W) sc| := by
  set b := n (m + 2); set c := n (m + 3)
  set X := XT n (m + 1); set P := PiT n (m + 1)
  have hsum := XZ_sum n (m + 1)
  have hZe : ZT n (m + 1) = 2 * P - 1 - X := by linarith
  have hy0 := yM_path n hn m W hW
  have hP2 := EL.PrefixKP.PiT_pos n hn (m + 1)
  obtain ⟨eB, eC, eP, eX, eZ, eW⟩ := yM_vals b c P X W
  set Y := yM b c P X W
  set u1 := kEval (tv b c W) s1p; set u2 := kEval (tv b c W) s2p
  set f := kEval (tv b c W) sf
  have ef : Poly.eval Y (toM sf) = f := toM_sound b c P X W _ hf
  have e1 : Poly.eval Y (toM s1p) = u1 := toM_sound b c P X W _ h1p
  have e2 : Poly.eval Y (toM s2p) = u2 := toM_sound b c P X W _ h2p
  have esc : Poly.eval Y (toM sc) = kEval (tv b c W) sc := toM_sound b c P X W _ hsc
  have ek1 : Poly.eval Y (toM k1) = kEval (tv b c W) k1 := toM_sound b c P X W _ hk1
  have ek2 : Poly.eval Y (toM k2) = kEval (tv b c W) k2 := toM_sound b c P X W _ hk2
  have asc := eval_absP Y hy0 (toM sc); rw [esc] at asc
  have ak2 := eval_absP Y hy0 (toM k2); rw [ek2] at ak2
  set d1 := -u1; set d2 := -u2
  set s1 := decide (0 ≤ d1); set s2 := decide (0 ≤ d2); set big := decide (|d1| ≤ |d2|)
  set par := decide (Odd (m + 1))
  have ea1 : (if s1 then d1 else -d1) = |d1| := by
    by_cases h' : 0 ≤ d1
    · simp [s1, h', abs_of_nonneg h']
    · simp [s1, h', abs_of_neg (not_le.1 h')]
  have ea2 : (if s2 then d2 else -d2) = |d2| := by
    by_cases h' : 0 ≤ d2
    · simp [s2, h', abs_of_nonneg h']
    · simp [s2, h', abs_of_neg (not_le.1 h')]
  have hc : ∀ x ∈ pieceCons d1 d2 s1 s2 big, 0 ≤ x := by
    simp only [pieceCons, ea1, ea2, List.mem_cons, List.mem_nil_iff, or_false]
    rintro x (rfl | rfl | rfl)
    · exact abs_nonneg _
    · exact abs_nonneg _
    · by_cases hb : |d1| ≤ |d2| <;> simp [big, hb] <;> linarith
  have hpe := pbP_eval Y (neg (toM s1p)) (neg (toM s2p)) par s1 s2 big
  rw [eval_neg, eval_neg, e1, e2, eX, eZ, eP] at hpe
  have hgs : ∀ g ∈ (caseTGA sf s1p s2p sc k1 k2 (par, s1, s2, big)).2, 0 ≤ Poly.eval Y g := by
    intro g hgm
    simp only [caseTGA, List.mem_append] at hgm
    rcases hgm with hgm | hgm
    · have hm' : Poly.eval Y g ∈ (pbP (neg (toM s1p)) (neg (toM s2p)) par s1 s2 big).2.map (Poly.eval Y) :=
        List.mem_map.2 ⟨g, hgm, rfl⟩
      rw [hpe.2] at hm'
      exact hc _ hm'
    · exact extras_nonneg n hn m W hW g hgm
  have hp := certOK_sound Y hy0 _ _ hgs D cert h
  simp only [caseTGA, eval_sub, Poly.eval_merge, Poly.eval_mul, eval_pc, eval_one, ef, hpe.1, ek1, eW, eP] at hp
  have hpb := piece_bound n hn (m + 1) d1 d2 s1 s2 big hc
  rw [hZe] at hpb
  have h2P : 0 ≤ 2 * P - 1 := by linarith
  have := mul_le_mul_of_nonneg_right ak2 h2P
  push_cast at hp
  nlinarith

/-! ### the class test of a first-family tail -/

def tailP (q x : Nat) : List (Int × Nat) := (ct q).getD x []

def mpOK (q : Nat) (mp : List MCert) (key : Bool × Bool × Bool × Bool) : Bool :=
  mp.any (fun e => caseList.getD e.1 (false, false, false, false) == key &&
    certOK (caseTG (tailP q 0) (tailP q 1) (tailP q 2) key).1 (caseTG (tailP q 0) (tailP q 1) (tailP q 2) key).2
      e.2.1 e.2.2)

def alOK (q : Nat) (al : List MCert) (sc k1 k2 : Nat) (key : Bool × Bool × Bool × Bool) : Bool :=
  al.any (fun e => caseList.getD e.1 (false, false, false, false) == key &&
    certOK (caseTGA (tailP q 0) (tailP q 1) (tailP q 2) (tailP q sc) (tailP q k1) (tailP q k2) key).1
      (caseTGA (tailP q 0) (tailP q 1) (tailP q 2) (tailP q sc) (tailP q k1) (tailP q k2) key).2 e.2.1 e.2.2)

def ffKeyOK (q : Nat) (mp ak ap : List MCert) (dv dv0 : List VEntry) (key : Bool × Bool × Bool × Bool) : Bool :=
  mpOK q mp key ||
    (alOK q ak 3 4 5 key && alOK q ap 6 8 7 key &&
      dv.any (fun v => v.1 == key && entryOKF (tailP q 0) (tailP q 1) (tailP q 2) key v.2) &&
      (!key.1 || dv0.any (fun v => v.1 == key && entryOK0F (tailP q 0) (tailP q 1) (tailP q 2) key v.2)))

def ffOK (q : Nat) (mp ak ap : List MCert) (dv dv0 : List VEntry) : Bool :=
  allNonneg (toM (tailP q 4)) && allNonneg (toM (tailP q 8)) && caseList.all (ffKeyOK q mp ak ap dv dv0)

theorem ffOK_of (q : Nat) (mp ak ap : List MCert) (dv dv0 : List VEntry)
    (h1 : allNonneg (toM (tailP q 4)) = true) (h2 : allNonneg (toM (tailP q 8)) = true)
    (h : ∀ k < 16, ffKeyOK q mp ak ap dv dv0 (caseList.getD k (false, false, false, false)) = true) :
    ffOK q mp ak ap dv dv0 = true := by
  unfold ffOK; rw [h1, h2, Bool.true_and, Bool.true_and, List.all_eq_true]; intro key hkey
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hkey
  have := h k (by simpa [caseList] using hk)
  rwa [List.getD_eq_getElem _ _ hk] at this

/-- **the value of a first-family tail** against every single-variable prefix (m ≥ 0, W ≥ W*) -/
theorem ff_value (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1)
    (q : Nat) (hq : q < 2907) (mp ak ap : List MCert) (dv dv0 : List VEntry) (h : ffOK q mp ak ap dv dv0 = true)
    (t : ℕ → ℝ) (ht : ∀ x < 9, t (x + 1) = kEval (tv (n (m + 2)) (n (m + 3)) W) (tailP q x))
    (hK0 : 0 ≤ Kt (pre n W F ws) t) (hP0 : 0 ≤ Pt (pre n W F ws) t) :
    0 ≤ Ut (pre n W F ws) t + Kt (pre n W F ws) t + Pt (pre n W F ws) t := by
  have hg := (ct_rep q hq).2
  have hpg : ∀ x < 9, PG S3 14 (tailP q x) := fun x hx => hg x hx
  simp only [ffOK, Bool.and_eq_true] at h
  obtain ⟨⟨hk1n, hq2n⟩, hall⟩ := h
  set b := n (m + 2); set c := n (m + 3)
  set π := pre n W F ws
  -- the prefix side
  have h89 := (S89_all n m hn W hW).1
  have hW' : 2 * PiT n ws.length - 3 ≤ W := by
    have hP : PiT n (m + 1) = (n (m + 1) + 1) * PiT n m := PiT_succ n m
    have h4 := EL.PrefixKP.PiT_pos n hn m
    have hb1 := hn (m + 2); have hc1 := hn (m + 3); have ha1 := hn (m + 1)
    rw [hlen, hP]
    have : 3 * ((n (m + 1) + 1) * PiT n m) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m := by
      have : 3 ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
      have hp : 0 ≤ (n (m + 1) + 1) * PiT n m := by positivity
      nlinarith
    nlinarith
  rcases S82_U n hn W F hF ws hws hW' t with ⟨hf1, -, -, hy, hUt⟩ | ⟨-, hUt⟩
  swap
  · rw [hUt]; linarith
  rw [hUt]
  -- the tail values
  have t1 := ht 0 (by norm_num); have t2 := ht 1 (by norm_num); have t3 := ht 2 (by norm_num)
  have t4 := ht 3 (by norm_num); have t5 := ht 4 (by norm_num); have t6 := ht 5 (by norm_num)
  have t7 := ht 6 (by norm_num); have t8 := ht 7 (by norm_num); have t9 := ht 8 (by norm_num)
  simp only [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
    show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) + 1 = 5 from rfl, show (5 : ℕ) + 1 = 6 from rfl,
    show (6 : ℕ) + 1 = 7 from rfl, show (7 : ℕ) + 1 = 8 from rfl, show (8 : ℕ) + 1 = 9 from rfl] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  set f := kEval (tv b c W) (tailP q 0)
  set d1 := -kEval (tv b c W) (tailP q 1); set d2 := -kEval (tv b c W) (tailP q 2)
  set y : Row := (π 2, π 3)
  have hUv : t 1 + π 2 * t 2 + π 3 * t 3 = f - ip (d1, d2) y := by
    rw [t1, t2, t3]; simp only [ip, d1, d2, y]; ring
  rw [hUv]
  have hyH : y ∈ Ht n (m + 1) := by rw [← hlen, ← Horig_eq n W]; exact hy
  have hle : ip (d1, d2) y ≤ hT n (m + 1) (d1, d2) := le_h (Ht n (m + 1)) (Ht_ne n _) (d1, d2) y hyH
  set key := (decide (Odd (m + 1)), decide (0 ≤ d1), decide (0 ≤ d2), decide (|d1| ≤ |d2|))
  have hk := List.all_eq_true.1 hall key (mem_caseList _ _ _ _)
  simp only [ffKeyOK, Bool.or_eq_true, Bool.and_eq_true] at hk
  rcases hk with hmp | ⟨⟨⟨hak, hap⟩, hdv⟩, hdv0⟩
  · -- (C1) on the key
    simp only [mpOK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmp
    obtain ⟨e, -, -, hc⟩ := hmp
    have := hT_le_of_case n hn m W hW _ _ _ (hpg 0 (by norm_num)) (hpg 1 (by norm_num)) (hpg 2 (by norm_num))
      e.2.1 e.2.2 hc
    linarith
  -- the K / P / dead classification of the prefix
  set L := ws.length
  set N := sig n L
  have hN := sig_le n hn L
  have hP2 := EL.PrefixKP.PiT_pos n hn L
  have hc1 : 1 ≤ W - N + 1 := by linarith
  have hinv := prefix_inv n hn W (2 * PiT n L - 2) (W - N + 1) hc1 F hF ws hws
    (fun t' ht' => by have := EL.PrefixKP.PiT_mono n hn t' L ht'; linarith)
    (fun t' ht' => by have := n_le_sig n hn t' L ht'; linarith)
  have hσ := sig_nonneg n hn L
  have hσc : N ≤ W - N + 1 := by linarith
  have hPL : PiT n L = PiT n (m + 1) := by rw [hlen]
  by_cases h4 : π 4 = 0
  · by_cases h7 : π 7 = 0
    · -- dead
      have hyd : y ∈ Hd n (m + 1) := by rw [← hlen]; exact (pre_class n W F hF ws hws hf1).2 h4 h7
      have hdead : ip (d1, d2) y ≤ f := by
        rcases Nat.eq_zero_or_pos m with rfl | hm1
        · have hkeq : key = (true, decide (0 ≤ d1), decide (0 ≤ d2), decide (|d1| ≤ |d2|)) := by simp [key]
          rw [hkeq] at hdv0
          simp only [Bool.not_true, Bool.false_eq_true, false_or, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq] at hdv0
          obtain ⟨v, -, -, hv⟩ := hdv0
          exact deadkey_bound0 n hn W hW _ _ _ (hpg 0 (by norm_num)) (hpg 1 (by norm_num)) (hpg 2 (by norm_num))
            _ _ _ v.2 hv rfl rfl rfl y hyd
        · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdv
          obtain ⟨v, -, -, hv⟩ := hdv
          exact deadkey_bound n hn m hm1 W hW _ _ _ (hpg 0 (by norm_num)) (hpg 1 (by norm_num)) (hpg 2 (by norm_num))
            _ _ _ v.2 hv rfl rfl rfl y hyd
      linarith
    · -- P entered
      simp only [alOK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hap
      obtain ⟨e, -, -, hc⟩ := hap
      have hal := alive_le n hn m W hW _ _ _ _ _ _ (hpg 0 (by norm_num)) (hpg 1 (by norm_num)) (hpg 2 (by norm_num))
        (hpg 6 (by norm_num)) (hpg 8 (by norm_num)) (hpg 7 (by norm_num)) e.2.1 e.2.2 hc
      have hq2 := kpos_of n hn m W hW _ (hpg 8 (by norm_num)) hq2n
      have hPt : Pt π t = (pT π).1 * t 7 + (pT π).2.1 * t 9 + (pT π).2.2 * t 8 := by
        simp only [Pt, pT]; ring
      have hka := kp_alive W (2 * PiT n L - 2) (W - N + 1) N hc1 hσ hσc (pT π) hinv.2.2 (by simpa [pT] using h7)
        (t 7) (t 9) (t 8) (by rw [t9]; exact hq2) (by rw [hPt] at hP0; linarith)
      rw [hPL, t7, t8, t9] at hka
      rw [hPt, t7, t8, t9]
      linarith
  · -- K entered
    simp only [alOK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hak
    obtain ⟨e, -, -, hc⟩ := hak
    have hal := alive_le n hn m W hW _ _ _ _ _ _ (hpg 0 (by norm_num)) (hpg 1 (by norm_num)) (hpg 2 (by norm_num))
      (hpg 3 (by norm_num)) (hpg 4 (by norm_num)) (hpg 5 (by norm_num)) e.2.1 e.2.2 hc
    have hk1 := kpos_of n hn m W hW _ (hpg 4 (by norm_num)) hk1n
    have hKt : Kt π t = (kT π).1 * t 4 + (kT π).2.1 * t 5 + (kT π).2.2 * t 6 := by
      simp only [Kt, kT]; ring
    have hka := kp_alive W (2 * PiT n L - 2) (W - N + 1) N hc1 hσ hσc (kT π) hinv.2.1 (by simpa [kT] using h4)
      (t 4) (t 5) (t 6) (by rw [t5]; exact hk1) (by rw [hKt] at hK0; linarith)
    rw [hPL, t4, t5, t6] at hka
    rw [hKt, t4, t5, t6]
    linarith

/-! ### assembling the checks of a key -/

theorem entryOKF_of (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry)
    (hne : key.2.1 ≠ key.2.2.1) (hcov : coverOKF key es = true)
    (hall : es.all (fun e => itemOKF sf s1p s2p key e.1 e.2.1 e.2.2) = true) : entryOKF sf s1p s2p key es = true := by
  simp only [entryOKF, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hne, hcov⟩, hall⟩

theorem entryOK0F_of (sf s1p s2p : List (Int × Nat)) (key : Bool × Bool × Bool × Bool) (es : List Entry)
    (hne : key.2.1 ≠ key.2.2.1) (hcov : coverOK0F key es = true)
    (hall : es.all (fun e => itemOK0F sf s1p s2p key e.1 e.2.1 e.2.2) = true) : entryOK0F sf s1p s2p key es = true := by
  simp only [entryOK0F, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hne, hcov⟩, hall⟩

theorem ffKeyOK_of (q : Nat) (mp ak ap : List MCert) (dv dv0 : List VEntry) (key : Bool × Bool × Bool × Bool)
    (hak : alOK q ak 3 4 5 key = true) (hap : alOK q ap 6 8 7 key = true) (v : VEntry) (hv : v ∈ dv) (hk : v.1 = key)
    (hE : entryOKF (tailP q 0) (tailP q 1) (tailP q 2) key v.2 = true)
    (h0 : key.1 = false ∨ ∃ v0 ∈ dv0, v0.1 = key ∧ entryOK0F (tailP q 0) (tailP q 1) (tailP q 2) key v0.2 = true) :
    ffKeyOK q mp ak ap dv dv0 key = true := by
  unfold ffKeyOK
  rw [Bool.or_eq_true]; right
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hak, hap⟩, ⟨v, hv, hk, hE⟩⟩, ?_⟩
  rcases h0 with h | ⟨v0, hv0, hk0, hE0⟩
  · left; exact h
  · right; exact ⟨v0, hv0, hk0, hE0⟩

end EL.FF
