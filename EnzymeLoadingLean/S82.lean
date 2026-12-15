/-
  Phase 09 (A3, B5-B6, G): Proposition S82 for the class S88 (rise at L - 1, cut L - 2) and the K / P terms of every
  word of the class.

  * `classVal`: the value of the class for a word (first letter F, middle letters ws on tiers 1..L-2, a rise generator
    i on tier L - 1 and a last generator j on tier L): the sum over the state paths that stay on level 1 up to the cut,
    go to level 2 with the rise letter and end in the final state 19 with the last letter.
  * `classVal_tail`: = Σ_x π_x t_x with π the prefix row (`EL.PrefixKP.pre`) and t the generator tail (`realTail`).
  * `S82_split`: = U term + K term + P term (states 1..3, 4..6, 7..9: (f, e₁, e₂), (c, d₁, d₂), (p, q₁, q₂));
    `S82_U`: the U term is f (s_f + s₁ y₁ + s₂ y₂) with f ∈ {0, 1} and, for f = 1, y in the box and in `Horig`;
    for f = 0 (u_K, u_P first letters or a vanishing prefix) the U term is 0.
  * `S82_class`: for a pair (r, e) of the 4,752 with a nonzero tail, the tail is the stored tail of its class
    (`tail_of_class`), so t evaluates the class polynomials at (b, c, W) = (n_{L-1}, n_L, W).
  * `KP_nonneg`: on the region W + 1 ≥ b (c + 2) Π_{L-2} + b c (Lemma S89) with L - 2 ≥ 1, the K term and the P term of
    every word of the class are ≥ 0, for all 4,752 pairs: the K rows of all 2,907 classes are (as stored polynomials)
    the K rows of the 1,178 representatives, the mirrored P rows likewise (`P_mirror`), every representative passes the
    coefficient test (`kcls_0` … `kcls_58`, `kp_row_sound`), and the prefix bound `prefix_K` / `prefix_P` applies.
-/
import EnzymeLoadingLean.PrefixKP
import EnzymeLoadingLean.KPCovA
import EnzymeLoadingLean.KPCovB
import EnzymeLoadingLean.KPCovC
import EnzymeLoadingLean.BothG

namespace EL.S82
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.PrefixKP EL.KPCov EL.Path EL.Tails EL.Cone

/-- the value of the class S88 of a word: level 1 up to the cut, rise with R_i, end with E_j -/
noncomputable def classVal (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) : ℝ :=
  ((List.range' 1 9).map (fun x => (lev2.map (fun m => pre n W F ws x * ev (letterOf 1 i) (n (ws.length + 1)) W x m *
    ev (letterOf 2 j) (n (ws.length + 2)) W m 19)).sum)).sum

theorem classVal_tail (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) :
    classVal n W F ws i j = ((List.range' 1 9).map (fun x => pre n W F ws x *
      realTail i j x (n (ws.length + 1)) (n (ws.length + 2)) W)).sum := by
  unfold classVal realTail
  congr 1; apply List.map_congr_left; intro x _
  rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro m _; ring

/-- the U, K and P terms of a prefix row π against a tail t -/
def Ut (π t : ℕ → ℝ) : ℝ := π 1 * t 1 + π 2 * t 2 + π 3 * t 3
def Kt (π t : ℕ → ℝ) : ℝ := t 4 * π 4 + t 5 * π 5 + t 6 * π 6
def Pt (π t : ℕ → ℝ) : ℝ := t 7 * π 7 + t 8 * π 8 + t 9 * π 9

/-- **S82 (structure)**: the class value is the U term plus the K term plus the P term -/
theorem S82_split (n : ℕ → ℝ) (W : ℝ) (F : Ent) (ws : List Ent) (i j : Nat) :
    classVal n W F ws i j =
      Ut (pre n W F ws) (fun x => realTail i j x (n (ws.length + 1)) (n (ws.length + 2)) W) +
      Kt (pre n W F ws) (fun x => realTail i j x (n (ws.length + 1)) (n (ws.length + 2)) W) +
      Pt (pre n W F ws) (fun x => realTail i j x (n (ws.length + 1)) (n (ws.length + 2)) W) := by
  rw [classVal_tail, sum9]; unfold Ut Kt Pt; ring

/-- **S82 (U term)**: f (s_f + s₁ y₁ + s₂ y₂) with f ∈ {0, 1}; for f = 1 the ratio y lies in the box and in `Horig` -/
theorem S82_U (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hW : 2 * PiT n ws.length - 3 ≤ W) (t : ℕ → ℝ) :
    (pre n W F ws 1 = 1 ∧ |pre n W F ws 2| ≤ 2 * PiT n ws.length - 2 ∧ |pre n W F ws 3| ≤ 2 * PiT n ws.length - 2 ∧
      (pre n W F ws 2, pre n W F ws 3) ∈ Horig n W ws.length ∧
      Ut (pre n W F ws) t = t 1 + pre n W F ws 2 * t 2 + pre n W F ws 3 * t 3) ∨
    (pre n W F ws 1 = 0 ∧ Ut (pre n W F ws) t = 0) := by
  set L := ws.length
  have hN := sig_le n hn L
  have hP2 := PiT_pos n hn L
  have hc : 1 ≤ W - sig n L + 1 := by linarith
  have h := (prefix_inv n hn W (2 * PiT n L - 2) (W - sig n L + 1) hc F hF ws hws
    (fun s hs => by have := PiT_mono n hn s L hs; linarith)
    (fun s hs => by have := n_le_sig n hn s L hs; linarith)).1
  rcases h with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩
  · left; exact ⟨e1, e2, e3, e4, by unfold Ut; rw [e1]; ring⟩
  · right; exact ⟨e1, by unfold Ut; rw [e1, e2, e3]; ring⟩

/-! ### the K / P terms of every word of the class -/

theorem kcls_all (j : Nat) (hj : j < 1178) : kclsOK j = true := by
  have hm : ∀ lo len, (List.range' lo len).all kclsOK = true → lo ≤ j → j < lo + len → kclsOK j = true :=
    fun lo len h h1 h2 => List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩)
  obtain ⟨i, hi⟩ : ∃ i, i = j / 20 := ⟨_, rfl⟩
  have hi' : i < 59 := by omega
  interval_cases i
  · exact hm _ _ kcls_0 (by omega) (by omega)
  · exact hm _ _ kcls_1 (by omega) (by omega)
  · exact hm _ _ kcls_2 (by omega) (by omega)
  · exact hm _ _ kcls_3 (by omega) (by omega)
  · exact hm _ _ kcls_4 (by omega) (by omega)
  · exact hm _ _ kcls_5 (by omega) (by omega)
  · exact hm _ _ kcls_6 (by omega) (by omega)
  · exact hm _ _ kcls_7 (by omega) (by omega)
  · exact hm _ _ kcls_8 (by omega) (by omega)
  · exact hm _ _ kcls_9 (by omega) (by omega)
  · exact hm _ _ kcls_10 (by omega) (by omega)
  · exact hm _ _ kcls_11 (by omega) (by omega)
  · exact hm _ _ kcls_12 (by omega) (by omega)
  · exact hm _ _ kcls_13 (by omega) (by omega)
  · exact hm _ _ kcls_14 (by omega) (by omega)
  · exact hm _ _ kcls_15 (by omega) (by omega)
  · exact hm _ _ kcls_16 (by omega) (by omega)
  · exact hm _ _ kcls_17 (by omega) (by omega)
  · exact hm _ _ kcls_18 (by omega) (by omega)
  · exact hm _ _ kcls_19 (by omega) (by omega)
  · exact hm _ _ kcls_20 (by omega) (by omega)
  · exact hm _ _ kcls_21 (by omega) (by omega)
  · exact hm _ _ kcls_22 (by omega) (by omega)
  · exact hm _ _ kcls_23 (by omega) (by omega)
  · exact hm _ _ kcls_24 (by omega) (by omega)
  · exact hm _ _ kcls_25 (by omega) (by omega)
  · exact hm _ _ kcls_26 (by omega) (by omega)
  · exact hm _ _ kcls_27 (by omega) (by omega)
  · exact hm _ _ kcls_28 (by omega) (by omega)
  · exact hm _ _ kcls_29 (by omega) (by omega)
  · exact hm _ _ kcls_30 (by omega) (by omega)
  · exact hm _ _ kcls_31 (by omega) (by omega)
  · exact hm _ _ kcls_32 (by omega) (by omega)
  · exact hm _ _ kcls_33 (by omega) (by omega)
  · exact hm _ _ kcls_34 (by omega) (by omega)
  · exact hm _ _ kcls_35 (by omega) (by omega)
  · exact hm _ _ kcls_36 (by omega) (by omega)
  · exact hm _ _ kcls_37 (by omega) (by omega)
  · exact hm _ _ kcls_38 (by omega) (by omega)
  · exact hm _ _ kcls_39 (by omega) (by omega)
  · exact hm _ _ kcls_40 (by omega) (by omega)
  · exact hm _ _ kcls_41 (by omega) (by omega)
  · exact hm _ _ kcls_42 (by omega) (by omega)
  · exact hm _ _ kcls_43 (by omega) (by omega)
  · exact hm _ _ kcls_44 (by omega) (by omega)
  · exact hm _ _ kcls_45 (by omega) (by omega)
  · exact hm _ _ kcls_46 (by omega) (by omega)
  · exact hm _ _ kcls_47 (by omega) (by omega)
  · exact hm _ _ kcls_48 (by omega) (by omega)
  · exact hm _ _ kcls_49 (by omega) (by omega)
  · exact hm _ _ kcls_50 (by omega) (by omega)
  · exact hm _ _ kcls_51 (by omega) (by omega)
  · exact hm _ _ kcls_52 (by omega) (by omega)
  · exact hm _ _ kcls_53 (by omega) (by omega)
  · exact hm _ _ kcls_54 (by omega) (by omega)
  · exact hm _ _ kcls_55 (by omega) (by omega)
  · exact hm _ _ kcls_56 (by omega) (by omega)
  · exact hm _ _ kcls_57 (by omega) (by omega)
  · exact hm _ _ kcls_58 (by omega) (by omega)

theorem krep_lt : (List.range 1178).all (fun j => decide (gd TailData.kRepC j 0 < 2907)) = true := by decide +kernel

theorem krep_bound (j : Nat) (hj : j < 1178) : gd TailData.kRepC j 0 < 2907 := by
  have := List.all_eq_true.1 krep_lt j (List.mem_range.2 hj); simpa using this

/-- the coefficient test of a representative, read as an inequality at (b, c, W) -/
theorem rep_ineq (j : Nat) (hj : j < 1178) (b c μ W : ℝ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hμ : 7 ≤ μ)
    (hR : (μ + 1) * (b * c + 2 * b - 2) + 2 * b * c ≤ 2 * (W - μ)) :
    0 ≤ kEval (tv b c W) ((ct (gd TailData.kRepC j 0)).getD 4 []) ∧
      |kEval (tv b c W) ((ct (gd TailData.kRepC j 0)).getD 3 [])| +
        |kEval (tv b c W) ((ct (gd TailData.kRepC j 0)).getD 5 [])| * μ ≤
        kEval (tv b c W) ((ct (gd TailData.kRepC j 0)).getD 4 []) * (W - μ) := by
  have hq := krep_bound j hj
  have hg := (ct_rep _ hq).2
  exact kp_row_sound _ _ _ (hg 3 (by norm_num)) (hg 4 (by norm_num)) (hg 5 (by norm_num)) (kcls_all j hj) b c μ W
    hb hc hμ hR

/-- the tail of a pair at the cut, in terms of the stored class tail -/
theorem tail_vals (r e : Nat) (hr : r < 144) (he : e < 33) (hc0 : pc r e ≠ 0) (b c W : ℝ) (x : Nat) (hx : x < 9) :
    realTail (riseL.getD r 0) (lastL.getD e 0) (x + 1) b c W = kEval (tv b c W) ((ct (pc r e - 1)).getD x []) := by
  have := (rt_eq r e x hr he hx b c W).1
  unfold rt at this; rw [this, (tail_of_class r e hr he hc0).2]

theorem tail_vals_zero (r e : Nat) (hr : r < 144) (he : e < 33) (hc0 : pc r e = 0) (b c W : ℝ) (x : Nat) (hx : x < 9) :
    realTail (riseL.getD r 0) (lastL.getD e 0) (x + 1) b c W = 0 := by
  have := (tail_zero_iff r e hr he).1 hc0 x hx b c W
  unfold rt at this; exact this

/-- **K and P terms of every word of the class S88** (KP-NONNEGATIVITY-SOUNDNESS, KP-COVERAGE-1178): on the region
W + 1 ≥ b (c + 2) Π_(L-2) + b c (Lemma S89, `S89_all`), with at least one middle tier before the rise, for each of the
4,752 rise × last pairs, the K term and the P term of the prefix against the tail are ≥ 0. -/
theorem KP_nonneg (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) (ws : List Ent)
    (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hL : 1 ≤ ws.length) (r e : Nat) (hr : r < 144) (he : e < 33)
    (hreg : n (ws.length + 1) * (n (ws.length + 2) + 2) * PiT n ws.length + n (ws.length + 1) * n (ws.length + 2) ≤ W + 1) :
    let t := fun x => realTail (riseL.getD r 0) (lastL.getD e 0) x (n (ws.length + 1)) (n (ws.length + 2)) W
    0 ≤ Kt (pre n W F ws) t ∧ 0 ≤ Pt (pre n W F ws) t := by
  intro t
  have hP4' : 4 ≤ PiT n ws.length := by
    have h1 := PiT_mono n hn 1 ws.length hL
    have h2 : PiT n 1 = (n 1 + 1) * PiT n 0 := PiT_succ n 0
    have h3 : PiT n 0 = n 0 + 1 := (XZ_init n).1
    have := hn 0; have := hn 1
    have : 4 ≤ PiT n 1 := by rw [h2, h3]; nlinarith
    linarith
  set L := ws.length
  set b := n (L + 1)
  set c := n (L + 2)
  set P := PiT n L
  have hb : 1 ≤ b := hn _
  have hc : 1 ≤ c := hn _
  have hP4 : 4 ≤ P := hP4'
  have hμ : 7 ≤ 2 * P - 1 := by linarith
  have hR : (2 * P - 1 + 1) * (b * c + 2 * b - 2) + 2 * b * c ≤ 2 * (W - (2 * P - 1)) := by nlinarith
  have hW : 2 * P - 3 ≤ W := by
    have h3 : 3 ≤ b * (c + 2) := by nlinarith
    have h4 : 3 * P ≤ b * (c + 2) * P := by nlinarith
    have : 0 ≤ b * c := by positivity
    linarith
  by_cases hc0 : pc r e = 0
  · have hz : ∀ x, 1 ≤ x → x ≤ 9 → t x = 0 := by
      intro x h1 h9
      have := tail_vals_zero r e hr he hc0 b c W (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at this; exact this
    unfold Kt Pt
    rw [hz 4 (by norm_num) (by norm_num), hz 5 (by norm_num) (by norm_num), hz 6 (by norm_num) (by norm_num),
      hz 7 (by norm_num) (by norm_num), hz 8 (by norm_num) (by norm_num), hz 9 (by norm_num) (by norm_num)]
    simp
  have hk : pc r e - 1 < 2907 := by have := (tail_of_class r e hr he hc0).1; omega
  set k := pc r e - 1
  have tv' : ∀ x, x < 9 → t (x + 1) = kEval (tv b c W) ((ct k).getD x []) := fun x hx => tail_vals r e hr he hc0 b c W x hx
  have t4 := tv' 3 (by norm_num); have t5 := tv' 4 (by norm_num); have t6 := tv' 5 (by norm_num)
  have t7 := tv' 6 (by norm_num); have t8 := tv' 7 (by norm_num); have t9 := tv' 8 (by norm_num)
  simp only [show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) + 1 = 5 from rfl, show (5 : ℕ) + 1 = 6 from rfl,
    show (6 : ℕ) + 1 = 7 from rfl, show (7 : ℕ) + 1 = 8 from rfl, show (8 : ℕ) + 1 = 9 from rfl] at t4 t5 t6 t7 t8 t9
  obtain ⟨kz, knz⟩ := k_facts k hk
  obtain ⟨pz, pnz⟩ := P_mirror k hk
  constructor
  · unfold Kt
    by_cases hkk : gd TailData.kOfC k 0 = 0
    · have e3 : (ct k).getD 3 [] = [] := kz hkk 0 (by norm_num)
      have e4 : (ct k).getD 4 [] = [] := kz hkk 1 (by norm_num)
      have e5 : (ct k).getD 5 [] = [] := kz hkk 2 (by norm_num)
      rw [t4, t5, t6, e3, e4, e5]; simp [kEval_nil]
    · obtain ⟨hle, -, hrow, -⟩ := knz hkk
      have r3 : (ct k).getD 3 [] = (ct (gd TailData.kRepC (gd TailData.kOfC k 0 - 1) 0)).getD 3 [] := hrow 0 (by norm_num)
      have r4 : (ct k).getD 4 [] = (ct (gd TailData.kRepC (gd TailData.kOfC k 0 - 1) 0)).getD 4 [] := hrow 1 (by norm_num)
      have r5 : (ct k).getD 5 [] = (ct (gd TailData.kRepC (gd TailData.kOfC k 0 - 1) 0)).getD 5 [] := hrow 2 (by norm_num)
      have hi := rep_ineq (gd TailData.kOfC k 0 - 1) (by omega) b c (2 * P - 1) W hb hc hμ hR
      rw [← r3, ← r4, ← r5, ← t4, ← t5, ← t6] at hi
      have := prefix_K n hn W F hF ws hws hW (t 4) (t 5) (t 6) hi.1 (by
        have h2 := hi.2; ring_nf at h2 ⊢; linarith)
      linarith
  · unfold Pt
    by_cases hpp : gd TailData.pOfC k 0 = 0
    · have e6 : (ct k).getD 6 [] = [] := pz hpp 0 (by norm_num)
      have e7 : (ct k).getD 7 [] = [] := pz hpp 1 (by norm_num)
      have e8 : (ct k).getD 8 [] = [] := pz hpp 2 (by norm_num)
      rw [t7, t8, t9, e6, e7, e8]; simp [kEval_nil]
    · obtain ⟨hle, hm⟩ := pnz hpp
      have hi := rep_ineq (gd TailData.pOfC k 0 - 1) (by omega) b c (2 * P - 1) W hb hc hμ hR
      have hm' := congrArg (fun l => l.map (kEval (tv b c W))) hm
      simp only [mirP, krow, List.map_cons, List.map_nil, List.cons.injEq] at hm'
      obtain ⟨m0, m1, m2, -⟩ := hm'
      rw [← m0, ← m1, ← m2, ← t7, ← t8, ← t9] at hi
      have := prefix_P n hn W F hF ws hws hW (t 7) (t 8) (t 9) hi.1 (by
        have h2 := hi.2; ring_nf at h2 ⊢; linarith)
      linarith

/-- **the same on the actual paths**: with W ≥ W* (Theorem 25, both parities), m + 1 middle tiers before the rise -/
theorem KP_nonneg_wstar (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (F : Ent)
    (hF : F ∈ TierDB.firstL) (ws : List Ent) (hws : ∀ M ∈ ws, M ∈ TierDB.midL) (hlen : ws.length = m + 1)
    (r e : Nat) (hr : r < 144) (he : e < 33) :
    let t := fun x => realTail (riseL.getD r 0) (lastL.getD e 0) x (n (ws.length + 1)) (n (ws.length + 2)) W
    0 ≤ Kt (pre n W F ws) t ∧ 0 ≤ Pt (pre n W F ws) t := by
  have h89 := (S89_all n m hn W hW).1
  have hP : PiT n (m + 1) = (n (m + 1) + 1) * PiT n m := PiT_succ n m
  refine KP_nonneg n hn W F hF ws hws (by omega) r e hr he ?_
  rw [hlen, hP, show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega]
  linarith

end EL.S82
