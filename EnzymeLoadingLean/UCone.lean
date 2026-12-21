/-
  Phase 18: **the U parts of the class S88 lie in a cone with few generators.**

  The obligation (C1) of a U class u (`EL.S88Asm.C1U`) is: s_f + y₁ s₁ + y₂ s₂ ≥ 0 for every point y of the prefix hull.
  It is linear in the U part (s_f, s₁, s₂).  So if the U part of u is a nonnegative combination of the U parts of
  classes v₁, v₂, v₃ (coefficients depending on b, c, W but not on y), (C1) for v₁, v₂, v₃ gives (C1) for u.

  Certificate (Cramer): with D = det(U_{v₁}, U_{v₂}, U_{v₃}) and N_k the determinant with U_u in column k,
      D · U_u = N₁ U_{v₁} + N₂ U_{v₂} + N₃ U_{v₃}            (an identity of 3-vectors, `cramer`),
  and on the domain D > 0 and N_k ≥ 0 (or D < 0 and N_k ≤ 0).  The domain is b, c ≥ 1, W ≥ 8b + 5bc − 1, which holds on
  every actual path with W ≥ W* (`dom_A`, from W_link, Xq_one and Zhalf); the signs are read off the coefficients
  after b = 1 + B, c = 1 + C, W = 8b + 5bc − 1 + V.  The data (UConeData) are the triangles and their cross products;
  the kernel recomputes every cross product from the stored tails and compares (`tripleOK`).

  Result (UConeSound): (C1) for the 28 base classes (24 extreme directions of the U parts outside the first family and
  4 classes without a triangle) implies (C1) for all 1,692 U classes outside the first family (`hU_of_base`).
-/
import EnzymeLoadingLean.UConeData
import EnzymeLoadingLean.ULowM

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow EL.ULowDom EL.ULowM
  EL.KPCov

/-! ## Packed polynomials with per-variable degree bounds (variables 0, 1, 2) -/

/-- a key whose only digits are those of the variables 0, 1, 2, bounded by a₀, a₁, a₂ -/
def GV (a0 a1 a2 : Nat) (k : Nat) : Prop :=
  k / 16 ^ NV = 0 ∧ (∀ v < NV, v ∉ S3 → dig k v = 0) ∧ dig k 0 ≤ a0 ∧ dig k 1 ≤ a1 ∧ dig k 2 ≤ a2

theorem gv_good {a0 a1 a2 k : Nat} (h : GV a0 a1 a2 k) : Good S3 (tdeg k) k := ⟨h.1, le_rfl, h.2.1⟩

theorem gv_mono {a0 a1 a2 b0 b1 b2 k : Nat} (h : GV a0 a1 a2 k) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    GV b0 b1 b2 k := ⟨h.1, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.2.1; omega, by have := h.2.2.2.2; omega⟩

theorem gv_add {a0 a1 a2 b0 b1 b2 k1 k2 : Nat} (h1 : GV a0 a1 a2 k1) (h2 : GV b0 b1 b2 k2)
    (e0 : a0 + b0 ≤ 15) (e1 : a1 + b1 ≤ 15) (e2 : a2 + b2 ≤ 15) :
    noCarry k1 k2 ∧ GV (a0 + b0) (a1 + b1) (a2 + b2) (k1 + k2) := by
  obtain ⟨q1, z1, d10, d11, d12⟩ := h1
  obtain ⟨q2, z2, d20, d21, d22⟩ := h2
  have hc : noCarry k1 k2 := by
    intro v hv
    by_cases hS : v ∈ S3
    · simp only [S3, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> omega
    · rw [z1 v hv hS, z2 v hv hS]; norm_num
  obtain ⟨hd, hh⟩ := add_digits NV k1 k2 hc
  refine ⟨hc, by rw [hh, q1, q2], fun v hv hS => by rw [hd v hv, z1 v hv hS, z2 v hv hS], ?_, ?_, ?_⟩
  · rw [hd 0 (by unfold NV; omega)]; omega
  · rw [hd 1 (by unfold NV; omega)]; omega
  · rw [hd 2 (by unfold NV; omega)]; omega

theorem gv_zero : GV 0 0 0 0 := ⟨by simp, fun v _ _ => dig_zero_key v, by simp [dig_zero_key], by simp [dig_zero_key],
  by simp [dig_zero_key]⟩

theorem gv_pow (v : Nat) (hv : v < 3) :
    GV (if v = 0 then 1 else 0) (if v = 1 then 1 else 0) (if v = 2 then 1 else 0) (16 ^ v) := by
  refine ⟨Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by unfold NV; omega)), fun w _ hw => ?_, ?_, ?_, ?_⟩
  · rw [dig_pow]; split_ifs with h
    · subst h; simp [S3] at hw; omega
    · rfl
  all_goals rw [dig_pow]; split_ifs <;> omega

/-- all keys of p are GV a₀ a₁ a₂ -/
def PV (a0 a1 a2 : Nat) (p : KPoly) : Prop := ∀ t ∈ p, GV a0 a1 a2 t.2

theorem PV_mono {a0 a1 a2 b0 b1 b2 : Nat} {p : KPoly} (h : PV a0 a1 a2 p) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1)
    (h2 : a2 ≤ b2) : PV b0 b1 b2 p := fun t ht => gv_mono (h t ht) h0 h1 h2

theorem PV_kmerge {a0 a1 a2 : Nat} {p q : KPoly} (hp : PV a0 a1 a2 p) (hq : PV a0 a1 a2 q) :
    PV a0 a1 a2 (kmerge p q) := by
  intro u hu
  obtain ⟨w, hw, e⟩ := kmerge_keys p q u hu
  rw [← e]; rcases List.mem_append.1 hw with h | h
  · exact hp w h
  · exact hq w h

theorem PV_scal {a0 a1 a2 : Nat} (c : Int) {p : KPoly} (hp : PV a0 a1 a2 p) : PV a0 a1 a2 (scal c p) := by
  unfold scal; split_ifs
  · intro u hu; simp at hu
  · intro u hu; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu; exact hp t ht

theorem PV_kneg {a0 a1 a2 : Nat} {p : KPoly} (hp : PV a0 a1 a2 p) : PV a0 a1 a2 (kneg p) := by
  intro u hu; unfold kneg at hu; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu; exact hp t ht

theorem PV_kmul {a0 a1 a2 b0 b1 b2 : Nat} {p q : KPoly} (hp : PV a0 a1 a2 p) (hq : PV b0 b1 b2 q)
    (e0 : a0 + b0 ≤ 15) (e1 : a1 + b1 ≤ 15) (e2 : a2 + b2 ≤ 15) :
    PV (a0 + b0) (a1 + b1) (a2 + b2) (kmul p q) ∧ ∀ t ∈ p, ∀ s ∈ q, noCarry t.2 s.2 := by
  refine ⟨?_, fun t ht s hs => (gv_add (hp t ht) (hq s hs) e0 e1 e2).1⟩
  induction p with
  | nil => intro u hu; simp [kmul] at hu
  | cons t p ih =>
    simp only [kmul, List.foldr] at ih ⊢
    apply PV_kmerge
    · intro u hu; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      exact (gv_add (hp t List.mem_cons_self) (hq s hs) e0 e1 e2).2
    · exact ih (fun t' ht' => hp t' (List.mem_cons_of_mem _ ht'))

theorem kEval_kmulV (x : Nat → ℝ) {a0 a1 a2 b0 b1 b2 : Nat} {p q : KPoly} (hp : PV a0 a1 a2 p)
    (hq : PV b0 b1 b2 q) (e0 : a0 + b0 ≤ 15) (e1 : a1 + b1 ≤ 15) (e2 : a2 + b2 ≤ 15) :
    kEval x (kmul p q) = kEval x p * kEval x q := kEval_kmul x p q (PV_kmul hp hq e0 e1 e2).2

def ksub (p q : KPoly) : KPoly := padd p (kneg q)

theorem kEval_ksub (x : Nat → ℝ) (p q : KPoly) : kEval x (ksub p q) = kEval x p - kEval x q := by
  simp [ksub, kEval_padd, kEval_kneg]; ring

theorem PV_ksub {a0 a1 a2 : Nat} {p q : KPoly} (hp : PV a0 a1 a2 p) (hq : PV a0 a1 a2 q) :
    PV a0 a1 a2 (ksub p q) := PV_kmerge hp (PV_kneg hq)

/-! ## The domain b = 1 + B, c = 1 + C, W = 8b + 5bc − 1 + V -/

def kB : KPoly := padd LGen.one (vP 0)
def kC : KPoly := padd LGen.one (vP 1)
def kW : KPoly := padd (padd (padd (scal 8 kB) (scal 5 (kmul kB kC))) (scal (-1) LGen.one)) (vP 2)

theorem PV_one (a0 a1 a2 : Nat) : PV a0 a1 a2 LGen.one := by
  intro t ht; simp [LGen.one] at ht; subst ht; exact gv_mono gv_zero (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem PV_vP (v : Nat) (hv : v < 3) :
    PV (if v = 0 then 1 else 0) (if v = 1 then 1 else 0) (if v = 2 then 1 else 0) (vP v) := by
  intro t ht; simp [vP] at ht; subst ht; exact gv_pow v hv

theorem PV_kB : PV 1 0 0 kB := PV_kmerge (PV_one _ _ _) (by simpa using PV_vP 0 (by norm_num))
theorem PV_kC : PV 0 1 0 kC := PV_kmerge (PV_one _ _ _) (by simpa using PV_vP 1 (by norm_num))
theorem PV_kW : PV 1 1 1 kW := by
  have hBC := (PV_kmul PV_kB PV_kC (by norm_num) (by norm_num) (by norm_num)).1
  refine PV_kmerge (PV_kmerge (PV_kmerge (PV_scal _ (PV_mono PV_kB le_rfl (by norm_num) (by norm_num)))
    (PV_scal _ (PV_mono hBC le_rfl le_rfl (by norm_num)))) (PV_scal _ (PV_one _ _ _))) ?_
  exact PV_mono (by simpa using PV_vP 2 (by norm_num)) (by norm_num) (by norm_num) le_rfl

/-- the domain point (B, C, V) as a packed-polynomial argument -/
noncomputable def zA (b c W : ℝ) : Nat → ℝ := tv (b - 1) (c - 1) (W + 1 - 8 * b - 5 * b * c)

theorem kEval_vPz (b c W : ℝ) (v : Nat) (hv : v < 3) :
    kEval (zA b c W) (vP v) = tv (b - 1) (c - 1) (W + 1 - 8 * b - 5 * b * c) v := by
  simp only [vP, kEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero]
  unfold zA
  rw [keyEval_tv _ _ _ _ _ (gv_good (gv_pow v hv))]
  interval_cases v <;> norm_num [dig, tv]

theorem kEval_onez (b c W : ℝ) : kEval (zA b c W) LGen.one = 1 := kEval_one _

theorem kB_val (b c W : ℝ) : kEval (zA b c W) kB = b := by
  simp only [kB, kEval_padd, kEval_onez, kEval_vPz b c W 0 (by norm_num)]; simp [tv]
theorem kC_val (b c W : ℝ) : kEval (zA b c W) kC = c := by
  simp only [kC, kEval_padd, kEval_onez, kEval_vPz b c W 1 (by norm_num)]; simp [tv]
theorem kW_val (b c W : ℝ) : kEval (zA b c W) kW = W := by
  simp only [kW, kEval_padd, kEval_scal, kEval_onez, kEval_vPz b c W 2 (by norm_num),
    kEval_kmulV _ PV_kB PV_kC (by norm_num) (by norm_num) (by norm_num), kB_val, kC_val]
  simp [tv]; ring

def kpow (p : KPoly) : Nat → KPoly
  | 0 => LGen.one
  | k + 1 => kmul (kpow p k) p

theorem kpow_sound (x : Nat → ℝ) {a0 a1 a2 : Nat} {p : KPoly} (hp : PV a0 a1 a2 p) :
    ∀ k, k * a0 ≤ 15 → k * a1 ≤ 15 → k * a2 ≤ 15 →
      PV (k * a0) (k * a1) (k * a2) (kpow p k) ∧ kEval x (kpow p k) = kEval x p ^ k
  | 0, _, _, _ => ⟨by simpa [kpow] using PV_one 0 0 0, by simp [kpow, kEval_one]⟩
  | k + 1, h0, h1, h2 => by
    obtain ⟨ih1, ih2⟩ := kpow_sound x hp k (by nlinarith) (by nlinarith) (by nlinarith)
    have e := PV_kmul ih1 hp (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨by simpa [add_mul, kpow] using e.1, ?_⟩
    rw [kpow, kEval_kmul x _ _ e.2, ih2, pow_succ]

/-- the stored U part (packed in b, c, W) in the domain variables -/
def toAK (p : KPoly) : KPoly :=
  p.foldr (fun t acc => padd (scal t.1 (kmul (kpow kB (dig t.2 0)) (kmul (kpow kC (dig t.2 1))
    (kpow kW (dig t.2 2))))) acc) []

/-- the degree condition of a stored U part -/
def tOK (p : KPoly) : Bool := p.all (fun t => decide (dig t.2 0 + dig t.2 2 ≤ 3 ∧ dig t.2 1 + dig t.2 2 ≤ 3))

theorem toAK_sound (b c W : ℝ) (p : KPoly) (hp : PG S3 14 p) (ht : tOK p = true) :
    PV 3 3 3 (toAK p) ∧ kEval (zA b c W) (toAK p) = kEval (tv b c W) p := by
  induction p with
  | nil => exact ⟨fun t ht => by simp [toAK] at ht, by simp [toAK, kEval_nil]⟩
  | cons t p ih =>
    have hp' : PG S3 14 p := fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')
    simp only [tOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hi, hj⟩, ht'⟩ := ht
    obtain ⟨ih1, ih2⟩ := ih hp' ht'
    set i := dig t.2 0; set j := dig t.2 1; set l := dig t.2 2
    obtain ⟨pB, vB⟩ := kpow_sound (zA b c W) PV_kB i (by omega) (by omega) (by omega)
    obtain ⟨pC, vC⟩ := kpow_sound (zA b c W) PV_kC j (by omega) (by omega) (by omega)
    obtain ⟨pW, vW⟩ := kpow_sound (zA b c W) PV_kW l (by omega) (by omega) (by omega)
    have m1 := PV_kmul pC pW (by omega) (by omega) (by omega)
    have m2 := PV_kmul pB m1.1 (by omega) (by omega) (by omega)
    have hterm : PV 3 3 3 (scal t.1 (kmul (kpow kB i) (kmul (kpow kC j) (kpow kW l)))) :=
      PV_scal _ (PV_mono m2.1 (by omega) (by omega) (by omega))
    refine ⟨PV_kmerge hterm ih1, ?_⟩
    simp only [toAK, List.foldr_cons] at ih2 ⊢
    rw [kEval_padd, ih2, kEval_scal, kEval_kmul _ _ _ m2.2, kEval_kmul _ _ _ m1.2, vB, vC, vW, kB_val, kC_val,
      kW_val, kEval_cons, keyEval_tv b c W 14 t.2 (hp t List.mem_cons_self)]
    ring

/-- on every actual path with W ≥ W*: W ≥ 8b + 5bc − 1 (b = n_{L-1}, c = n_L) -/
theorem dom_A (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    8 * n (m + 2) + 5 * n (m + 2) * n (m + 3) - 1 ≤ W := by
  have hsum := XZ_sum n (m + 1)
  have hXq := Xq_one n hn (m + 1) (by omega)
  have hZh := Zhalf n hn (m + 1)
  have hL := W_link n hn m W hW
  have hP : 4 ≤ PiT n (m + 1) := by linarith
  have hX : 5 ≤ XT n (m + 1) := by linarith
  have hb := hn (m + 2); have hc := hn (m + 3)
  nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ n (m + 2) * n (m + 3))]

/-! ## Determinants as triple products -/

def rdet (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- Cramer's rule, dotted with (1, y₁, y₂) -/
theorem cramer (u1 u2 u3 a1 a2 a3 b1 b2 b3 c1 c2 c3 y1 y2 : ℝ) :
    rdet a1 a2 a3 b1 b2 b3 c1 c2 c3 * (u1 + y1 * u2 + y2 * u3) =
      rdet u1 u2 u3 b1 b2 b3 c1 c2 c3 * (a1 + y1 * a2 + y2 * a3) +
      rdet a1 a2 a3 u1 u2 u3 c1 c2 c3 * (b1 + y1 * b2 + y2 * b3) +
      rdet a1 a2 a3 b1 b2 b3 u1 u2 u3 * (c1 + y1 * c2 + y2 * c3) := by
  unfold rdet; ring

/-- the arithmetic of one certificate -/
theorem finish (D N1 N2 N3 Xu X1 X2 X3 : ℝ) (key : D * Xu = N1 * X1 + N2 * X2 + N3 * X3)
    (H1 : 0 ≤ X1) (H2 : 0 ≤ X2) (H3 : 0 ≤ X3)
    (hs : (0 < D ∧ 0 ≤ N1 ∧ 0 ≤ N2 ∧ 0 ≤ N3) ∨ (D < 0 ∧ N1 ≤ 0 ∧ N2 ≤ 0 ∧ N3 ≤ 0)) : 0 ≤ Xu := by
  rcases le_or_gt 0 Xu with h | hneg
  · exact h
  exfalso
  rcases hs with ⟨hD, h1, h2, h3⟩ | ⟨hD, h1, h2, h3⟩
  · have := mul_neg_of_pos_of_neg hD hneg
    nlinarith [mul_nonneg h1 H1, mul_nonneg h2 H2, mul_nonneg h3 H3]
  · have := mul_pos_of_neg_of_neg hD hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 H1, mul_nonpos_of_nonpos_of_nonneg h2 H2,
      mul_nonpos_of_nonpos_of_nonneg h3 H3]

/-! ## Signs of packed polynomials -/

def knn (p : KPoly) : Bool := p.all (fun t => decide (0 ≤ t.1))
def kpos (p : KPoly) : Bool := knn p && p.any (fun t => t.2 == 0 && decide (0 < t.1))
def kzero (p : KPoly) : Bool := p.all (fun t => t.1 == 0)

theorem keyEval_nonneg (x : Nat → ℝ) (hx : ∀ v, 0 ≤ x v) (k : Nat) : 0 ≤ keyEval x k :=
  Finset.prod_nonneg (fun v _ => pow_nonneg (hx v) _)

theorem knn_sound (x : Nat → ℝ) (hx : ∀ v, 0 ≤ x v) (p : KPoly) (h : knn p = true) : 0 ≤ kEval x p := by
  unfold kEval
  refine List.sum_nonneg (fun r hr => ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 h t ht
  exact mul_nonneg (by exact_mod_cast (by simpa using this)) (keyEval_nonneg x hx _)

theorem kpos_sound (x : Nat → ℝ) (hx : ∀ v, 0 ≤ x v) (p : KPoly) (h : kpos p = true) : 0 < kEval x p := by
  simp only [kpos, Bool.and_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hn, t0, ht0, hk, hc⟩ := h
  induction p with
  | nil => simp at ht0
  | cons t p ih =>
    simp only [knn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hn
    rw [kEval_cons]
    rcases List.mem_cons.1 ht0 with rfl | hm
    · rw [hk, keyEval_zero]
      have := knn_sound x hx p (by simpa [knn] using hn.2)
      have : (0 : ℝ) < t0.1 := by exact_mod_cast hc
      linarith
    · have := ih (by simpa [knn] using hn.2) hm
      have : (0 : ℝ) ≤ t.1 * keyEval x t.2 :=
        mul_nonneg (by exact_mod_cast hn.1) (keyEval_nonneg x hx _)
      linarith

theorem kzero_sound (x : Nat → ℝ) (p : KPoly) (h : kzero p = true) : kEval x p = 0 := by
  unfold kEval
  refine List.sum_eq_zero (fun r hr => ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  have := List.all_eq_true.1 h t ht
  simp only [beq_iff_eq] at this; simp [this]

/-- a key of the domain variables with digits ≤ d -/
def gvB (d k : Nat) : Bool := decide (k < 4096) && decide (dig k 0 ≤ d) && decide (dig k 1 ≤ d) && decide (dig k 2 ≤ d)

theorem gvB_sound (d k : Nat) (h : gvB d k = true) : GV d d d k := by
  simp only [gvB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, h0⟩, h1⟩, h2⟩ := h
  refine ⟨Nat.div_eq_of_lt (lt_of_lt_of_le hk (by unfold NV; norm_num)), fun v hv hS => ?_, h0, h1, h2⟩
  have hv3 : 3 ≤ v := by simp [S3] at hS; omega
  unfold dig
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hk (by
    calc (4096 : Nat) = 16 ^ 3 := by norm_num
      _ ≤ 16 ^ v := Nat.pow_le_pow_right (by norm_num) hv3))]

/-! ## The stored U parts and the checks -/

/-- the U part of class u, component k, as a packed polynomial in b, c, W -/
def uK (u k : Nat) : KPoly := (ct (gd TailData.uRepC u 0)).getD k []
def uB (u k : Nat) : KPoly := toAK (uK u k)

def decKP (l : List Nat) : KPoly := l.map decK
/-- the stored cross product X_k, component i, of the triangle t -/
def cGet (t k i : Nat) : KPoly := decKP (((UConeData.crossAll.getD t []).getD k []).getD i [])
def tri (t : Nat) : Nat × Nat × Nat × Bool := UConeData.triples.getD t (0, 0, 0, true)

/-- component i of the cross product of the U parts of p and q -/
def crossC (p q i : Nat) : KPoly :=
  if i = 0 then ksub (kmul (uB p 1) (uB q 2)) (kmul (uB p 2) (uB q 1))
  else if i = 1 then ksub (kmul (uB p 2) (uB q 0)) (kmul (uB p 0) (uB q 2))
  else ksub (kmul (uB p 0) (uB q 1)) (kmul (uB p 1) (uB q 0))

/-- X₁ = v₂ × v₃, X₂ = v₃ × v₁, X₃ = v₁ × v₂ -/
def xc (v1 v2 v3 k i : Nat) : KPoly :=
  if k = 0 then crossC v2 v3 i else if k = 1 then crossC v3 v1 i else crossC v1 v2 i

def dotK (a0 a1 a2 x0 x1 x2 : KPoly) : KPoly := padd (padd (kmul a0 x0) (kmul a1 x1)) (kmul a2 x2)

def tOK3 (u : Nat) : Bool := tOK (uK u 0) && tOK (uK u 1) && tOK (uK u 2)

/-- a triangle: base classes, degree conditions, stored cross products equal to the computed ones (with digit bounds),
and the sign of the determinant v₁ · X₁ -/
def tripleOK (t : Nat) : Bool :=
  decide (t < UConeData.nTri) && UConeData.baseIds.contains (tri t).1 && UConeData.baseIds.contains (tri t).2.1 &&
    UConeData.baseIds.contains (tri t).2.2.1 && tOK3 (tri t).1 && tOK3 (tri t).2.1 && tOK3 (tri t).2.2.1 &&
  (List.range 3).all (fun k => (List.range 3).all (fun i =>
    kzero (ksub (cGet t k i) (xc (tri t).1 (tri t).2.1 (tri t).2.2.1 k i)) && (cGet t k i).all (fun s => gvB 6 s.2))) &&
  (if (tri t).2.2.2 then kpos else fun p => kpos (kneg p))
    (dotK (uB (tri t).1 0) (uB (tri t).1 1) (uB (tri t).1 2) (cGet t 0 0) (cGet t 0 1) (cGet t 0 2))

/-- an entry (u, t): the three numerators u · X_k have the sign of the determinant -/
def entryOK (e : Nat × Nat) : Bool :=
  decide (e.1 < 1716) && decide (e.2 < UConeData.nTri) && tOK3 e.1 &&
  (List.range 3).all (fun k =>
    (if (tri e.2).2.2.2 then knn else fun p => knn (kneg p))
      (dotK (uB e.1 0) (uB e.1 1) (uB e.1 2) (cGet e.2 k 0) (cGet e.2 k 1) (cGet e.2 k 2)))

/-- Phase 20: a base class or a class with an entry -/
def direct (u : Nat) : Bool := UConeData.baseIds.contains u || UConeData.allEntries.any (fun e => e.1 == u)

/-- Phase 20: the U class u is in the first family (mode 4), direct, or the mirror of a direct class -/
def covP (u : Nat) : Bool := gd EL.TailPart.uModeC u 9 == 4 || direct u ||
  UConeData.mirPairs.any (fun q => q.1 == u && direct q.2)

end EL.UCone
