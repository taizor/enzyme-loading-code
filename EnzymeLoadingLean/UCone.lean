/-
  Phase 18: **the U parts of the class S88 lie in a cone with few generators.**

  The obligation (C1) of a U class u (`EL.S88Asm.C1U`) is: s_f + y₁ s₁ + y₂ s₂ ≥ 0 for every point y of the prefix hull.
  It is linear in the U part (s_f, s₁, s₂).  So if the U part of u is a nonnegative combination of the U parts of
  classes v₁, v₂, v₃ (coefficients depending on b, c, W but not on y), (C1) for v₁, v₂, v₃ gives (C1) for u.

  Certificate (Cramer): with D = det(U_{v₁}, U_{v₂}, U_{v₃}) and N_k the determinant with U_u in column k,
      D · U_u = N₁ U_{v₁} + N₂ U_{v₂} + N₃ U_{v₃}            (an identity of 3-vectors, `cramer`),
  and on the domain D > 0 and N_k ≥ 0 (or D < 0 and N_k ≤ 0).  The domain is b, c ≥ 1, W ≥ 8b + 5bc − 1, which holds on
  every actual path with W ≥ W* (`dom_A`, from W_link, Xq_one and Zhalf); the signs are read off the coefficients
  after b = 1 + B, c = 1 + C, W = 8b + 5bc − 1 + V.  The kernel computes every determinant from the stored tails; the
  data are only the triples (UConeData).

  Result: (C1) for the 18 base classes (14 vertices of the U-part polygon and 4 other classes) implies (C1) for all
  1,692 U classes outside the first family (`hU_of_base`).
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

/-! ## Determinants -/

/-- det of the columns (a₁, a₂, a₃), (b₁, b₂, b₃), (c₁, c₂, c₃) -/
def kdet3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : KPoly) : KPoly :=
  padd (ksub (kmul a1 (ksub (kmul b2 c3) (kmul b3 c2))) (kmul a2 (ksub (kmul b1 c3) (kmul b3 c1))))
    (kmul a3 (ksub (kmul b1 c2) (kmul b2 c1)))

def rdet (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

theorem kdet3_sound (x : Nat → ℝ) {a1 a2 a3 b1 b2 b3 c1 c2 c3 : KPoly}
    (ha1 : PV 3 3 3 a1) (ha2 : PV 3 3 3 a2) (ha3 : PV 3 3 3 a3) (hb1 : PV 3 3 3 b1) (hb2 : PV 3 3 3 b2)
    (hb3 : PV 3 3 3 b3) (hc1 : PV 3 3 3 c1) (hc2 : PV 3 3 3 c2) (hc3 : PV 3 3 3 c3) :
    kEval x (kdet3 a1 a2 a3 b1 b2 b3 c1 c2 c3) =
      rdet (kEval x a1) (kEval x a2) (kEval x a3) (kEval x b1) (kEval x b2) (kEval x b3)
        (kEval x c1) (kEval x c2) (kEval x c3) := by
  have m : ∀ {p q : KPoly}, PV 3 3 3 p → PV 3 3 3 q → PV 6 6 6 (kmul p q) ∧ kEval x (kmul p q) = kEval x p * kEval x q :=
    fun hp hq => ⟨(PV_kmul hp hq (by norm_num) (by norm_num) (by norm_num)).1,
      kEval_kmulV x hp hq (by norm_num) (by norm_num) (by norm_num)⟩
  have s1 := PV_ksub (m hb2 hc3).1 (m hb3 hc2).1
  have s2 := PV_ksub (m hb1 hc3).1 (m hb3 hc1).1
  have s3 := PV_ksub (m hb1 hc2).1 (m hb2 hc1).1
  simp only [kdet3, rdet, kEval_padd, kEval_ksub, kEval_kmulV x ha1 s1 (by norm_num) (by norm_num) (by norm_num),
    kEval_kmulV x ha2 s2 (by norm_num) (by norm_num) (by norm_num),
    kEval_kmulV x ha3 s3 (by norm_num) (by norm_num) (by norm_num), (m hb2 hc3).2, (m hb3 hc2).2, (m hb1 hc3).2,
    (m hb3 hc1).2, (m hb1 hc2).2, (m hb2 hc1).2]

/-- Cramer's rule, dotted with (1, y₁, y₂) -/
theorem cramer (u1 u2 u3 a1 a2 a3 b1 b2 b3 c1 c2 c3 y1 y2 : ℝ) :
    rdet a1 a2 a3 b1 b2 b3 c1 c2 c3 * (u1 + y1 * u2 + y2 * u3) =
      rdet u1 u2 u3 b1 b2 b3 c1 c2 c3 * (a1 + y1 * a2 + y2 * a3) +
      rdet a1 a2 a3 u1 u2 u3 c1 c2 c3 * (b1 + y1 * b2 + y2 * b3) +
      rdet a1 a2 a3 b1 b2 b3 u1 u2 u3 * (c1 + y1 * c2 + y2 * c3) := by
  unfold rdet; ring

/-! ## The check -/

def knn (p : KPoly) : Bool := p.all (fun t => decide (0 ≤ t.1))
def kpos (p : KPoly) : Bool := knn p && p.any (fun t => t.2 == 0 && decide (0 < t.1))

def ksign (D N1 N2 N3 : KPoly) : Bool :=
  (kpos D && knn N1 && knn N2 && knn N3) || (kpos (kneg D) && knn (kneg N1) && knn (kneg N2) && knn (kneg N3))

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

theorem ksign_sound (x : Nat → ℝ) (hx : ∀ v, 0 ≤ x v) (D N1 N2 N3 : KPoly) (h : ksign D N1 N2 N3 = true) :
    (0 < kEval x D ∧ 0 ≤ kEval x N1 ∧ 0 ≤ kEval x N2 ∧ 0 ≤ kEval x N3) ∨
    (kEval x D < 0 ∧ kEval x N1 ≤ 0 ∧ kEval x N2 ≤ 0 ∧ kEval x N3 ≤ 0) := by
  simp only [ksign, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hD, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨hD, h1⟩, h2⟩, h3⟩
  · exact Or.inl ⟨kpos_sound x hx D hD, knn_sound x hx _ h1, knn_sound x hx _ h2, knn_sound x hx _ h3⟩
  · have := kpos_sound x hx _ hD
    have g1 := knn_sound x hx _ h1
    have g2 := knn_sound x hx _ h2
    have g3 := knn_sound x hx _ h3
    rw [kEval_kneg] at this g1 g2 g3
    exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- the U part of class u, component k, as a packed polynomial in b, c, W -/
def uK (u k : Nat) : KPoly := (ct (gd TailData.uRepC u 0)).getD k []
def uB (u k : Nat) : KPoly := toAK (uK u k)

/-- the degree conditions of the four U parts of an entry -/
def degOK (e : Nat × Nat × Nat × Nat) : Bool :=
  (List.range 3).all (fun k => tOK (uK e.1 k) && tOK (uK e.2.1 k) && tOK (uK e.2.2.1 k) && tOK (uK e.2.2.2 k))

def coneOK (e : Nat × Nat × Nat × Nat) : Bool :=
  decide (e.1 < 1716) && UConeData.baseIds.contains e.2.1 && UConeData.baseIds.contains e.2.2.1 &&
    UConeData.baseIds.contains e.2.2.2 && degOK e &&
  ksign
    (kdet3 (uB e.2.1 0) (uB e.2.1 1) (uB e.2.1 2) (uB e.2.2.1 0) (uB e.2.2.1 1) (uB e.2.2.1 2)
      (uB e.2.2.2 0) (uB e.2.2.2 1) (uB e.2.2.2 2))
    (kdet3 (uB e.1 0) (uB e.1 1) (uB e.1 2) (uB e.2.2.1 0) (uB e.2.2.1 1) (uB e.2.2.1 2)
      (uB e.2.2.2 0) (uB e.2.2.2 1) (uB e.2.2.2 2))
    (kdet3 (uB e.2.1 0) (uB e.2.1 1) (uB e.2.1 2) (uB e.1 0) (uB e.1 1) (uB e.1 2)
      (uB e.2.2.2 0) (uB e.2.2.2 1) (uB e.2.2.2 2))
    (kdet3 (uB e.2.1 0) (uB e.2.1 1) (uB e.2.1 2) (uB e.2.2.1 0) (uB e.2.2.1 1) (uB e.2.2.1 2)
      (uB e.1 0) (uB e.1 1) (uB e.1 2))

end EL.UCone
