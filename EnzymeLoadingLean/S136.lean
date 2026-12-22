/-
  Phase 32: Lemma S136 (c) (BOXE) and the rule bounds of Proposition S137 (notes/S137.md, S137-RULE, S136-BOXE).

  * `beta_ge3`: β_i ≥ 3 n_i Π_i M_i (Theorem 25 forms); with W + 1 ≥ β_i (W ≥ W*): W ≥ 3 n_t on the tiers t ≤ L - 1
    (`W_ge_3n`) and W ≥ n_s (2 Π_s + 1) at the tiers 1 ≤ s ≤ L - 1 (`W_ge_entry`, Π_s = pr(0..s-1)).
  * `diag_l1`: the ratios of tier t satisfy |y₁| + |y₂| ≤ 2 Π_t - 1 (U-DIAG and PREM-SIDED at M = m).
  * `boxe_inv`: every K triple (and mirrored P triple) of a prefix is dormant (c = 0, d₂ = 0, d₁ ≥ 0) or alive with
    |c| = 1 and d₁ - |d₂| ≥ 1, when W ≥ 3 n_t and W ≥ n_s (2 Π_s + 1) on the prefix (entries by C1/FC: |g| ≤ n,
    a - |b| ≥ -(2n - 1); carriers: g ≤ n - 1, |a| + |b| ≤ 2n; read from the database).
  * `kterm_boxe`: the K term s_c c + k₁ d₁ + k₂ d₂ is ≥ 0 when k₁ ≥ |k₂| and k₁ ≥ |s_c|, and ≥ k₁ - |s_c| if alive.
-/
import EnzymeLoadingLean.S92Dead

namespace EL.S92
open EL EL.S88 EL.Deriv EL.Letters EL.KPStep EL.Support EL.PrefixKP EL.Path EL.S64 Finset

/-! ### the rule bounds -/

theorem beta_ge3 (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (L i : ℕ) (hi : i < L) :
    3 * n i * Pi n i * M n L i ≤ beta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hc := (cd_bounds n hn i).1
  have hd := d_nonneg n hn i
  have hM := prI_ge_one n h0 (i + 1) L
  have hP : P n L (i + 1) = M n L i * (n L + 1) := by rw [P_eq n L (i + 1) (by omega)]; rfl
  have hS : 0 ≤ ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) := by
    apply Finset.sum_nonneg; intro j hj
    apply mul_nonneg (h0 j); split_ifs
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
    · exact le_trans zero_le_one (prI_ge_one n h0 _ _)
  have hPi : Pi n i = c n i + d n i := by unfold c; ring
  have hM' : 1 ≤ M n L i := hM
  unfold beta; rw [hP, hPi]
  have hnL := hn L
  have hni := h0 i
  have key : 0 ≤ n i * M n L i * (c n i * (n L - 1) + d n i * (2 * n L - 1)) :=
    mul_nonneg (mul_nonneg hni (by linarith)) (by nlinarith)
  linarith [key, hS]

theorem beta_le_W (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (i : ℕ)
    (hi : i < m + 3) : beta n (m + 3) i ≤ W + 1 := by
  apply z_ge_beta_of_ge _ _ _ (delta_le_beta n (m + 3) hn i hi)
  refine le_trans ?_ hW
  unfold WstarT; rw [show m + 4 - 1 = m + 3 by omega]
  split_ifs
  · exact EL.H1.le_WstarOdd_rule n (m + 3) i hi
  · exact EL.H1.le_WstarEven_rule n (m + 3) i hi

theorem W_ge_3n (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (t : ℕ)
    (ht : t ≤ m + 2) : 3 * n t ≤ W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hb := beta_le_W n hn m W hW t (by omega)
  have hg := beta_ge3 n hn (m + 3) t (by omega)
  have hPM : 2 ≤ Pi n t * M n (m + 3) t := by
    have hP1 := prI_ge_one n h0 0 t
    have hM1 := prI_ge_one n h0 (t + 1) (m + 3)
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · have : 2 ≤ M n (m + 3) 0 := by
        unfold M; rw [prI_succ n 1 (m + 2) (by omega)]
        have := prI_ge_one n h0 1 (m + 2); nlinarith [hn (m + 2)]
      unfold Pi; rw [prI_self]; linarith
    · have : 2 ≤ Pi n t := by
        unfold Pi; rw [show t = (t - 1) + 1 by omega, prI_succ n 0 (t - 1) (by omega)]
        have := prI_ge_one n h0 0 (t - 1); nlinarith [hn (t - 1)]
      unfold M at hM1 ⊢; unfold Pi at this ⊢; nlinarith
  have hnt := hn t
  have : 6 * n t ≤ 3 * n t * Pi n t * M n (m + 3) t := by nlinarith
  linarith

theorem W_ge_entry (n : ℕ → ℝ) (hn : ∀ u, 1 ≤ n u) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (s : ℕ)
    (hs1 : 1 ≤ s) (hs : s ≤ m + 2) : n s * (2 * Pi n s + 1) ≤ W := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hb := beta_le_W n hn m W hW s (by omega)
  have hg := beta_ge3 n hn (m + 3) s (by omega)
  have hP2 : 2 ≤ Pi n s := by
    unfold Pi; rw [show s = (s - 1) + 1 by omega, prI_succ n 0 (s - 1) (by omega)]
    have := prI_ge_one n h0 0 (s - 1); nlinarith [hn (s - 1)]
  have hM1 := prI_ge_one n h0 (s + 1) (m + 3)
  have hns := hn s
  have e1 : 3 * n s * Pi n s ≤ 3 * n s * Pi n s * M n (m + 3) s := by
    unfold M; nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (h0 s)) (by linarith : (0 : ℝ) ≤ Pi n s)]
  nlinarith

/-! ### U-DIAG -/

theorem diag_l1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (W : ℝ) (t : ℕ) (y : Row) (hy : y ∈ Horig n W t) :
    |y.1| + |y.2| ≤ 2 * PiT n t - 1 := by
  rw [Horig_eq] at hy
  have hXZ := XZ_sum n t
  obtain ⟨d1, d2⟩ := diag n hn t
  have hP := PiT_pos n hn t
  have p1 := le_h (Ht n t) (Ht_ne n t) (1, 1) y hy
  have p2 := le_h (Ht n t) (Ht_ne n t) (-1, -1) y hy
  have p3 := le_h (Ht n t) (Ht_ne n t) (1, -1) y hy
  have p4 := le_h (Ht n t) (Ht_ne n t) (-1, 1) y hy
  have s3 := prem_sided n hn t (1, -1)
  have s4 := prem_sided n hn t (-1, 1)
  unfold hT at d1 d2 s3 s4
  simp only [ip] at p1 p2 p3 p4
  have f3 : Fs (decide (Odd t)) (XT n t) (ZT n t) (1, -1) = XT n t + ZT n t := by
    unfold Fs FsE; split_ifs <;> simp_all <;> norm_num at * <;> ring
  have f4 : Fs (decide (Odd t)) (XT n t) (ZT n t) (-1, 1) = XT n t + ZT n t := by
    unfold Fs FsE; split_ifs <;> simp_all <;> norm_num at * <;> ring
  rw [f3] at s3; rw [f4] at s4
  rcases abs_cases y.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;>
    linarith

/-! ### the BOXE predicate -/

/-- dormant, or alive with |c| = 1 and d₁ - |d₂| ≥ 1 -/
def Bx (v : Tri) : Prop := (v.1 = 0 ∧ v.2.2 = 0 ∧ 0 ≤ v.2.1) ∨ (|v.1| = 1 ∧ 1 ≤ v.2.1 - |v.2.2|)

theorem bx_zero : Bx (0, 0, 0) := Or.inl ⟨rfl, rfl, le_rfl⟩

theorem bx_carrier (W g a b nn : ℝ) (hn : 1 ≤ nn) (hg : g ≤ nn - 1) (hab : |a| + |b| ≤ 2 * nn) (hW : 3 * nn ≤ W)
    (v : Tri) (hv : Bx v) : Bx (step W (.carrier g a b nn) v) := by
  simp only [step]
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left; refine ⟨by rw [h1]; ring, by rw [h1, h2]; ring, ?_⟩
    rw [h1]; simp only [mul_zero, sub_zero]; exact mul_nonneg (by linarith) h3
  · right
    refine ⟨by rw [abs_neg]; exact h1, ?_⟩
    have hWg : 0 ≤ W - g := by linarith
    have q1 : |(W - g) * v.2.2 - b * v.1| ≤ (W - g) * |v.2.2| + |b| := by
      calc |(W - g) * v.2.2 - b * v.1| ≤ |(W - g) * v.2.2| + |b * v.1| := abs_sub _ _
        _ = (W - g) * |v.2.2| + |b| := by rw [abs_mul, abs_mul, h1, abs_of_nonneg hWg, mul_one]
    have q2 : -(a * v.1) ≥ -|a| := by
      have : |a * v.1| = |a| := by rw [abs_mul, h1, mul_one]
      linarith [le_abs_self (a * v.1)]
    have q3 : (W - g) * 1 ≤ (W - g) * (v.2.1 - |v.2.2|) := mul_le_mul_of_nonneg_left h2 hWg
    nlinarith

theorem bx_entry (W g a b nn y1 y2 PP : ℝ) (hn : 1 ≤ nn) (hg : |g| ≤ nn) (hab : -(2 * nn - 1) ≤ a - |b|)
    (hy : |y1| + |y2| ≤ 2 * PP - 1) (hW : nn * (2 * PP + 1) ≤ W) :
    Bx (1, (W + a) * 1 + g * y1, b * 1 + g * y2) := by
  right; refine ⟨by norm_num, ?_⟩
  have q1 : |b * 1 + g * y2| ≤ |b| + |g| * |y2| := by
    calc |b * 1 + g * y2| ≤ |b * 1| + |g * y2| := abs_add_le _ _
      _ = |b| + |g| * |y2| := by rw [mul_one, abs_mul]
  have q2 : -(|g| * |y1|) ≤ g * y1 := by rw [← abs_mul]; exact neg_abs_le _
  have q3 : |g| * (|y1| + |y2|) ≤ nn * (2 * PP - 1) := mul_le_mul hg hy (by positivity) (by linarith)
  nlinarith

/-- **the K term under BOXE** -/
theorem kterm_boxe (v : Tri) (hv : Bx v) (sc k1 k2 : ℝ) (hk : |k2| ≤ k1) (hc : |sc| ≤ k1) :
    0 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 ∧ (v.1 ≠ 0 → k1 - |sc| ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2) := by
  have hk1 : 0 ≤ k1 := le_trans (abs_nonneg _) hk
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨?_, fun h => absurd h1 h⟩
    rw [h1, h2]; simp only [mul_zero, zero_add, add_zero]; exact mul_nonneg hk1 h3
  · have p1 : -|sc| ≤ sc * v.1 := by
      have : |sc * v.1| = |sc| := by rw [abs_mul, h1, mul_one]
      linarith [neg_abs_le (sc * v.1)]
    have p2 : -(|k2| * |v.2.2|) ≤ k2 * v.2.2 := by rw [← abs_mul]; exact neg_abs_le _
    have p3 : |k2| * |v.2.2| ≤ k1 * |v.2.2| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    have p4 : k1 * 1 ≤ k1 * (v.2.1 - |v.2.2|) := mul_le_mul_of_nonneg_left h2 hk1
    constructor
    · nlinarith
    · intro _; nlinarith

/-! ### the letter data -/

def c1OK (d : LData) : Bool := nn1 (-d.gc) (1 - d.gn) && nn1 d.gc (1 + d.gn) &&
  nn1 (d.ac - d.bc - 1) (d.an - d.bn + 2) && nn1 (d.ac + d.bc - 1) (d.an + d.bn + 2)
def fcOK (d : LData) : Bool := nn1 (-d.gc) (1 - d.gn) && nn1 d.gc (1 + d.gn) &&
  nn1 (d.bc - d.ac - 1) (d.bn - d.an + 2) && nn1 (d.bc + d.ac - 1) (d.bn + d.an + 2)
def carOK (d : LData) : Bool := nn1 (-1 - d.gc) (1 - d.gn) && nn1 (-d.ac - d.bc) (2 - d.an - d.bn) &&
  nn1 (-d.ac + d.bc) (2 - d.an + d.bn) && nn1 (d.ac - d.bc) (2 + d.an - d.bn) && nn1 (d.ac + d.bc) (2 + d.an + d.bn)

def hint2OK : Bool := (List.range 728).all (fun i => match midHint.lookup i with
  | some q => (q.2 != 1 || c1OK (dOf q.1)) && (q.2 != 2 || fcOK (dOf q.1)) && (q.2 != 0 || carOK (dOf q.1))
  | none => true)

theorem hint2_ok : hint2OK = true := by decide +kernel

theorem first_kp_ok : firstHint.all (fun q => (q.1 != 1 || decide (q.2 = 3 ∨ q.2 = 5 ∨ q.2 = 7)) &&
    (q.1 != 2 || decide (q.2 = 4 ∨ q.2 = 6 ∨ q.2 = 8))) = true := by decide

theorem c1_sound (d : LData) (h : c1OK d = true) (nn : ℝ) (hn : 1 ≤ nn) :
    |gR d nn| ≤ nn ∧ -(2 * nn - 1) ≤ (vR d nn).1 - |(vR d nn).2| := by
  simp only [c1OK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := nn1_le h1 hn; have e2 := nn1_le h2 hn; have e3 := nn1_le h3 hn; have e4 := nn1_le h4 hn
  simp only [gR, vR]; push_cast at e1 e2 e3 e4
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases abs_cases ((d.bc : ℝ) + d.bn * nn) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> linarith

theorem fc_sound (d : LData) (h : fcOK d = true) (nn : ℝ) (hn : 1 ≤ nn) :
    |gR d nn| ≤ nn ∧ -(2 * nn - 1) ≤ (vR d nn).2 - |(vR d nn).1| := by
  simp only [fcOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := nn1_le h1 hn; have e2 := nn1_le h2 hn; have e3 := nn1_le h3 hn; have e4 := nn1_le h4 hn
  simp only [gR, vR]; push_cast at e1 e2 e3 e4
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases abs_cases ((d.ac : ℝ) + d.an * nn) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> linarith

theorem car_sound (d : LData) (h : carOK d = true) (nn : ℝ) (hn : 1 ≤ nn) :
    gR d nn ≤ nn - 1 ∧ |(vR d nn).1| + |(vR d nn).2| ≤ 2 * nn := by
  simp only [carOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 := nn1_le h1 hn; have e2 := nn1_le h2 hn; have e3 := nn1_le h3 hn; have e4 := nn1_le h4 hn
  have e5 := nn1_le h5 hn
  simp only [gR, vR]; push_cast at e1 e2 e3 e4 e5
  refine ⟨by linarith, ?_⟩
  rcases abs_cases ((d.ac : ℝ) + d.an * nn) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases ((d.bc : ℝ) + d.bn * nn) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] <;> linarith

theorem hint2 (i : Nat) (hi : i < 728) (di s : Nat) (hq : midHint.lookup i = some (di, s)) :
    (s = 1 → c1OK (dOf di) = true) ∧ (s = 2 → fcOK (dOf di) = true) ∧ (s = 0 → carOK (dOf di) = true) := by
  have h := List.all_eq_true.1 hint2_ok i (List.mem_range.2 hi)
  rw [hq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨fun hs => h1.resolve_left (by simp [hs]), fun hs => h2.resolve_left (by simp [hs]),
    fun hs => h3.resolve_left (by simp [hs])⟩

theorem bx_one (x y : ℝ) (h : 1 ≤ x - |y|) : Bx (1, x, y) := Or.inr ⟨by norm_num, h⟩

open EL.Path in
/-- **Lemma S136 (c)** (BOXE): every K triple and mirrored P triple of a prefix is dormant or alive with |c| = 1 and
d₁ - |d₂| ≥ 1 -/
theorem boxe_inv (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (F : Ent) (hF : F ∈ TierDB.firstL) :
    ∀ ws : List Ent, (∀ M ∈ ws, M ∈ TierDB.midL) → (∀ s ≤ ws.length, 3 * n s ≤ W) →
      (∀ s, 1 ≤ s → s ≤ ws.length → n s * (2 * Pi n s + 1) ≤ W) →
      Bx (kT (pre n W F ws)) ∧ Bx (pT (pre n W F ws))
  | [], _, h3n, _ => by
    obtain ⟨i, hi, rfl⟩ := mem_getD _ F hF
    have hfa := first_all
    rw [hfa.2.1] at hi
    have h1 := List.all_eq_true.1 hfa.1 i (List.mem_range.2 hi)
    simp only [firstOK1, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hs, hp⟩, hrow⟩ := h1
    have hv : ∀ y, 1 ≤ y → y ≤ 9 → pre n W (TierDB.firstL.getD i []) [] y =
        Poly.eval (xs (n 0) W) (flook (fspec (pt (firstHint.getD i (9, 9)).2).1 (pt (firstHint.getD i (9, 9)).2).2
          (firstHint.getD i (9, 9)).1) y) := by
      intro y h1 h9
      simp only [pre, show lev1 y = true by simp [lev1]; omega, if_true]
      exact row_sound _ _ hrow _ _ y h1 h9
    have hkp : ((firstHint.getD i (9, 9)).1 = 1 → (firstHint.getD i (9, 9)).2 = 3 ∨ (firstHint.getD i (9, 9)).2 = 5 ∨
        (firstHint.getD i (9, 9)).2 = 7) ∧ ((firstHint.getD i (9, 9)).1 = 2 → (firstHint.getD i (9, 9)).2 = 4 ∨
        (firstHint.getD i (9, 9)).2 = 6 ∨ (firstHint.getD i (9, 9)).2 = 8) := by
      have hm : firstHint.getD i (9, 9) ∈ firstHint := by
        rw [List.getD_eq_getElem _ _ (by rw [hfa.2.2]; exact hi)]; exact List.getElem_mem _
      have := List.all_eq_true.1 first_kp_ok _ hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
      exact ⟨fun h => this.1.resolve_left (fun h' => h' h), fun h => this.2.resolve_left (fun h' => h' h)⟩
    generalize hq : firstHint.getD i (9, 9) = q at hv hs hp hkp
    obtain ⟨s, pi⟩ := q
    simp only at hv hs hp hkp
    have h30 := h3n 0 (by simp)
    have hn0 := hn 0
    have hk : kT (pre n W (TierDB.firstL.getD i []) []) = (Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 4),
        Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 5),
        Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 6)) := by
      simp only [kT]; rw [hv 4 (by norm_num) (by norm_num), hv 5 (by norm_num) (by norm_num),
        hv 6 (by norm_num) (by norm_num)]
    have hp' : pT (pre n W (TierDB.firstL.getD i []) []) = (Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 7),
        Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 9),
        Poly.eval (xs (n 0) W) (flook (fspec (pt pi).1 (pt pi).2 s) 8)) := by
      simp only [pT]; rw [hv 7 (by norm_num) (by norm_num), hv 8 (by norm_num) (by norm_num),
        hv 9 (by norm_num) (by norm_num)]
    rw [hk, hp']
    interval_cases s
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, Bx]
    · rcases hkp.1 rfl with rfl | rfl | rfl <;> simp [flook, fspec, Poly.eval_append, eval_Wp, eval_cst, pt, ptsP,
        eval_aff, Poly.eval] <;> refine ⟨bx_one _ _ ?_, bx_zero⟩ <;> (try simp [abs_of_pos (show (0 : ℝ) < n 0 by linarith)]) <;> linarith
    · rcases hkp.2 rfl with rfl | rfl | rfl <;> simp [flook, fspec, Poly.eval_append, eval_Wp, eval_cst, pt, ptsP,
        eval_aff, Poly.eval] <;> refine ⟨bx_zero, bx_one _ _ ?_⟩ <;> (try simp [abs_of_pos (show (0 : ℝ) < n 0 by linarith)]) <;> linarith
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst, Bx]
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, eval_cst, Bx]
    · refine ⟨?_, ?_⟩ <;> simp [flook, fspec, Poly.eval, Bx]
  | M :: ws, hws, h3n, hen => by
    set t := ws.length with htdef
    have hlen : (M :: ws).length = t + 1 := by simp [htdef]
    have hws' : ∀ M' ∈ ws, M' ∈ TierDB.midL := fun M' h => hws M' (List.mem_cons_of_mem _ h)
    have h3n' : ∀ s ≤ t, 3 * n s ≤ W := fun s hs => h3n s (by simp [hlen]; omega)
    have hen' : ∀ s, 1 ≤ s → s ≤ t → n s * (2 * Pi n s + 1) ≤ W := fun s h1 h2 => hen s h1 (by simp [hlen]; omega)
    obtain ⟨ihK, ihP⟩ := boxe_inv n hn W F hF ws hws' h3n' hen'
    have hinv := prefix_inv n hn W (2 * PiT n t - 2) 1 le_rfl F hF ws hws'
      (fun s hs => by have := PiT_mono n hn s t hs; linarith)
      (fun s hs => by have := h3n' s hs; have := hn s; linarith)
    have hU := hinv.1
    have hnt := hn (t + 1)
    have h3t := h3n (t + 1) (by simp [hlen])
    have hent := hen (t + 1) (by omega) (by simp [hlen])
    have hPi : Pi n (t + 1) = PiT n t := rfl
    rw [hPi] at hent
    obtain ⟨i, hi, rfl⟩ := mem_getD _ M (hws M List.mem_cons_self)
    rw [midL_len] at hi
    have h1 := List.all_eq_true.1 mid_all i (List.mem_range.2 hi)
    unfold midOK1 at h1
    generalize hq : midHint.lookup i = q at h1
    cases q with
    | none =>
      have hz : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y = 0 := by
        intro y hy1 hy9
        rw [pre_cons n W F _ ws (fun _ _ => 0) (fun x y' _ _ _ _ => ev_zero_lev11 _ h1 _ _ _ _ (by simp [lev1]; omega)
          (by simp [lev1]; omega)) y hy1 hy9]
        simp [nxt]
      constructor
      · simp only [kT]; rw [hz 4 (by norm_num) (by norm_num), hz 5 (by norm_num) (by norm_num),
          hz 6 (by norm_num) (by norm_num)]; exact bx_zero
      · simp only [pT]; rw [hz 7 (by norm_num) (by norm_num), hz 8 (by norm_num) (by norm_num),
          hz 9 (by norm_num) (by norm_num)]; exact bx_zero
    | some q =>
      obtain ⟨di, s⟩ := q
      have hH := hint2 i hi di s hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
      obtain ⟨⟨⟨⟨⟨hdi, hs⟩, hdm⟩, hbl⟩, hbox⟩, hcar⟩ := h1
      set d := dOf di
      have hE := fun x y h1 h2 h3 h4 => ev_Emat _ d s hdm hbl (n (t + 1)) W x y h1 h2 h3 h4
      have hcol : ∀ y, 1 ≤ y → y ≤ 9 → pre n W F (TierDB.midL.getD i [] :: ws) y =
          nxt (Emat d s (n (t + 1)) W) (pre n W F ws) y := pre_cons n W F _ ws _ hE
      have hkT : kT (pre n W F (TierDB.midL.getD i [] :: ws)) = kT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [kT]; rw [hcol 4 (by norm_num) (by norm_num), hcol 5 (by norm_num) (by norm_num),
          hcol 6 (by norm_num) (by norm_num)]
      have hpT : pT (pre n W F (TierDB.midL.getD i [] :: ws)) = pT (nxt (Emat d s (n (t + 1)) W) (pre n W F ws)) := by
        simp only [pT]; rw [hcol 7 (by norm_num) (by norm_num), hcol 8 (by norm_num) (by norm_num),
          hcol 9 (by norm_num) (by norm_num)]
      rw [hkT, hpT]
      interval_cases s
      · obtain ⟨k1, p1⟩ := nxt_C0 d (n (t + 1)) W (pre n W F ws)
        obtain ⟨cg, cab⟩ := car_sound d (hH.2.2 rfl) _ hnt
        rw [k1, p1]
        exact ⟨bx_carrier W _ _ _ _ hnt cg cab h3t _ ihK,
          bx_carrier W _ _ _ _ hnt cg (by linarith [abs_nonneg (vR d (n (t + 1))).1]) h3t _ ihP⟩
      · obtain ⟨k1, p1⟩ := nxt_C1 d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]
        refine ⟨?_, bx_zero⟩
        rcases hU with ⟨e1, -, -, e4⟩ | ⟨e1, e2, e3⟩
        · obtain ⟨cg, cab⟩ := c1_sound d (hH.1 rfl) _ hnt
          rw [e1]
          exact bx_entry W _ _ _ _ _ _ _ hnt cg cab (diag_l1 n hn W t _ e4) hent
        · rw [e1, e2, e3]; simp only [mul_zero, add_zero]; exact bx_zero
      · obtain ⟨k1, p1⟩ := nxt_FC d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]
        refine ⟨bx_zero, ?_⟩
        rcases hU with ⟨e1, -, -, e4⟩ | ⟨e1, e2, e3⟩
        · obtain ⟨cg, cab⟩ := fc_sound d (hH.2.1 rfl) _ hnt
          rw [e1]
          have hdg := diag_l1 n hn W t _ e4
          exact bx_entry W _ _ _ _ _ _ _ hnt cg cab (by simp only at hdg ⊢; linarith) hent
        · rw [e1, e2, e3]; simp only [mul_zero, add_zero]; exact bx_zero
      · obtain ⟨k1, p1⟩ := nxt_X d (n (t + 1)) W (pre n W F ws)
        rw [k1, p1]; exact ⟨bx_zero, bx_zero⟩

end EL.S92
