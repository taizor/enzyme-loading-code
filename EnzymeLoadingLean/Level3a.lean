/-
  Phase 06 (D, E): the actual (C1) of U001 and the 44 certified U parts for the U-ratio sets of the original transfer
  (level 3a), the domain of Lemma S55 on an actual path, and a sided family lemma.
  * `U001_level3a`, `batch44_level3a`: s_f - h(-s_U) ≥ 0 with h the support function of Horig, the U ratios of the
    20-state products of the stored vertex letters (EL.Deriv.word_ratio), on every actual path, both parities.
  * `path_domain_inCone`: on an actual path with W ≥ W*, every tier is in the domain of the cone certificates, so every
    stored letter of every tier is a nonnegative combination of generators (cone part of Lemma S55).
  * `uniform_sided`, `sided_family`: h_t(d) ≤ X_t M(d) + Z_t m(d) (M, m the larger and smaller modulus), so every U part
    with s_f ≥ X_{L-2} M(s_U) + Z_{L-2} m(s_U) at the region point satisfies the actual (C1), without a certificate.
  Phase 19: the batch statements of earlier files (`EL.S64.batch44_actual_C1`, `EL.Path.batch_odd_path`,
  `EL.Path.batch_all_parities_path`) moved here, so that only this file and later ones depend on the Phase 02 batch.
-/
import EnzymeLoadingLean.ActualC1
import EnzymeLoadingLean.Cones686.Cover
import EnzymeLoadingLean.Batch.Coverage

namespace EL.S64
open EL EL.S88 EL.Support EL.Cones EL.Path EL.Deriv

theorem h_congr (H H' : Finset Row) (hH : H.Nonempty) (hH' : H'.Nonempty) (e : H = H') (u : Row) :
    h H hH u = h H' hH' u := by subst e; rfl

/-- the support function of the U ratios of the original transfer -/
noncomputable def hO (n : ℕ → ℝ) (W : ℝ) (t : ℕ) (u : Row) : ℝ :=
  h (Horig n W t) (by rw [Horig_eq]; exact Ht_ne n t) u

theorem hO_eq (n : ℕ → ℝ) (W : ℝ) (t : ℕ) (u : Row) : hO n W t u = hT n t u :=
  h_congr _ _ _ _ (Horig_eq n W t) u

/-- **U001-LEVEL3A**: the actual (C1) for the support function of the U ratios of the original 20-state transfer -/
theorem U001_level3a (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hO n W (m + 1) (-(uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(uKey (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  rw [hO_eq]; exact U001_actual_C1 n hn m W hW

/-- **the 44 certified U parts: the actual (C1)**, both parities, every length -/
theorem batch44_actual_C1 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries,
      0 ≤ (uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
        hT n (m + 1) (-(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
          -(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  intro e he
  exact actual_C1 (uOf e.d) (fun todd k hk x hx hB => EL.S88.Batch.batch_C1 e he todd k hk x hx hB) n hn m W hW

/-- **BATCH44-LEVEL3A** -/
theorem batch44_level3a (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries,
      0 ≤ (uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
        hO n W (m + 1) (-(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
          -(uOf e.d (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  intro e he; rw [hO_eq]; exact batch44_actual_C1 n hn m W hW e he

/-- **GENERATOR-DOMAIN on an actual path**: with W ≥ W*, every stored letter at every tier t ≤ L (size n_t) is a
nonnegative combination of the generators of its type -/
theorem path_domain_inCone (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (t : ℕ) (ht : t ≤ m + 3) (typ : Nat) (htyp : typ < 3) (i : Nat) (hi : i < EL.Cone.countOf typ) :
    EL.Cone.InCone {G | ∃ g ∈ EL.Cone.gensOf typ, G = mat (EL.Cone.letterOf typ g) (n t) W}
      (mat (EL.Cone.letterOf typ i) (n t) W) :=
  EL.Cone.letter_inCone typ htyp i hi (n t) W (hn t) (EL.Cone.generator_domain n hn m W hW t ht)

/-- the sided bound is at most X M + Z m (larger and smaller modulus) -/
theorem Fs_le_uniform (par : Bool) (X Z : ℝ) (hZ : 1 ≤ Z) (hXZ : 1 ≤ X - Z) (d : Row) :
    Fs par X Z d ≤ X * max |d.1| |d.2| + Z * min |d.1| |d.2| := by
  obtain ⟨x, y⟩ := d
  have hm : min |x| |y| ≤ max |x| |y| := min_le_max
  have hm0 : 0 ≤ min |x| |y| := le_min (abs_nonneg _) (abs_nonneg _)
  cases par <;> simp only [Fs, FsE, Bool.false_eq_true, if_false, if_true, Prod.fst_neg, Prod.snd_neg] <;>
    split_ifs <;>
    simp only [abs_of_nonneg, abs_of_nonpos, max_def, min_def] at * <;> split_ifs at * <;>
    first
    | nlinarith [abs_nonneg x, abs_nonneg y, le_abs_self x, le_abs_self y, neg_abs_le x, neg_abs_le y]
    | (rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] at *; nlinarith [abs_nonneg y, le_abs_self y, neg_abs_le y])

/-- **uniform sided bound**: h_t(d) ≤ X_t M(d) + Z_t m(d) for every t and every direction (from PREM-SIDED) -/
theorem uniform_sided (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (d : Row) :
    hT n t d ≤ XT n t * max |d.1| |d.2| + ZT n t * min |d.1| |d.2| := by
  obtain ⟨hZ, hXZ⟩ := XZ_inv n hn t
  exact le_trans (prem_sided n hn t d) (Fs_le_uniform _ _ _ hZ hXZ d)

/-- **SIDED-FAMILY-LEMMA**: any U part u (no certificate needed) whose s_f dominates X_{L-2} M(s_U) + Z_{L-2} m(s_U)
at the region point satisfies the actual (C1) there -/
theorem sided_family (u : Expr → Expr → Expr → Expr → Expr × Expr × Expr) (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ)
    (W : ℝ) (hdom : let U := u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m))); let x := regionPt n m W
      XT n (m + 1) * max |U.2.1.eval x| |U.2.2.eval x| + ZT n (m + 1) * min |U.2.1.eval x| |U.2.2.eval x| ≤ U.1.eval x) :
    0 ≤ (u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).1.eval (regionPt n m W) -
      hT n (m + 1) (-(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
        -(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W)) := by
  have := uniform_sided n hn (m + 1) (-(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.1.eval (regionPt n m W),
    -(u (1 + A) (1 + B) (1 + C) (formsW (decide (Odd m)))).2.2.eval (regionPt n m W))
  simp only [abs_neg] at this
  simp only at hdom
  linarith

/-- X_t and Z_t are nondecreasing in t -/
theorem XZ_mono (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) :
    XT n t ≤ XT n (t + 1) ∧ ZT n t ≤ ZT n (t + 1) := by
  obtain ⟨-, -, hZ0, -, -, hX1⟩ := XZ_bounds n hn t
  have := hn (t + 1)
  rw [XT_succ, ZT_succ]
  constructor <;> split_ifs <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n (t + 1)) hZ0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ n (t + 1)) (by linarith : (0 : ℝ) ≤ XT n t)]

/-- **WBOUND on the whole range t ≤ L - 2** (the range of S141 / S112-S113-LAST): W ≥ X_t + 2 Z_t + 2 -/
theorem WBOUND_L2 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ t ≤ m + 1, XT n t + 2 * ZT n t + 2 ≤ W := by
  have top : XT n (m + 1) + 2 * ZT n (m + 1) + 2 ≤ W := by
    have hS := (S89_all n m hn W hW).1
    have hs := XZ_sum n (m + 1)
    obtain ⟨hP, hPX, -, -, -, -⟩ := XZ_bounds n hn (m + 1)
    have hP1 : PiT n (m + 1) = (n (m + 1) + 1) * PiT n m := PiT_succ n m
    have ha := hn (m + 1); have hb := hn (m + 2); have hc := hn (m + 3)
    have hPm := (XZ_bounds n hn m).1
    have e1 : 3 * ((n (m + 1) + 1) * PiT n m) ≤ n (m + 2) * (n (m + 3) + 2) * (n (m + 1) + 1) * PiT n m := by
      have h3 : 3 ≤ n (m + 2) * (n (m + 3) + 2) := by nlinarith
      have hpos : 0 ≤ (n (m + 1) + 1) * PiT n m := by positivity
      nlinarith
    have e2 : 1 ≤ n (m + 2) * n (m + 3) := by nlinarith
    nlinarith
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => exact top
  | of_succ k hk ih =>
    obtain ⟨h1, h2⟩ := XZ_mono n hn k
    linarith

end EL.S64

namespace EL.Path
open EL.S88 Expr
variable (n : ℕ → ℝ) (m : ℕ)

/-- the same for every certified entry of the batch (44 U parts), both parities -/
theorem batch_all_parities_path (hn : ∀ u, 1 ≤ n u) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries, ∃ k < 8,
      (∀ g ∈ (stmt (uOf e.d) (decide (Odd m)) k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt (uOf e.d) (decide (Odd m)) k).1.eval (regionPt n m W) := by
  intro e he
  obtain ⟨hx, hG⟩ := region_and_G_all n m hn W hW
  exact C1_covered (uOf e.d) _ (fun k hk x hx hB => EL.S88.Batch.batch_C1 e he _ k hk x hx hB) _ hx hG

/-- the same for every certified entry of the Phase 02 batch (44 U parts) -/
theorem batch_odd_path (hn : ∀ u, 1 ≤ n u) (hm : Odd m) (W : ℝ) (hW : WstarOdd n (m + 3) ≤ W) :
    ∀ e ∈ EL.S88.Batch.allEntries, ∃ k < 8, (∀ g ∈ (stmt (uOf e.d) true k).2, 0 ≤ g.eval (regionPt n m W)) ∧
      0 ≤ (stmt (uOf e.d) true k).1.eval (regionPt n m W) := by
  intro e he
  obtain ⟨hx, hG⟩ := region_and_G n m hn hm W hW
  exact C1_covered (uOf e.d) true (fun k hk x hx hB => EL.S88.Batch.batch_C1 e he true k hk x hx hB) _ hx hG

end EL.Path
