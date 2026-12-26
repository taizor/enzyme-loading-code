/-
**Theorem 5 of the paper: the n-site cycle.**  The network is the cascade network with one tier, `net 1 (fun _ => n)`:
  the forms S_0, …, S_n, the kinase K and the phosphatase P.

  Safe side in half a page.  Let z be a relative tangent vector of a steady flux on which the conservation laws vanish, M and m the
  largest and the smallest z of the forms, Δ = z_K - z_P.  The rungs give M - m < n |Δ| (or Δ = 0 and M = m).  The law of K says that a
  mean of the z of its substrates is ≤ -n z_K for z_K > 0 (loading ≤ 1/(n-1)), and the same holds for P.  With the law of the forms
  this contradicts the width, for every pair of signs of z_K, z_P.
-/
import EnzymeLoadingLean.Eigen
import EnzymeLoadingLean.CascadeFlip

set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace EL.NSite
open Finset EL.Network EL.Cascade EL.Propag

/-! ### the numbers -/

/-- a law of an enzyme: Σ C (z + s) + x z = 0 with x ≥ (n-1) Σ C, z > 0: some substrate has s ≤ -n z -/
theorem enzyme_low (n : ℕ) (C s : ℕ → ℝ) (x z m : ℝ) (hC : ∀ i < n, 0 < C i) (hx : 0 < x)
    (hl : ((n : ℝ) - 1) * ∑ i ∈ range n, C i ≤ x) (hs : ∀ i < n, m ≤ s i) (hz : 0 < z) (h : x * z + ∑ i ∈ range n, C i * (z + s i) = 0) : m ≤ -(n * z) := by
  by_contra hc
  push Not at hc
  have h1 : ∑ i ∈ range n, C i * (z - n * z) ≤ ∑ i ∈ range n, C i * (z + s i) := Finset.sum_le_sum (fun i hi => by
    have := hs i (mem_range.1 hi); have := hC i (mem_range.1 hi)
    exact mul_le_mul_of_nonneg_left (by linarith) this.le)
  have h2 : ∑ i ∈ range n, C i * (z - n * z) = -((((n : ℝ) - 1) * ∑ i ∈ range n, C i) * z) := by rw [← Finset.sum_mul]; ring
  have h3 := mul_le_mul_of_nonneg_right hl hz.le
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp at h; have := mul_pos hx hz; rcases h with h | h <;> linarith
  · have h4 : ∑ i ∈ range n, C i * (z - n * z) < ∑ i ∈ range n, C i * (z + s i) := Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.2 hn⟩ (fun i hi => by
      have := hs i (mem_range.1 hi)
      exact mul_lt_mul_of_pos_left (by linarith) (hC i (mem_range.1 hi)))
    linarith
theorem enzyme_high (n : ℕ) (C s : ℕ → ℝ) (x z M : ℝ) (hC : ∀ i < n, 0 < C i) (hx : 0 < x)
    (hl : ((n : ℝ) - 1) * ∑ i ∈ range n, C i ≤ x) (hs : ∀ i < n, s i ≤ M) (hz : z < 0) (h : x * z + ∑ i ∈ range n, C i * (z + s i) = 0) : -(n * z) ≤ M := by
  have := enzyme_low n C (fun i => -s i) x (-z) (-M) hC hx hl (fun i hi => by have := hs i hi; linarith) (by linarith) (by
    have e : ∑ i ∈ range n, C i * (-z + -s i) = -∑ i ∈ range n, C i * (z + s i) := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e]; linarith)
  linarith

section
variable (n : ℕ) (hn : 1 ≤ n) (zf : ℕ → ℝ) (zK zP : ℝ)
  (hstep : ∀ i < n, zf (i + 1) = zf i ∨ |zf (i + 1) - zf i| < |zK - zP|)

include hstep in
/-- the width of the forms -/
theorem width : ∀ j ≤ n, ∀ k ≤ j, zf j = zf k ∨ |zf j - zf k| < n * |zK - zP| := by
  have h0 := abs_nonneg (zK - zP)
  have key : ∀ j ≤ n, ∀ k ≤ j, zf j = zf k ∨ |zf j - zf k| < ((j - k : ℕ) : ℝ) * |zK - zP| := by
    intro j
    induction j with
    | zero => intro _ k hk; left; rw [Nat.le_zero.1 hk]
    | succ j ih =>
      intro hj k hk
      rcases Nat.eq_or_lt_of_le hk with h | h
      · left; rw [h]
      · have e : ((j + 1 - k : ℕ) : ℝ) = ((j - k : ℕ) : ℝ) + 1 := by rw [show j + 1 - k = (j - k) + 1 by omega]; push_cast; ring
        have hjk : (0 : ℝ) ≤ ((j - k : ℕ) : ℝ) := Nat.cast_nonneg _
        have htri := abs_sub_le (zf (j + 1)) (zf j) (zf k)
        rw [e, add_mul, one_mul]
        rcases ih (by omega) k (by omega) with h1 | h1 <;> rcases hstep j (by omega) with h2 | h2
        · left; rw [h2, h1]
        · right; rw [← h1]; have := mul_nonneg hjk h0; linarith
        · right; rw [h2]; linarith
        · right; linarith
  intro j hj k hk
  rcases key j hj k hk with h | h
  · exact Or.inl h
  · right
    have : ((j - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le j k).trans hj
    exact h.trans_le (mul_le_mul_of_nonneg_right this h0)

include hstep in
/-- a lower and an upper bound of the forms that are attained -/
theorem bounds : ∃ m M : ℝ, (∀ k ≤ n, m ≤ zf k ∧ zf k ≤ M) ∧ (∃ k ≤ n, zf k = m) ∧ (∃ k ≤ n, zf k = M) ∧ (M = m ∨ M - m < n * |zK - zP|) := by
  obtain ⟨a, ha, ha'⟩ := Finset.exists_min_image (range (n + 1)) zf ⟨0, by simp⟩
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image (range (n + 1)) zf ⟨0, by simp⟩
  have ha1 : a ≤ n := by simpa [Nat.lt_succ_iff] using ha
  have hb1 : b ≤ n := by simpa [Nat.lt_succ_iff] using hb
  refine ⟨zf a, zf b, fun k hk => ⟨ha' k (by simp; omega), hb' k (by simp; omega)⟩, ⟨a, ha1, rfl⟩, ⟨b, hb1, rfl⟩, ?_⟩
  rcases Nat.le_total a b with h | h
  · rcases width n zf zK zP hstep b hb1 a h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((le_abs_self _).trans_lt h1)
  · rcases width n zf zK zP hstep a ha1 b h with h1 | h1
    · exact Or.inl h1.symm
    · right; rw [abs_sub_comm] at h1; exact (le_abs_self _).trans_lt h1

variable (xF C1 C2 s1 s2 : ℕ → ℝ) (xK xP : ℝ) (hxF : ∀ k ≤ n, 0 < xF k) (hC1 : ∀ i < n, 0 < C1 i) (hC2 : ∀ i < n, 0 < C2 i) (hxK : 0 < xK) (hxP : 0 < xP)
  (hs1 : ∀ i < n, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ s1 i = (1 - θ) * zf i + θ * zf (i + 1)) (hs2 : ∀ i < n, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ s2 i = (1 - θ) * zf i + θ * zf (i + 1))
  (hlK : ((n : ℝ) - 1) * ∑ i ∈ range n, C1 i ≤ xK) (hlP : ((n : ℝ) - 1) * ∑ i ∈ range n, C2 i ≤ xP)
  (hT : ∑ k ∈ range (n + 1), xF k * zf k + ∑ i ∈ range n, C1 i * (zK + s1 i) + ∑ i ∈ range n, C2 i * (zP + s2 i) = 0)
  (hP : xP * zP + ∑ i ∈ range n, C2 i * (zP + s2 i) = 0)

theorem mid (m M θ a b : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ha : m ≤ a ∧ a ≤ M) (hb : m ≤ b ∧ b ≤ M) : m ≤ (1 - θ) * a + θ * b ∧ (1 - θ) * a + θ * b ≤ M := by
  have h2 : 0 ≤ 1 - θ := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha.1 h2, mul_le_mul_of_nonneg_left hb.1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left ha.2 h2, mul_le_mul_of_nonneg_left hb.2 h0]

/-- a positive combination of the forms that is ≥ 0 (≤ 0): the maximum is ≥ 0 (the minimum is ≤ 0) -/
theorem max_pos (n : ℕ) (xF zf : ℕ → ℝ) (M : ℝ) (hxF : ∀ k ≤ n, 0 < xF k) (hM : ∀ k ≤ n, zf k ≤ M) (h : 0 ≤ ∑ k ∈ range (n + 1), xF k * zf k) : 0 ≤ M := by
  by_contra hc
  push Not at hc
  have : ∑ k ∈ range (n + 1), xF k * zf k < 0 := Finset.sum_neg (fun k hk => by
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    exact mul_neg_of_pos_of_neg (hxF k hk') ((hM k hk').trans_lt hc)) ⟨0, by simp⟩
  linarith

include hn hstep hxF hC1 hC2 hxK hxP hs1 hs2 hlK hlP hT hP in
/-- **the kernel of an n-site cycle at loadings ≤ 1/(n-1) is zero** -/
theorem cycle_kernel (hK : xK * zK + ∑ i ∈ range n, C1 i * (zK + s1 i) = 0) : zK = 0 ∧ zP = 0 ∧ ∀ k ≤ n, zf k = 0 := by
  obtain ⟨m, M, hb, ⟨a, ha, ham⟩, ⟨b, hb', hbM⟩, hw⟩ := bounds n zf zK zP hstep
  have b1 : ∀ i < n, m ≤ s1 i ∧ s1 i ≤ M := fun i hi => by obtain ⟨θ, h0, h1, h2⟩ := hs1 i hi; rw [h2]; exact mid m M θ _ _ h0 h1 (hb i hi.le) (hb (i + 1) hi)
  have b2 : ∀ i < n, m ≤ s2 i ∧ s2 i ≤ M := fun i hi => by obtain ⟨θ, h0, h1, h2⟩ := hs2 i hi; rw [h2]; exact mid m M θ _ _ h0 h1 (hb i hi.le) (hb (i + 1) hi)
  have hmM : m ≤ M := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have K1 := enzyme_low n C1 s1 xK zK m hC1 hxK hlK (fun i hi => (b1 i hi).1)
  have K2 := enzyme_high n C1 s1 xK zK M hC1 hxK hlK (fun i hi => (b1 i hi).2)
  have P1 := enzyme_low n C2 s2 xP zP m hC2 hxP hlP (fun i hi => (b2 i hi).1)
  have P2 := enzyme_high n C2 s2 xP zP M hC2 hxP hlP (fun i hi => (b2 i hi).2)
  -- the law of the forms
  have hF : ∑ k ∈ range (n + 1), xF k * zf k = xK * zK + xP * zP := by linarith
  have F1 : 0 ≤ zK → 0 ≤ zP → 0 ≤ M := fun h1 h2 => max_pos n xF zf M hxF (fun k hk => (hb k hk).2) (by rw [hF]; positivity)
  have F2 : zK ≤ 0 → zP ≤ 0 → m ≤ 0 := fun h1 h2 => by
    have := max_pos n xF (fun k => -zf k) (-m) hxF (fun k hk => by have := (hb k hk).1; linarith) (by
      have e : ∑ k ∈ range (n + 1), xF k * -zf k = -∑ k ∈ range (n + 1), xF k * zf k := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [e, hF]; have := mul_nonpos_of_nonneg_of_nonpos hxK.le h1; have := mul_nonpos_of_nonneg_of_nonpos hxP.le h2; linarith)
    linarith
  have hzero : zK = 0 ∧ zP = 0 := by
    by_contra hne
    have habs := abs_cases (zK - zP)
    have hn0 : (0 : ℝ) < n := by linarith
    rcases lt_trichotomy zK 0 with k | k | k <;> rcases lt_trichotomy zP 0 with p | p | p
    · have a1 := K2 k hK; have a2 := P2 p hP; have a3 := F2 k.le p.le
      have := mul_neg_of_pos_of_neg hn0 k; have := mul_neg_of_pos_of_neg hn0 p
      rcases hw with hw | hw <;> rcases habs with ⟨e, _⟩ | ⟨e, _⟩ <;> try rw [e] at hw
      all_goals nlinarith
    · have a1 := K2 k hK; have a3 := F2 k.le p.le
      have := mul_neg_of_pos_of_neg hn0 k
      rw [p, sub_zero, abs_of_neg k] at hw
      rcases hw with hw | hw <;> nlinarith
    · have a1 := K2 k hK; have a2 := P1 p hP
      have := mul_neg_of_pos_of_neg hn0 k; have := mul_pos hn0 p
      rw [abs_of_neg (by linarith : zK - zP < 0)] at hw
      rcases hw with hw | hw <;> nlinarith
    · have a2 := P2 p hP; have a3 := F2 k.le p.le
      have := mul_neg_of_pos_of_neg hn0 p
      rw [k, zero_sub, abs_neg, abs_of_neg p] at hw
      rcases hw with hw | hw <;> nlinarith
    · exact hne ⟨k, p⟩
    · have a2 := P1 p hP; have a3 := F1 k.ge p.le
      have := mul_pos hn0 p
      rw [k, zero_sub, abs_neg, abs_of_pos p] at hw
      rcases hw with hw | hw <;> nlinarith
    · have a1 := K1 k hK; have a2 := P2 p hP
      have := mul_pos hn0 k; have := mul_neg_of_pos_of_neg hn0 p
      rw [abs_of_pos (by linarith : 0 < zK - zP)] at hw
      rcases hw with hw | hw <;> nlinarith
    · have a1 := K1 k hK; have a3 := F1 k.le p.ge
      have := mul_pos hn0 k
      rw [p, sub_zero, abs_of_pos k] at hw
      rcases hw with hw | hw <;> nlinarith
    · have a1 := K1 k hK; have a2 := P1 p hP; have a3 := F1 k.le p.le
      have := mul_pos hn0 k; have := mul_pos hn0 p
      rcases hw with hw | hw <;> rcases habs with ⟨e, _⟩ | ⟨e, _⟩ <;> try rw [e] at hw
      all_goals nlinarith
  obtain ⟨z1, z2⟩ := hzero
  rw [z1, z2] at hw
  have hMm : M = m := by rcases hw with h | h; exacts [h, by simp at h; linarith]
  have h1 := F1 z1.ge z2.ge; have h2 := F2 z1.le z2.le
  exact ⟨z1, z2, fun k hk => by have := hb k hk; linarith [this.1, this.2]⟩

include hn hstep hxF hC1 hC2 hxP hs1 hs2 hlP hT hP in
/-- **the same with the kinase clamped** (z_K = 0, no law of K) -/
theorem clamped_kernel (hK : zK = 0) : zP = 0 ∧ ∀ k ≤ n, zf k = 0 := by
  obtain ⟨m, M, hb, ⟨a, ha, ham⟩, ⟨b, hb', hbM⟩, hw⟩ := bounds n zf zK zP hstep
  have b1 : ∀ i < n, m ≤ s1 i ∧ s1 i ≤ M := fun i hi => by obtain ⟨θ, h0, h1, h2⟩ := hs1 i hi; rw [h2]; exact mid m M θ _ _ h0 h1 (hb i hi.le) (hb (i + 1) hi)
  have b2 : ∀ i < n, m ≤ s2 i ∧ s2 i ≤ M := fun i hi => by obtain ⟨θ, h0, h1, h2⟩ := hs2 i hi; rw [h2]; exact mid m M θ _ _ h0 h1 (hb i hi.le) (hb (i + 1) hi)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmM : m ≤ M := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
  have P1 := enzyme_low n C2 s2 xP zP m hC2 hxP hlP (fun i hi => (b2 i hi).1)
  have P2 := enzyme_high n C2 s2 xP zP M hC2 hxP hlP (fun i hi => (b2 i hi).2)
  subst hK
  have hF : ∑ k ∈ range (n + 1), xF k * zf k + ∑ i ∈ range n, C1 i * s1 i = xP * zP := by simp only [zero_add] at hT; linarith
  have F1 : 0 ≤ zP → 0 ≤ M := fun h => by
    by_contra hc
    push Not at hc
    have h1 : ∑ i ∈ range n, C1 i * s1 i ≤ 0 := Finset.sum_nonpos (fun i hi => by
      have hi' := mem_range.1 hi
      exact mul_nonpos_of_nonneg_of_nonpos (hC1 i hi').le ((b1 i hi').2.trans hc.le))
    have h2 := max_pos n xF zf M hxF (fun k hk => (hb k hk).2) (by have := mul_nonneg hxP.le h; linarith)
    linarith
  have F2 : zP ≤ 0 → m ≤ 0 := fun h => by
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ ∑ i ∈ range n, C1 i * s1 i := Finset.sum_nonneg (fun i hi => by
      have hi' := mem_range.1 hi
      exact mul_nonneg (hC1 i hi').le (hc.le.trans (b1 i hi').1))
    have h2 : 0 < ∑ k ∈ range (n + 1), xF k * zf k := Finset.sum_pos (fun k hk => by
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      exact mul_pos (hxF k hk') (hc.trans_le (hb k hk').1)) ⟨0, by simp⟩
    have := mul_nonpos_of_nonneg_of_nonpos hxP.le h; linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have z2 : zP = 0 := by
    rcases lt_trichotomy zP 0 with p | p | p
    · have a2 := P2 p hP; have a3 := F2 p.le
      have := mul_neg_of_pos_of_neg hn0 p
      rw [zero_sub, abs_neg, abs_of_neg p] at hw
      rcases hw with hw | hw <;> nlinarith
    · exact p
    · have a2 := P1 p hP; have a3 := F1 p.le
      have := mul_pos hn0 p
      rw [zero_sub, abs_neg, abs_of_pos p] at hw
      rcases hw with hw | hw <;> nlinarith
  rw [z2] at hw
  have hMm : M = m := by rcases hw with h | h; exacts [h, by simp at h; linarith]
  have h1 := F1 z2.ge; have h2 := F2 z2.le
  exact ⟨z2, fun k hk => by have := hb k hk; linarith [this.1, this.2]⟩
end
end EL.NSite
