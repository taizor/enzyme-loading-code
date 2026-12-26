/-
  The test on a path: symmetry (z → -z, scaling), a mixed tier exists; the largest root of W² - B W - C; small parameters.
-/
import EnzymeLoadingLean.GenPath

set_option Elab.async false

namespace EL.Gen
open Finset

variable {ε : Type}

/-- z passes the test at W -/
def PTest (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (W : ℝ) (v : ε → ℝ) (lo hi a : ℕ → ℝ) : Prop :=
  PData T n ext v lo hi a ∧ ∀ cE cT, PClosed T ext W v lo hi a cE cT → (∀ e, cE e) ∧ ∀ t < T, cT t

section
variable {T : ℕ} {n : ℕ → ℕ} {ext : ℕ → Finset ε} {W : ℝ} {v : ε → ℝ} {lo hi a : ℕ → ℝ}

theorem PTest.neg (H : PTest T n ext W v lo hi a) : PTest T n ext W (fun e => -v e) (fun t => -hi t) (fun t => -lo t) (fun t => -a t) := by
  refine ⟨⟨fun t ht => ?_, fun t ht u w huw h1 h2 => ?_⟩, fun cE cT hc => H.2 cE cT ⟨fun t ht h1 h2 => hc.m t ht (by linarith) (by linarith),
    fun t ht e he h1 h2 => hc.e t ht e he h1 ?_, fun t ht e he h1 h2 => hc.s t ht e he h1 ?_, fun t ht h1 h2 => hc.eU t ht h1 ?_, fun t ht h1 h2 => hc.sU t ht h1 ?_⟩⟩
  · have := H.1.mem t ht; constructor <;> linarith [this.1, this.2]
  · have := H.1.width t ht (-w) (-u) (by linarith) (fun e he => by have := h1 e he; constructor <;> linarith [this.1, this.2]) (fun h => by have := h2 h; constructor <;> linarith [this.1, this.2])
    linarith
  · rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  · rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩

theorem PTest.scale (H : PTest T n ext W v lo hi a) (c : ℝ) (hc0 : 0 < c) : PTest T n ext W (fun e => c * v e) (fun t => c * lo t) (fun t => c * hi t) (fun t => c * a t) := by
  have k : ∀ x y : ℝ, c * x ≤ c * y ↔ x ≤ y := fun x y => mul_le_mul_iff_right₀ hc0
  have p : ∀ x : ℝ, 0 < c * x ↔ 0 < x := fun x => mul_pos_iff_of_pos_left hc0
  have q : ∀ x : ℝ, c * x < 0 ↔ x < 0 := fun x => ⟨fun h => by by_contra h'; push Not at h'; linarith [mul_nonneg hc0.le h'], fun h => mul_neg_of_pos_of_neg hc0 h⟩
  have p' : ∀ x : ℝ, 0 ≤ c * x ↔ 0 ≤ x := fun x => mul_nonneg_iff_of_pos_left hc0
  have q' : ∀ x : ℝ, c * x ≤ 0 ↔ x ≤ 0 := fun x => by have := p x; constructor <;> intro h <;> by_contra h' <;> push Not at h' <;> [linarith [this.2 h']; linarith [this.1 h']]
  have r : ∀ x : ℝ, -(c * x) = c * -x := fun x => by ring
  have s : ∀ x : ℝ, -((W + 1) * (c * x)) = c * -((W + 1) * x) := fun x => by ring
  refine ⟨⟨fun t ht => ?_, fun t ht u w huw h1 h2 => ?_⟩, fun cE cT hc => H.2 cE cT ⟨fun t ht h1 h2 => hc.m t ht ((q' _).2 h1) ((p' _).2 h2),
    fun t ht e he h1 h2 => hc.e t ht e he h1 ?_, fun t ht e he h1 h2 => hc.s t ht e he h1 ?_, fun t ht h1 h2 => hc.eU t ht h1 ?_, fun t ht h1 h2 => hc.sU t ht h1 ?_⟩⟩
  · have := H.1.mem t ht; exact ⟨(k _ _).2 this.1, (k _ _).2 this.2⟩
  · have e : ∀ x, c * (x / c) = x := fun x => mul_div_cancel₀ x hc0.ne'
    have := H.1.width t ht (u / c) (w / c) (div_lt_div_of_pos_right huw hc0) (fun f hf => ⟨(k _ _).1 (by rw [e]; exact (h1 f hf).1), (k _ _).1 (by rw [e]; exact (h1 f hf).2)⟩)
      (fun h => ⟨(k _ _).1 (by rw [e]; exact (h2 h).1), (k _ _).1 (by rw [e]; exact (h2 h).2)⟩)
    have := mul_lt_mul_of_pos_left this hc0
    have e1 : c * (n t * (w / c - u / c)) = n t * (c * (w / c) - c * (u / c)) := by ring
    rw [e1, e, e] at this; linarith
  · simp only [p, q, r, k]; exact h2
  · simp only [p', q', s, k]; exact h2
  · simp only [p, q, r, k]; exact h2
  · simp only [p', q', s, k]; exact h2

/-- some tier has both signs -/
theorem PTest.mixed (H : PTest T n ext W v lo hi a) (hT : 0 < T) : ∃ t < T, lo t ≤ 0 ∧ 0 ≤ hi t := by
  by_contra h
  push Not at h
  exact (H.2 (fun _ => False) (fun _ => False) ⟨fun t ht h1 h2 => absurd h2 (not_le.2 (h t ht h1)), fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h, fun _ _ h _ => h, fun _ _ h _ => h⟩).2 0 hT
end

/-! ### the largest root of W² - B W - C -/

noncomputable def root (B C : ℝ) : ℝ := (B + Real.sqrt (B ^ 2 + 4 * C)) / 2
theorem root_ge (B C W : ℝ) (hC : 0 ≤ C) (h : root B C ≤ W) : 0 ≤ W ^ 2 - B * W - C := by
  have hD : 0 ≤ B ^ 2 + 4 * C := by positivity
  have h1 := Real.sq_sqrt hD; have h2 := Real.sqrt_nonneg (B ^ 2 + 4 * C)
  unfold root at h
  have h3 : -B ≤ Real.sqrt (B ^ 2 + 4 * C) := (neg_le_abs B).trans (Real.abs_le_sqrt (by linarith))
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * W - B - Real.sqrt (B ^ 2 + 4 * C)) (by linarith : 0 ≤ 2 * W - B + Real.sqrt (B ^ 2 + 4 * C))]
theorem root_lt (B C W : ℝ) (hC : 0 < C) (hW : 0 < W) (h : W < root B C) : W ^ 2 - B * W - C < 0 := by
  have hD : 0 ≤ B ^ 2 + 4 * C := by positivity
  have h1 := Real.sq_sqrt hD; have h2 := Real.sqrt_nonneg (B ^ 2 + 4 * C)
  unfold root at h
  have h3 : B < Real.sqrt (B ^ 2 + 4 * C) := (le_abs_self B).trans_lt (Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith))
  nlinarith [mul_pos (by linarith : 0 < B + Real.sqrt (B ^ 2 + 4 * C) - 2 * W) (by linarith : 0 < 2 * W - B + Real.sqrt (B ^ 2 + 4 * C))]

/-! ### small parameters -/

theorem ev (f : ℝ → ℝ) (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < f t :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt h
theorem ev0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin

/-- a width that is less than n times the difference of two enzymes of the tier -/
theorem width_of (n p q u w d : ℝ) (hn : 0 < n) (hp : u ≤ p ∧ p ≤ w) (hq : u ≤ q ∧ q ≤ w) (h1 : d < n * (p - q)) (h2 : -d < n * (p - q)) : |d| < n * (w - u) := by
  have : n * (p - q) ≤ n * (w - u) := mul_le_mul_of_nonneg_left (by linarith [hp.2, hq.1]) hn.le
  rw [abs_lt]; constructor <;> linarith
end EL.Gen
