/-
  Phase 09 (B1, B2, B4): the K/P term of a single-variable prefix as a recurrence of triples, and its lower bound.

  A K-like triple v = (x, y, z) holds the coefficients of (s_c, k₁, k₂) in the K term s_c x + k₁ y + k₂ z of a prefix
  against a tail K row (s_c, k₁, k₂).  The letters of a prefix act on it by one of three moves
  (`PrefixKP` proves that every stored single-variable letter does so, from its level-1 block):
    * carrier (C0 letters, size n): (x, y, z) ↦ (-x, (W - g) y - a x, (W - g) z - b x) with g ≤ n - 1, |a|, |b| ≤ n;
    * entry (C1 letters, first letters with a K part): ↦ (1, W + y₁, y₂) with (y₁, y₂) the new U ratio;
    * kill (all other letters with f = 1, and every letter after f = 0 with no K part): ↦ (0, 0, 0).
  The free-part start u_K is the triple (0, 1, 0) (f = 0); it stays of the form (0, y, 0), y ≥ 0 under carriers.

  `kp_good` (invariant) and `kp_value`: if every entry has |y_i| ≤ m, the carrier sizes up to the cut sum to at most N
  with W ≥ 2N - 1, then at the cut the K term is ≥ Λ E - |s_c| ≥ E - |s_c| for an alive prefix (Λ ≥ 1 the product of
  W - g over the carriers after the entry), and ≥ 0 for a dormant one, whenever k₁ ≥ 0 and E - |s_c| ≥ 0 with
  E = k₁ (W - m - 1) - |k₂| (m + 1).  The f = 0 start is not given the ratio form: it is the dormant case.
  The P term is the same statement for the mirrored triple (p, q₂, q₁) and the mirrored row (`PrefixKP`).
-/
import Mathlib

namespace EL.KPStep

/-- a move of a K-like triple -/
inductive Mv where
  | carrier (g a b n : ℝ)
  | entry (y1 y2 : ℝ)
  | kill

abbrev Tri := ℝ × ℝ × ℝ

def step (W : ℝ) : Mv → Tri → Tri
  | .carrier g a b _, v => (-v.1, (W - g) * v.2.1 - a * v.1, (W - g) * v.2.2 - b * v.1)
  | .entry y1 y2, _ => (1, W + y1, y2)
  | .kill, _ => (0, 0, 0)

/-- the size a move adds to the running sum -/
def size : Mv → ℝ
  | .carrier _ _ _ n => n
  | _ => 0

/-- admissible moves: carriers with g ≤ n - 1, |a|, |b| ≤ n, n ≥ 0; entries with |y_i| ≤ m -/
def Adm (m : ℝ) : Mv → Prop
  | .carrier g a b n => g ≤ n - 1 ∧ |a| ≤ n ∧ |b| ≤ n ∧ 0 ≤ n
  | .entry y1 y2 => |y1| ≤ m ∧ |y2| ≤ m
  | .kill => True

/-- the invariant at running size σ (c = W - N + 1 the common denominator) -/
def Good (W m c σ : ℝ) (v : Tri) : Prop :=
  (v.1 = 0 ∧ v.2.2 = 0 ∧ 0 ≤ v.2.1) ∨
  ∃ Λ y1 y2 : ℝ, 1 ≤ Λ ∧ |y1| ≤ m ∧ |y2| ≤ m ∧ |v.1| = 1 ∧
    |v.2.1 - Λ * (W + y1)| ≤ Λ * σ / c ∧ |v.2.2 - Λ * y2| ≤ Λ * σ / c

theorem good_step (W m c σ : ℝ) (hc : 1 ≤ c) (hσ : 0 ≤ σ) (mv : Mv) (hmv : Adm m mv)
    (hcg : ∀ g a b n, mv = .carrier g a b n → c ≤ W - g) (v : Tri) (hv : Good W m c σ v) :
    Good W m c (σ + size mv) (step W mv v) := by
  have hc0 : 0 < c := by linarith
  cases mv with
  | kill => left; simp [step]
  | entry y1 y2 =>
    right
    refine ⟨1, y1, y2, le_rfl, hmv.1, hmv.2, by simp [step], ?_, ?_⟩ <;>
      simp only [step, size, add_zero, one_mul, sub_self, abs_zero] <;> positivity
  | carrier g a b n =>
    obtain ⟨hg, ha, hb, hn⟩ := hmv
    have hWg : c ≤ W - g := hcg g a b n rfl
    have hWg0 : 0 < W - g := by linarith
    simp only [size]
    rcases hv with ⟨h1, h2, h3⟩ | ⟨Λ, y1, y2, hΛ, hy1, hy2, hx, hd1, hd2⟩
    · left; simp only [step, h1, h2]; refine ⟨by ring, by ring, ?_⟩; simp; positivity
    · right
      refine ⟨(W - g) * Λ, y1, y2, by nlinarith, hy1, hy2, by simp [step, abs_neg, hx], ?_, ?_⟩
      · -- |(W - g) d - a x| ≤ (W - g) Λ σ / c + n ≤ (W - g) Λ (σ + n) / c
        have e : (W - g) * v.2.1 - a * v.1 - (W - g) * Λ * (W + y1) = (W - g) * (v.2.1 - Λ * (W + y1)) - a * v.1 := by ring
        simp only [step]; rw [e]
        have t1 : |(W - g) * (v.2.1 - Λ * (W + y1))| ≤ (W - g) * (Λ * σ / c) := by
          rw [abs_mul, abs_of_pos hWg0]; exact mul_le_mul_of_nonneg_left hd1 hWg0.le
        have t2 : |a * v.1| ≤ n := by rw [abs_mul, hx, mul_one]; exact ha
        have t3 : n ≤ (W - g) * Λ * n / c := by
          rw [le_div_iff₀ hc0]; have : c ≤ (W - g) * Λ := by nlinarith
          nlinarith
        calc |(W - g) * (v.2.1 - Λ * (W + y1)) - a * v.1|
            ≤ |(W - g) * (v.2.1 - Λ * (W + y1))| + |a * v.1| := abs_sub _ _
          _ ≤ (W - g) * (Λ * σ / c) + (W - g) * Λ * n / c := by linarith
          _ = (W - g) * Λ * (σ + n) / c := by ring
      · have e : (W - g) * v.2.2 - b * v.1 - (W - g) * Λ * y2 = (W - g) * (v.2.2 - Λ * y2) - b * v.1 := by ring
        simp only [step]; rw [e]
        have t1 : |(W - g) * (v.2.2 - Λ * y2)| ≤ (W - g) * (Λ * σ / c) := by
          rw [abs_mul, abs_of_pos hWg0]; exact mul_le_mul_of_nonneg_left hd2 hWg0.le
        have t2 : |b * v.1| ≤ n := by rw [abs_mul, hx, mul_one]; exact hb
        have t3 : n ≤ (W - g) * Λ * n / c := by
          rw [le_div_iff₀ hc0]; have : c ≤ (W - g) * Λ := by nlinarith
          nlinarith
        calc |(W - g) * (v.2.2 - Λ * y2) - b * v.1|
            ≤ |(W - g) * (v.2.2 - Λ * y2)| + |b * v.1| := abs_sub _ _
          _ ≤ (W - g) * (Λ * σ / c) + (W - g) * Λ * n / c := by linarith
          _ = (W - g) * Λ * (σ + n) / c := by ring

theorem good_mono (W m c σ σ' : ℝ) (hc : 1 ≤ c) (hσ : σ ≤ σ') (v : Tri) (h : Good W m c σ v) : Good W m c σ' v := by
  rcases h with h | ⟨Λ, y1, y2, hΛ, hy1, hy2, hx, hd1, hd2⟩
  · exact Or.inl h
  · have : Λ * σ / c ≤ Λ * σ' / c := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    exact Or.inr ⟨Λ, y1, y2, hΛ, hy1, hy2, hx, hd1.trans this, hd2.trans this⟩

/-- **the K term lower bound** (KTERM): a good triple at running size σ ≤ c gives a nonnegative K term when k₁ ≥ 0 and
E - |s_c| ≥ 0, with E = k₁ (W - m - 1) - |k₂| (m + 1); in the alive case the term is ≥ Λ E - |s_c|. -/
theorem kp_value (W m c σ : ℝ) (hc : 1 ≤ c) (hσ0 : 0 ≤ σ) (hσ : σ ≤ c) (v : Tri) (hv : Good W m c σ v)
    (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hE : |sc| + |k2| * (m + 1) ≤ k1 * (W - m - 1)) :
    0 ≤ sc * v.1 + k1 * v.2.1 + k2 * v.2.2 := by
  rcases hv with ⟨h1, h2, h3⟩ | ⟨Λ, y1, y2, hΛ, hy1, hy2, hx, hd1, hd2⟩
  · rw [h1, h2]; nlinarith
  · have hc0 : 0 < c := by linarith
    have hq : Λ * σ / c ≤ Λ := by rw [div_le_iff₀ hc0]; nlinarith
    have hm0 : 0 ≤ m := le_trans (abs_nonneg _) hy1
    -- each part
    have p1 : -|sc| ≤ sc * v.1 := by
      have : |sc * v.1| = |sc| := by rw [abs_mul, hx, mul_one]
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
    have hE' : 0 ≤ k1 * (W - m - 1) - |k2| * (m + 1) := by linarith [abs_nonneg sc]
    have hL := mul_nonneg (sub_nonneg.2 hΛ) hE'
    nlinarith

/-- running a list of moves (applied left to right) -/
def run (W : ℝ) (v : Tri) : List Mv → Tri
  | [] => v
  | mv :: ms => run W (step W mv v) ms

def total : List Mv → ℝ
  | [] => 0
  | mv :: ms => size mv + total ms

theorem good_run (W m c : ℝ) (hc : 1 ≤ c) : ∀ (ms : List Mv) (σ : ℝ) (v : Tri), 0 ≤ σ →
    (∀ mv ∈ ms, Adm m mv ∧ ∀ g a b n, mv = .carrier g a b n → c ≤ W - g) → Good W m c σ v →
    Good W m c (σ + total ms) (run W v ms)
  | [], σ, v, _, _, hv => by simpa [total, run] using hv
  | mv :: ms, σ, v, hσ, hms, hv => by
    have h1 := hms mv List.mem_cons_self
    have hs : 0 ≤ size mv := by
      cases mv with
      | carrier g a b n => exact h1.1.2.2.2
      | entry => simp [size]
      | kill => simp [size]
    have := good_run W m c hc ms (σ + size mv) (step W mv v) (by linarith)
      (fun mv' h => hms mv' (List.mem_cons_of_mem _ h)) (good_step W m c σ hc hσ mv h1.1 h1.2 v hv)
    simpa [run, total, add_assoc] using this

/-- **the K term of a run** -/
theorem kp_run (W m N : ℝ) (hN : 0 ≤ N) (hWN : 2 * N - 1 ≤ W) (hWN' : N ≤ W) (ms : List Mv)
    (hms : ∀ mv ∈ ms, Adm m mv ∧ ∀ g a b n, mv = .carrier g a b n → W - N + 1 ≤ W - g) (htot : total ms ≤ N)
    (v : Tri) (hv : (v.1 = 0 ∧ v.2.2 = 0 ∧ 0 ≤ v.2.1))
    (sc k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hE : |sc| + |k2| * (m + 1) ≤ k1 * (W - m - 1)) :
    0 ≤ sc * (run W v ms).1 + k1 * (run W v ms).2.1 + k2 * (run W v ms).2.2 := by
  have hc : 1 ≤ W - N + 1 := by linarith
  have h0 : 0 ≤ total ms := by
    clear hv htot
    induction ms with
    | nil => simp [total]
    | cons mv ms ih =>
      have h1 := (hms mv List.mem_cons_self).1
      have hs : 0 ≤ size mv := by
        cases mv with
        | carrier g a b n => exact h1.2.2.2
        | entry => simp [size]
        | kill => simp [size]
      have := ih (fun mv' h => hms mv' (List.mem_cons_of_mem _ h))
      simp only [total]; linarith
  have hg := good_run W m (W - N + 1) hc ms 0 v le_rfl hms (Or.inl hv)
  rw [zero_add] at hg
  exact kp_value W m (W - N + 1) (total ms) hc h0 (by linarith) _ hg sc k1 k2 hk1 hE

end EL.KPStep
