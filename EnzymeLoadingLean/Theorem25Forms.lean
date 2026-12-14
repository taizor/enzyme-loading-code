/-
  Phase 03: the threshold forms of Theorem 25 (main text), literally, for a path with tiers 0..L (T = L + 1 tiers),
  and the general inequalities δ_i ≤ β_i (i ≤ L - 1) and, for odd T, δ_L ≤ β_L.

  Paper: P_k = pr(k, L), Π_i = pr(0, i - 1), M_i = pr(i + 1, L - 1), d_0 = 0, d_{i+1} = (n_i + 1) d_i + (-1)^i,
  c_i = Π_i - d_i,
    β_i = n_i (c_i M_i (n_L + 2) + 2 d_i P_{i+1}) + Σ_{i<j≤L-1} n_j (P_{j+1} if j ≡ L-1 (mod 2), else M_j),
    δ_i = (2 n_i Π_i + 1) M_i - 1;
  odd T: e = Σ_{odd j ≤ L-1} n_j pr(j+1, L-1), g = Σ_{even j ≤ L-2} n_j pr(j+1, L-2),
    β_L = n_0 P_1 + n_L (2e + 1) + Σ_{even j ∈ [2, L-2]} n_j P_{j+1},  δ_L = (n_{L-1} + 1) g.
  The even-T last forms (main and additional) are not formalized in this phase.
-/
import EnzymeLoadingLean.Path

namespace EL.Path
open Finset

variable (n : ℕ → ℝ) (L : ℕ)

def P (k : ℕ) : ℝ := prI n k (L + 1)
def M (i : ℕ) : ℝ := prI n (i + 1) L

def beta (i : ℕ) : ℝ :=
  n i * (c n i * M n L i * (n L + 2) + 2 * d n i * P n L (i + 1)) +
    ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j)

def delta (i : ℕ) : ℝ := (2 * n i * Pi n i + 1) * M n L i - 1

def eL : ℝ := ∑ j ∈ (range L).filter Odd, n j * prI n (j + 1) L
def gL : ℝ := ∑ j ∈ (range (L - 1)).filter Even, n j * prI n (j + 1) (L - 1)
def betaLast : ℝ := n 0 * P n L 1 + n L * (2 * eL n L + 1) + ∑ j ∈ (Ico 2 (L - 1)).filter Even, n j * P n L (j + 1)
def deltaLast : ℝ := (n (L - 1) + 1) * gL n L

/-- the family of forms of an odd-T path: the last form and the forms of tiers 0..L-1; W* is its largest root -/
noncomputable def WstarOdd : ℝ := WstarL (betaLast n L, deltaLast n L) ((range L).toList.map (fun i => (beta n L i, delta n L i)))

theorem P_eq (j : ℕ) (hj : j ≤ L) : P n L j = prI n j L * (n L + 1) := prI_succ n j L hj

theorem delta_nonneg (hn : ∀ u, 1 ≤ n u) (i : ℕ) : 0 ≤ delta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hM := prI_ge_one n h0 (i + 1) L
  have hP := prI_ge_one n h0 0 i
  have h1 : 1 ≤ 2 * n i * prI n 0 i + 1 := by
    have : 0 ≤ 2 * n i * prI n 0 i := by have := h0 i; positivity
    linarith
  unfold delta M Pi
  linarith [one_le_mul_of_one_le_of_one_le h1 hM]

/-- **δ_i ≤ β_i** for every tier i ≤ L - 1 (sizes ≥ 1). -/
theorem delta_le_beta (hn : ∀ u, 1 ≤ n u) (i : ℕ) (hi : i < L) : delta n L i ≤ beta n L i := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hc := (cd_bounds n hn i).1
  have hd := d_nonneg n hn i
  have hM1 := prI_ge_one n h0 (i + 1) L
  have hPi : Pi n i = c n i + d n i := by simp [c]
  have hP : P n L (i + 1) = M n L i * (n L + 1) := P_eq n L (i + 1) hi
  -- the sum is at least Σ n_j prI (j+1) L = M_i - 1 (telescoping)
  have hsum : M n L i - 1 ≤
      ∑ j ∈ Ico (i + 1) L, n j * (if j % 2 = (L - 1) % 2 then P n L (j + 1) else M n L j) := by
    have ht := prI_telescope n (i + 1) L hi
    have : M n L i - 1 = ∑ j ∈ Ico (i + 1) L, n j * prI n (j + 1) L := by
      unfold M; rw [ht]; simp [WSI]
    rw [this]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hjL : j + 1 ≤ L := by simp at hj; omega
    have hpos := prI_ge_one n h0 (j + 1) L
    split_ifs
    · rw [P_eq n L (j + 1) hjL]; nlinarith [mul_nonneg (mul_nonneg (h0 j) (by linarith : (0:ℝ) ≤ prI n (j + 1) L)) (h0 L)]
    · simp [M]
  have hnL := h0 L
  have hni := h0 i
  have hfirst : 2 * n i * Pi n i * M n L i ≤
      n i * (c n i * M n L i * (n L + 2) + 2 * d n i * P n L (i + 1)) := by
    rw [hP, hPi]
    have hM0 : 0 ≤ M n L i := by unfold M; linarith
    have : 0 ≤ n i * M n L i * (c n i * n L + 2 * d n i * n L) := by positivity
    nlinarith
  unfold delta beta
  nlinarith

/-- range (L - 1) filtered by Even = {0} ∪ (Ico 2 (L - 1) filtered by Even), for L ≥ 2 -/
theorem even_range_split (hL : 2 ≤ L) :
    (range (L - 1)).filter Even = insert 0 ((Ico 2 (L - 1)).filter Even) := by
  ext j
  simp only [mem_filter, mem_range, mem_insert, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge j 2 with h | h
    · left; interval_cases j
      · rfl
      · exact absurd h2 (by decide)
    · right; exact ⟨⟨h, h1⟩, h2⟩
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨by omega, ⟨0, rfl⟩⟩
    · exact ⟨h2, h3⟩

/-- **δ_L ≤ β_L** for the last form of an odd-T path (sizes ≥ 1, L ≥ 2). -/
theorem deltaLast_le_betaLast (hn : ∀ u, 1 ≤ n u) (hL : 2 ≤ L) : deltaLast n L ≤ betaLast n L := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  -- δ_L = Σ_{even j < L-1} n_j prI (j+1) L
  have hδ : deltaLast n L = ∑ j ∈ (range (L - 1)).filter Even, n j * prI n (j + 1) L := by
    unfold deltaLast gL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have : j + 1 ≤ L - 1 := by simp at hj; omega
    have h := prI_succ n (j + 1) (L - 1) this
    rw [show L - 1 + 1 = L by omega] at h
    rw [h]; ring
  rw [hδ, even_range_split L hL, Finset.sum_insert (by simp)]
  have he : 0 ≤ eL n L := Finset.sum_nonneg (fun j _ => mul_nonneg (h0 j) (by linarith [prI_ge_one n h0 (j + 1) L]))
  have h1 : n 0 * prI n (0 + 1) L ≤ n 0 * P n L 1 := by
    rw [zero_add, P_eq n L 1 (by omega)]; have := prI_ge_one n h0 1 L
    nlinarith [mul_nonneg (mul_nonneg (h0 0) (by linarith : (0:ℝ) ≤ prI n 1 L)) (h0 L)]
  have h2 : ∑ j ∈ (Ico 2 (L - 1)).filter Even, n j * prI n (j + 1) L ≤
      ∑ j ∈ (Ico 2 (L - 1)).filter Even, n j * P n L (j + 1) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    have : j + 1 ≤ L := by simp at hj; omega
    rw [P_eq n L (j + 1) this]; have := prI_ge_one n h0 (j + 1) L
    nlinarith [mul_nonneg (mul_nonneg (h0 j) (by linarith : (0:ℝ) ≤ prI n (j + 1) L)) (h0 L)]
  unfold betaLast
  nlinarith [h0 L]

end EL.Path
