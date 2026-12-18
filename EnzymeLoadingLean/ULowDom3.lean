/-
  Phase 11 (continued, B3): growth of X − Π and 2Z − Π along the path (for base4: cut t = m + 1 ≥ 5, i.e. m ≥ 4).
    X_{t+1} − Π_{t+1} ≥ 2 (X_t − Π_t) + [t+1 odd],   2Z_{t+1} − Π_{t+1} ≥ 2 (2Z_t − Π_t) + 2 [t+1 even]
  hence for t ≥ 5: X_t − Π_t ≥ 21 and 2Z_t − Π_t ≥ 20 (`Xq_21`, `F_20`); the minimum is attained with all sizes 1
  (S0 ≥ 10, S1 ≥ 5 at T ≥ 4 in verify_s88.py, T4).  No integrality is used.
-/
import EnzymeLoadingLean.ULowDom2

namespace EL.ULowDom
open EL EL.S88 EL.Path EL.S88Asm

theorem Xq_step (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (h0 : 0 ≤ XT n t - PiT n t) :
    2 * (XT n t - PiT n t) + (if Odd (t + 1) then 1 else 0) ≤ XT n (t + 1) - PiT n (t + 1) := by
  rw [XT_succ, PiT_succ]
  have h1 := hn (t + 1)
  split_ifs <;> nlinarith

theorem F_step (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) (h0 : 0 ≤ 2 * ZT n t - PiT n t) :
    2 * (2 * ZT n t - PiT n t) + (if Even (t + 1) then 2 else 0) ≤ 2 * ZT n (t + 1) - PiT n (t + 1) := by
  rw [ZT_succ, PiT_succ]
  have h1 := hn (t + 1)
  split_ifs <;> nlinarith

theorem Xq_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) : 0 ≤ XT n t - PiT n t := by
  rcases t with _ | t
  · obtain ⟨hP, hX, -⟩ := XZ_init n; rw [hP, hX]; simp
  · linarith [Xq_one n hn (t + 1) (by omega)]

theorem F_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (t : ℕ) : 0 ≤ 2 * ZT n t - PiT n t := by
  linarith [Zhalf n hn t]

theorem Xq_21 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, 5 ≤ t → 21 ≤ XT n t - PiT n t
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by
    have h1 := Xq_one n hn 1 le_rfl
    have h2 := Xq_step n hn 1 (Xq_nonneg n hn 1)
    have h3 := Xq_step n hn 2 (Xq_nonneg n hn 2)
    have h4 := Xq_step n hn 3 (Xq_nonneg n hn 3)
    have h5 := Xq_step n hn 4 (Xq_nonneg n hn 4)
    simp (config := { decide := true }) at h2 h3 h4 h5
    linarith
  | t + 6, _ => by
    have ih := Xq_21 n hn (t + 5) (by omega)
    have := Xq_step n hn (t + 5) (Xq_nonneg n hn _)
    split_ifs at this <;> linarith

theorem F_20 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) : ∀ t, 5 ≤ t → 20 ≤ 2 * ZT n t - PiT n t
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by
    have h0 := F_nonneg n hn 1
    have h2 := F_step n hn 1 (F_nonneg n hn 1)
    have h3 := F_step n hn 2 (F_nonneg n hn 2)
    have h4 := F_step n hn 3 (F_nonneg n hn 3)
    have h5 := F_step n hn 4 (F_nonneg n hn 4)
    simp (config := { decide := true }) at h2 h3 h4 h5
    linarith
  | t + 6, _ => by
    have ih := F_20 n hn (t + 5) (by omega)
    have := F_step n hn (t + 5) (F_nonneg n hn _)
    split_ifs at this <;> linarith

end EL.ULowDom
