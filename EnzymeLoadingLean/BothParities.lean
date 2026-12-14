/-
  Phase 04: both parities.
  * X_t, Z_t, Π_t of a prefix (tiers 0..t): definitions, X + Z + 1 = 2Π, initial values, one-tier recurrences by
    parity, basic inequalities, and the cut alignment with S88Forms (Pp, Xp, Zp at t = m = L - 3; lvl2 = t = m + 1).
  * even T: the region identities of `forms` (todd = false), region and G ≥ 0 from W ≥ W*.
  * the unified W* (odd and even T) and region_and_G for every T ≥ 4; connection to U001 and the 44 entries.
  * Lemma S89 for both parities, with the even-T identity Q_L = ρ - α X' - γ Z'.
-/
import EnzymeLoadingLean.EvenForms
import EnzymeLoadingLean.GLink

namespace EL.Path
open Finset EL EL.S88

variable (n : ℕ → ℝ)

/-! ## X_t, Z_t, Π_t -/

/-- Π_t = pr(0, t) -/
def PiT (t : ℕ) : ℝ := prI n 0 (t + 1)
/-- X_t = Π_t + E_1(0, t) (odd weighted suffix sum) -/
def XT (t : ℕ) : ℝ := PiT n t + WSI n (oddW n) 0 (t + 1)
/-- Z_t = n_0 pr(1, t) + E_0(1, t) = E_0(0, t) (even weighted suffix sum) -/
def ZT (t : ℕ) : ℝ := WSI n (evenW n) 0 (t + 1)

theorem XZ_sum (t : ℕ) : XT n t + ZT n t + 1 = 2 * PiT n t := by
  have h : WSI n n 0 (t + 1) = WSI n (oddW n) 0 (t + 1) + WSI n (evenW n) 0 (t + 1) := by
    rw [← WSI_add]; congr 1; funext j; exact split_parity n j
  unfold XT ZT PiT; rw [prI_telescope n 0 (t + 1) (by omega), h]; ring

theorem XZ_init : PiT n 0 = n 0 + 1 ∧ XT n 0 = n 0 + 1 ∧ ZT n 0 = n 0 := by
  have hp : PiT n 0 = n 0 + 1 := by unfold PiT; rw [prI_succ n 0 0 le_rfl, prI_self]; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold XT; rw [hp, WSI_succ n _ 0 0 le_rfl, WSI_empty]; simp [oddW]
  · unfold ZT; rw [WSI_succ n _ 0 0 le_rfl, WSI_empty]; simp [evenW, show Even 0 from ⟨0, rfl⟩]

theorem PiT_succ (t : ℕ) : PiT n (t + 1) = (n (t + 1) + 1) * PiT n t := by
  unfold PiT; rw [prI_succ n 0 (t + 1) (by omega)]; ring

theorem XT_succ (t : ℕ) : XT n (t + 1) = (n (t + 1) + 1) * XT n t + (if Odd (t + 1) then n (t + 1) else 0) := by
  unfold XT PiT; rw [WSI_succ n _ 0 (t + 1) (by omega), prI_succ n 0 (t + 1) (by omega)]; simp [oddW]; ring

theorem ZT_succ (t : ℕ) : ZT n (t + 1) = (n (t + 1) + 1) * ZT n t + (if Even (t + 1) then n (t + 1) else 0) := by
  unfold ZT; rw [WSI_succ n _ 0 (t + 1) (by omega)]; simp [evenW]

/-- basic inequalities (sizes ≥ 1) -/
theorem XZ_bounds (hn : ∀ u, 1 ≤ n u) (t : ℕ) :
    2 ≤ PiT n t ∧ PiT n t ≤ XT n t ∧ 0 ≤ ZT n t ∧ ZT n t ≤ XT n t ∧ XT n t ≤ 2 * PiT n t - 1 ∧ 1 ≤ XT n t := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  have hP : 2 ≤ PiT n t := by
    unfold PiT; rw [prI_zero n (t + 1) (by omega)]
    have := prI_ge_one n h0 1 (t + 1); nlinarith [hn 0]
  have hO : 0 ≤ WSI n (oddW n) 0 (t + 1) := WSI_nonneg n h0 _ (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) _ _
  have hZ : 0 ≤ ZT n t := WSI_nonneg n h0 _ (fun j => by unfold evenW; split_ifs <;> simp [h0 j]) _ _
  have hs := XZ_sum n t
  have hX : PiT n t ≤ XT n t := by unfold XT; linarith
  refine ⟨hP, hX, hZ, by linarith, by linarith, by linarith⟩

/-! ## Cut alignment: the prefix quantities of `forms` and `lvl2` -/

theorem F_Pp (todd : Bool) : (F todd).1 = PpE := by cases todd <;> rfl
theorem F_Xp (todd : Bool) : (F todd).2.1 = PpE + S0 := by cases todd <;> rfl
theorem F_Zp (todd : Bool) : (F todd).2.2.1 = ZpE := by cases todd <;> rfl
theorem L2_parity (m : ℕ) : (L2 (decide (Odd m))).2.2.2 = decide (Odd (m + 1)) := by
  rcases Nat.even_or_odd m with h | h
  · have : ¬ Odd m := Nat.not_odd_iff_even.2 h
    simp [L2, lvl2, this, h.add_one]
  · have : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 h.add_one
    simp [L2, lvl2, h, this]

section cut
variable (m : ℕ) (W : ℝ)

theorem eval_base :
    (1 + A).eval (regionPt n m W) = n (m + 1) ∧ (1 + B).eval (regionPt n m W) = n (m + 2) ∧
      (1 + C).eval (regionPt n m W) = n (m + 3) ∧ (1 + N0).eval (regionPt n m W) = n 0 ∧
      S0.eval (regionPt n m W) = S0r n m ∧ S1.eval (regionPt n m W) = S1r n m ∧
      w.eval (regionPt n m W) = W + 1 - beta n (m + 3) (m + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regionPt, rx, A, B, C, N0, S0, S1, w]

/-- the prefix quantities of `forms` at the region point are Π_m, X_m, Z_m of the path -/
theorem cut_m : PpE.eval (regionPt n m W) = PiT n m ∧ (PpE + S0).eval (regionPt n m W) = XT n m ∧
    ZpE.eval (regionPt n m W) = ZT n m := by
  obtain ⟨-, -, -, eN, eS0, eS1, -⟩ := eval_base n m W
  have hPi : PiT n m = (n 0 + 1) * Pim n m := by unfold PiT Pim; exact prI_zero n (m + 1) (by omega)
  have hO : WSI n (oddW n) 0 (m + 1) = S0r n m := by rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [oddW, S0r]
  have hE : ZT n m = n 0 * Pim n m + S1r n m := by
    unfold ZT; rw [WSI_bot_zero n _ (m + 1) (by omega)]; simp [evenW, S1r, Pim, show Even 0 from ⟨0, rfl⟩]
  have hP := Pim_eq n m
  refine ⟨?_, ?_, ?_⟩
  · simp only [PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eN, eS0, eS1, Nat.cast_one]
    rw [hPi, hP] <;> ring
  · simp only [PpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eN, eS0, eS1, Nat.cast_one]
    unfold XT; rw [hPi, hO, hP] <;> ring
  · simp only [ZpE, n0E, PiE, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, eN, eS0, eS1, Nat.cast_one]
    rw [hE, hP] <;> ring

/-- `lvl2` extends the prefix to the tier L - 2 = m + 1: X2 = X_{m+1}, Z2 = Z_{m+1}, P2 = Π_{m+1} (both parities) -/
theorem cut_lvl2 (todd : Bool) (htodd : todd = decide (Odd m)) :
    (L2 todd).1.eval (regionPt n m W) = XT n (m + 1) ∧ (L2 todd).2.1.eval (regionPt n m W) = ZT n (m + 1) ∧
      (L2 todd).2.2.1.eval (regionPt n m W) = PiT n (m + 1) := by
  obtain ⟨eA, -, -, -, -, -, -⟩ := eval_base n m W
  obtain ⟨hPp, hXp, hZp⟩ := cut_m n m W
  have hL : L2 todd = lvl2 (F todd).1 (F todd).2.1 (F todd).2.2.1 (1 + A) todd := rfl
  rw [hL, F_Pp, F_Xp, F_Zp]
  subst htodd
  rcases Nat.even_or_odd m with h | h
  · have h1 : ¬ Odd m := Nat.not_odd_iff_even.2 h
    have h2 : Odd (m + 1) := h.add_one
    have h3 : ¬ Even (m + 1) := Nat.not_even_iff_odd.2 h2
    simp only [lvl2, h1, decide_false, Bool.false_eq_true, ite_false, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat,
      Nat.cast_one, eA, hPp, hXp, hZp, XT_succ, ZT_succ, PiT_succ, h2, h3, ite_true]
    refine ⟨?_, ?_, ?_⟩ <;> first | rfl | ring | simp | (simp; ring)
  · have h2 : Even (m + 1) := h.add_one
    have h3 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.2 h2
    simp only [lvl2, h, decide_true, ite_true, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one,
      Nat.cast_zero, eA, hPp, hXp, hZp, XT_succ, ZT_succ, PiT_succ, h2, h3, ite_false]
    refine ⟨?_, ?_, ?_⟩ <;> first | rfl | ring | simp | (simp; ring)

end cut

/-! ## Even T: the region identities of `forms (…) false` -/

section even
variable {n}
variable (m : ℕ) (hm : Even m)
include hm

theorem dL1_even : d n (m + 2) = (n (m + 1) + 1) * S0r n m + n (m + 1) := by
  rw [show d n (m + 2) = (n (m + 1) + 1) * d n (m + 1) + (-1) ^ (m + 1) from rfl, d_eq,
    (hm.add_one).neg_one_pow]
  simp [S0r, hm]; ring

theorem betaL1_even : beta n (m + 3) (m + 2) =
    n (m + 2) * ((n 0 + 1) * Pim n m * (n (m + 1) + 1) * (n (m + 3) + 2) +
      n (m + 3) * ((n (m + 1) + 1) * S0r n m + n (m + 1))) := by
  have hPi : Pi n (m + 2) = (n 0 + 1) * Pim n m * (n (m + 1) + 1) := by
    unfold Pi Pim; rw [prI_succ n 0 (m + 1) (by omega), prI_zero n (m + 1) (by omega)]
  have hc : c n (m + 2) = (n 0 + 1) * Pim n m * (n (m + 1) + 1) - ((n (m + 1) + 1) * S0r n m + n (m + 1)) := by
    unfold c; rw [hPi, dL1_even m hm]
  have hM : M n (m + 3) (m + 2) = 1 := by unfold M; rw [show m + 2 + 1 = m + 3 by omega, prI_self]
  have hP : P n (m + 3) (m + 2 + 1) = n (m + 3) + 1 := by
    unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n (m + 3) (m + 3) le_rfl, prI_self] <;> ring
  have hS : ∑ j ∈ Ico (m + 2 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) = 0 := by
    rw [show m + 2 + 1 = m + 3 by omega, Finset.Ico_self, Finset.sum_empty]
  unfold beta
  rw [hc, hM, hP, hS, dL1_even m hm]; ring

theorem betaL2_even : beta n (m + 3) (m + 1) =
    n (m + 1) * (((n 0 + 1) * Pim n m - (S0r n m + 1)) * (n (m + 2) + 1) * (n (m + 3) + 2) +
      2 * (S0r n m + 1) * (n (m + 2) + 1) * (n (m + 3) + 1)) + n (m + 2) * (n (m + 3) + 1) := by
  have hd : d n (m + 1) = S0r n m + 1 := by rw [d_eq]; simp [S0r, hm]
  have hc : c n (m + 1) = (n 0 + 1) * Pim n m - (S0r n m + 1) := by
    unfold c Pi Pim; rw [prI_zero n (m + 1) (by omega), hd]
  have hM : M n (m + 3) (m + 1) = n (m + 2) + 1 := by
    unfold M; rw [show m + 1 + 1 = m + 2 by omega, show m + 3 = m + 2 + 1 by omega,
      prI_succ n (m + 2) (m + 2) le_rfl, prI_self] <;> ring
  have hP : P n (m + 3) (m + 1 + 1) = (n (m + 2) + 1) * (n (m + 3) + 1) := by
    unfold P; rw [show m + 1 + 1 = m + 2 by omega, show m + 3 + 1 = m + 2 + 1 + 1 by omega,
      prI_succ n (m + 2) (m + 2 + 1) (by omega), prI_succ n (m + 2) (m + 2) le_rfl, prI_self] <;> ring
  have hS : ∑ j ∈ Ico (m + 1 + 1) (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
      n (m + 2) * (n (m + 3) + 1) := by
    rw [show m + 1 + 1 = m + 2 by omega, show Ico (m + 2) (m + 3) = {m + 2} by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega, Finset.sum_singleton, if_pos (by omega)]
    unfold P; rw [show m + 2 + 1 = m + 3 by omega, prI_succ n (m + 3) (m + 3) le_rfl, prI_self] <;> ring
  unfold beta
  rw [hc, hd, hM, hP, hS]; ring

theorem beta0_even : beta n (m + 3) 0 =
    n 0 * Pim n m * (n (m + 1) + 1) * (n (m + 2) + 1) * (n (m + 3) + 2) +
      (n (m + 1) + 1) * (n (m + 2) + 1) * ((n (m + 3) + 1) * S1r n m + S0r n m) +
      n (m + 1) * (n (m + 2) + 1) + n (m + 2) * (n (m + 3) + 1) := by
  have hM : M n (m + 3) 0 = Pim n m * (n (m + 1) + 1) * (n (m + 2) + 1) := by
    unfold M Pim; rw [show (0 : ℕ) + 1 = 1 from rfl, show m + 3 = (m + 2) + 1 by omega,
      prI_succ n 1 (m + 2) (by omega), prI_succ n 1 (m + 1) (by omega)]
  have hsum : (∑ j ∈ Ico 1 (m + 3), n j *
      (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j)) =
      (n (m + 2) + 1) * ((n (m + 1) + 1) * ((n (m + 3) + 1) * S1r n m + S0r n m) + n (m + 1)) +
        n (m + 2) * (n (m + 3) + 1) := by
    have hpar : (m + 3 - 1) % 2 = 0 := by obtain ⟨k, rfl⟩ := hm; omega
    have hf : ∀ j ∈ Ico 1 (m + 3), n j * (if j % 2 = (m + 3 - 1) % 2 then P n (m + 3) (j + 1) else M n (m + 3) j) =
        (n j * (if j % 2 = 0 then n (m + 3) + 1 else 1)) * prI n (j + 1) (m + 3) := by
      intro j hj
      have hj3 : j + 1 ≤ m + 3 := by simp at hj; omega
      rw [hpar]; split_ifs
      · rw [P_eq n _ _ hj3]; ring
      · simp [M]
    rw [Finset.sum_congr rfl hf]
    change WSI n (fun j => n j * (if j % 2 = 0 then n (m + 3) + 1 else 1)) 1 (m + 3) = _
    rw [show m + 3 = (m + 2) + 1 by omega, WSI_succ n _ 1 (m + 2) (by omega), WSI_succ n _ 1 (m + 1) (by omega)]
    have hfe : (fun j => n j * (if j % 2 = 0 then n (m + 3) + 1 else 1)) =
        fun j => (n (m + 3) + 1) * evenW n j + oddW n j := by
      funext j; unfold oddW evenW
      rcases Nat.even_or_odd j with h | h
      · simp [h, Nat.not_odd_iff_even.2 h, Nat.even_iff.1 h]; ring
      · simp [h, Nat.not_even_iff_odd.2 h, Nat.odd_iff.1 h]
    rw [hfe, WSI_add, WSI_smul]
    have h1 : (m + 1) % 2 = 1 := by obtain ⟨k, rfl⟩ := hm; omega
    have h2 : (m + 2) % 2 = 0 := by obtain ⟨k, rfl⟩ := hm; omega
    simp only [h1, h2, S0r, S1r]; simp <;> ring
  have hc0 : c n 0 = 1 := by simp [c, d, Pi, prI_self]
  unfold beta
  rw [show (0 : ℕ) + 1 = 1 from rfl, hsum, hM, hc0]
  simp [d] <;> ring

end even

theorem deltaL1_any (m : ℕ) : delta n (m + 3) (m + 2) = 2 * n (m + 2) * (n (m + 1) + 1) * ((n 0 + 1) * Pim n m) := by
  unfold delta M Pi Pim
  rw [prI_succ n 0 (m + 1) (by omega), prI_zero n (m + 1) (by omega), prI_self]; ring

end EL.Path

namespace EL.S88
open Expr

/-! The pieces of `forms (1 + A) (1 + B) (1 + C) false`, named. -/
def d1F : Expr := (faE + 1) * S0 + faE
def bL1F : Expr := fbE * ((faE + 1) * PpE * (fcE + 2) + fcE * d1F)
def d2F : Expr := S0 + 1
def bL2F : Expr := faE * ((PpE - d2F) * (fbE + 1) * (fcE + 2) + 2 * d2F * (fbE + 1) * (fcE + 1)) + fbE * (fcE + 1)
def b0F : Expr := n0E * PiE * (faE + 1) * (fbE + 1) * (fcE + 2) + (faE + 1) * (fbE + 1) * ((fcE + 1) * S1 + S0) +
  faE * (fbE + 1) + fbE * (fcE + 1)
def XE : Expr := (faE + 1) * (PpE + S0) + faE
def ZE : Expr := (faE + 1) * ZpE
def bLF : Expr := fcE * (fbE + 1) * XE + ZE + fcE
def bmdF : Expr := ZE * fcE * (fbE - 1) + 2 * fbE * fcE * (XE - (faE + 1) * PpE) + fbE * fcE
def zF : Expr := bL1F + w

theorem formsG_false : formsG false =
    [zF * zF - bL1F * (zF + 1) + dL1E, zF * zF - bLF * zF - bmdF, zF - bL2F, w * (zF - bL2F), zF * (zF - bL2F),
      zF - b0F, w * (zF - b0F), zF * (zF - b0F), zF - bLF, w * (zF - bLF), zF * (zF - bLF)] := rfl

end EL.S88
