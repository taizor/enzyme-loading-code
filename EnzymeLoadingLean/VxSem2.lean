/-
  Phase 12 (vertex classes, semantics 2): the constraints of the regions U and D are nonnegative on the actual path.

  `RgR` is the real counterpart of `Rg`; `Rg.ev` evaluates the fields.  On the path values
  (a, b, c, n₀, Π_{1..m}, S₀, S₁, z) = (n_{m+1}, n_{m+2}, n_{m+3}, n₀, Pim, S0r, S1r, W + 1) the forms of the cut are the
  forms of Theorem 25 (`cutR_forms`), so W ≥ W* makes every entry of `cutG` nonnegative (`cutG_nonneg`).
  Region D: the field values at the stop-tier valuation are the same path values (`VxSem1`), and the rule form of τ
  and the extra last form (slice τ = 1) give the remaining constraints (`gD_nonneg`).
-/
import EnzymeLoadingLean.VxSem1

namespace EL.Vx
open EL EL.Path EL.Chain Finset

structure RgR where
  a : ℝ
  b : ℝ
  c : ℝ
  n0 : ℝ
  Pi : ℝ
  S0 : ℝ
  S1 : ℝ
  z : ℝ

def RgR.Pp (q : RgR) : ℝ := (q.n0 + 1) * q.Pi
def RgR.Xp (q : RgR) : ℝ := q.Pp + q.S0
def RgR.Zp (q : RgR) : ℝ := q.n0 * q.Pi + q.S1
def RgR.d1 (q : RgR) (todd : Bool) : ℝ := (q.a + 1) * q.S0 + (if todd then 1 else q.a)
def RgR.bL1 (q : RgR) (todd : Bool) : ℝ := q.b * ((q.a + 1) * q.Pp * (q.c + 2) + q.c * q.d1 todd)
def RgR.dL1 (q : RgR) : ℝ := 2 * q.b * (q.a + 1) * q.Pp
def RgR.d2 (q : RgR) (todd : Bool) : ℝ := q.S0 + (if todd then 0 else 1)
def RgR.bL2 (q : RgR) (todd : Bool) : ℝ :=
  q.a * ((q.Pp - q.d2 todd) * (q.b + 1) * (q.c + 2) + 2 * q.d2 todd * (q.b + 1) * (q.c + 1)) + q.b * (q.c + 1)
def RgR.Spar (q : RgR) (todd : Bool) : ℝ := if todd then q.S0 else q.S1
def RgR.Soth (q : RgR) (todd : Bool) : ℝ := if todd then q.S1 else q.S0
def RgR.b0 (q : RgR) (todd : Bool) : ℝ :=
  q.n0 * q.Pi * (q.a + 1) * (q.b + 1) * (q.c + 2) + (q.a + 1) * (q.b + 1) * ((q.c + 1) * q.Spar todd + q.Soth todd)
    + q.a * (q.b + 1) + q.b * (q.c + 1)
def RgR.e (q : RgR) : ℝ := (q.b + 1) * (q.a + 1) * q.S0 + q.b
def RgR.XL (q : RgR) : ℝ := (q.a + 1) * q.Xp + q.a
def RgR.ZL (q : RgR) : ℝ := (q.a + 1) * q.Zp
def RgR.bL (q : RgR) (todd : Bool) : ℝ :=
  if todd then (q.c + 1) * (q.b + 1) * ((q.a + 1) * q.Zp + q.a) + q.c * (2 * q.e + 1)
  else q.c * (q.b + 1) * q.XL + q.ZL + q.c
def RgR.bmd (q : RgR) (todd : Bool) : ℝ :=
  if todd then q.bL todd - (q.b + 1) * ((q.a + 1) * q.Zp + q.a)
  else q.ZL * q.c * (q.b - 1) + 2 * q.b * q.c * (q.XL - (q.a + 1) * q.Pp) + q.b * q.c

def Rg.ev (q : Rg) (x : ℕ → ℝ) : RgR :=
  ⟨q.a.eval x, q.b.eval x, q.c.eval x, q.n0.eval x, q.Pi.eval x, q.S0.eval x, q.S1.eval x, q.z.eval x⟩

section ev
variable (q : Rg) (x : ℕ → ℝ) (todd : Bool)

theorem ev_Pp : q.Pp.eval x = (q.ev x).Pp := by simp [Rg.Pp, RgR.Pp, Rg.ev]
theorem ev_Xp : q.Xp.eval x = (q.ev x).Xp := by simp [Rg.Xp, RgR.Xp, Rg.ev, ev_Pp]
theorem ev_Zp : q.Zp.eval x = (q.ev x).Zp := by simp [Rg.Zp, RgR.Zp, Rg.ev]
theorem ev_d1 : (q.d1 todd).eval x = (q.ev x).d1 todd := by cases todd <;> simp [Rg.d1, RgR.d1, Rg.ev]
theorem ev_bL1 : (q.bL1 todd).eval x = (q.ev x).bL1 todd := by
  simp only [Rg.bL1, RgR.bL1, Expr.eval_add', Expr.eval_mul', ev_Pp, ev_d1]; simp [Rg.ev]
theorem ev_dL1 : q.dL1.eval x = (q.ev x).dL1 := by simp [Rg.dL1, RgR.dL1, ev_Pp, Rg.ev]
theorem ev_d2 : (q.d2 todd).eval x = (q.ev x).d2 todd := by cases todd <;> simp [Rg.d2, RgR.d2, Rg.ev]
theorem ev_bL2 : (q.bL2 todd).eval x = (q.ev x).bL2 todd := by
  simp only [Rg.bL2, RgR.bL2, Expr.eval_add', Expr.eval_mul', Expr.eval_sub', ev_Pp, ev_d2]; simp [Rg.ev]
theorem ev_b0 : (q.b0 todd).eval x = (q.ev x).b0 todd := by
  cases todd <;> simp [Rg.b0, RgR.b0, Rg.Spar, RgR.Spar, Rg.Soth, RgR.Soth, Rg.ev]
theorem ev_bL : (q.bL todd).eval x = (q.ev x).bL todd := by
  cases todd <;> simp [Rg.bL, RgR.bL, Rg.e, RgR.e, Rg.XL, RgR.XL, Rg.ZL, RgR.ZL, ev_Xp, ev_Zp, Rg.ev]
theorem ev_bmd : (q.bmd todd).eval x = (q.ev x).bmd todd := by
  cases todd
  · simp [Rg.bmd, RgR.bmd, Rg.XL, RgR.XL, Rg.ZL, RgR.ZL, ev_Xp, ev_Zp, ev_Pp, Rg.ev]
  · simp only [Rg.bmd, RgR.bmd, if_true, Expr.eval_sub', Expr.eval_mul', Expr.eval_add', ev_bL, ev_Zp]; simp [Rg.ev]

end ev

/-! ### the path values -/

/-- the cut values of the path -/
def pathR (n : ℕ → ℝ) (m : ℕ) (W : ℝ) : RgR :=
  ⟨n (m + 1), n (m + 2), n (m + 3), n 0, Pim n m, S0r n m, S1r n m, W + 1⟩

theorem S01_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) : 0 ≤ S0r n m ∧ 0 ≤ S1r n m := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  exact ⟨WSI_nonneg n h0 _ (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) _ _,
    WSI_nonneg n h0 _ (fun j => by unfold evenW; split_ifs <;> simp [h0 j]) _ _⟩

/-- the forms of the cut are the forms of Theorem 25 -/
theorem cutR_forms (n : ℕ → ℝ) (m : ℕ) (W : ℝ) :
    (pathR n m W).bL1 (decide (Odd m)) = beta n (m + 3) (m + 2) ∧ (pathR n m W).dL1 = delta n (m + 3) (m + 2) ∧
      (pathR n m W).bL2 (decide (Odd m)) = beta n (m + 3) (m + 1) ∧ (pathR n m W).b0 (decide (Odd m)) = beta n (m + 3) 0 ∧
      (if Odd m then (pathR n m W).bL (decide (Odd m)) = betaLast n (m + 3) ∧
          (pathR n m W).bmd (decide (Odd m)) = betaLast n (m + 3) - deltaLast n (m + 3)
       else (pathR n m W).bL (decide (Odd m)) = betaMain n (m + 3) ∧
          (pathR n m W).bmd (decide (Odd m)) = betaMain n (m + 3) - deltaMain n (m + 3)) := by
  have edL1 : (pathR n m W).dL1 = delta n (m + 3) (m + 2) := by
    rw [deltaL1_any n m]; simp only [RgR.dL1, RgR.Pp, pathR] <;> ring
  rcases Nat.even_or_odd m with hm | hm
  · have ht : decide (Odd m) = false := by simp [Nat.not_odd_iff_even.2 hm]
    rw [ht, if_neg (Nat.not_odd_iff_even.2 hm)]
    refine ⟨?_, edL1, ?_, ?_, ?_, ?_⟩
    · rw [betaL1_even m hm]; simp only [RgR.bL1, RgR.Pp, RgR.d1, pathR, Bool.false_eq_true, ite_false] <;> ring
    · rw [betaL2_even m hm]; simp only [RgR.bL2, RgR.Pp, RgR.d2, pathR, Bool.false_eq_true, ite_false] <;> ring
    · rw [beta0_even m hm]; simp only [RgR.b0, RgR.Spar, RgR.Soth, pathR, Bool.false_eq_true, ite_false] <;> ring
    · rw [betaMain_eq m hm]
      simp only [RgR.bL, RgR.XL, RgR.ZL, RgR.Xp, RgR.Zp, RgR.Pp, pathR, Bool.false_eq_true, ite_false] <;> ring
    · rw [betaMain_sub_deltaMain m hm]
      simp only [RgR.bmd, RgR.XL, RgR.ZL, RgR.Xp, RgR.Zp, RgR.Pp, pathR, Bool.false_eq_true, ite_false] <;> ring
  · have ht : decide (Odd m) = true := by simp [hm]
    rw [ht, if_pos hm]
    refine ⟨?_, edL1, ?_, ?_, ?_, ?_⟩
    · rw [betaL1_eq m hm]; simp only [RgR.bL1, RgR.Pp, RgR.d1, pathR, ite_true] <;> ring
    · rw [betaL2_eq m hm]; simp only [RgR.bL2, RgR.Pp, RgR.d2, pathR, ite_true] <;> ring
    · rw [beta0_eq m hm]; simp only [RgR.b0, RgR.Spar, RgR.Soth, pathR, ite_true] <;> ring
    · rw [betaLast_eq m hm]; simp only [RgR.bL, RgR.e, RgR.Zp, pathR, ite_true] <;> ring
    · rw [betaLast_eq m hm, deltaLast_eq m hm]; simp only [RgR.bmd, RgR.bL, RgR.e, RgR.Zp, pathR, ite_true] <;> ring

/-- W ≥ W*: the Q forms and z ≥ β for β_{L-1}, β_{L-2}, β_0 and the last form -/
theorem cutR_bounds (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    0 ≤ (W + 1) * (W + 1) - (pathR n m W).bL1 (decide (Odd m)) * (W + 1 + 1) + (pathR n m W).dL1 ∧
      0 ≤ (W + 1) * (W + 1) - (pathR n m W).bL (decide (Odd m)) * (W + 1) - (pathR n m W).bmd (decide (Odd m)) ∧
      (pathR n m W).bL1 (decide (Odd m)) ≤ W + 1 ∧ (pathR n m W).bL2 (decide (Odd m)) ≤ W + 1 ∧
      (pathR n m W).b0 (decide (Odd m)) ≤ W + 1 ∧ (pathR n m W).bL (decide (Odd m)) ≤ W + 1 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := cutR_forms n m W
  unfold WstarT at hW
  rw [show m + 4 - 1 = m + 3 by omega] at hW
  rcases Nat.even_or_odd m with hm | hm
  · have h1 : ¬ Odd (m + 4) := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, rfl⟩ := hm; exact ⟨k + 2, by ring⟩
    rw [if_neg h1] at hW
    rw [if_neg (Nat.not_odd_iff_even.2 hm)] at e5
    obtain ⟨hi, hzL, hQL, -, -⟩ := wstar_bounds_even n m hn hm W hW
    obtain ⟨hz1, hQ1⟩ := hi (m + 2) (by omega)
    obtain ⟨hz2, -⟩ := hi (m + 1) (by omega)
    obtain ⟨hz0, -⟩ := hi 0 (by omega)
    unfold Q at hQ1 hQL
    rw [e1, e2, e3, e4, e5.1, e5.2]
    refine ⟨by nlinarith, by nlinarith, hz1, hz2, hz0, hzL⟩
  · have h1 : Odd (m + 4) := by obtain ⟨k, rfl⟩ := hm; exact ⟨k + 2, by ring⟩
    rw [if_pos h1] at hW
    rw [if_pos hm] at e5
    obtain ⟨hi, hzL, hQL⟩ := wstar_bounds n m hn W hW
    obtain ⟨hz1, hQ1⟩ := hi (m + 2) (by omega)
    obtain ⟨hz2, -⟩ := hi (m + 1) (by omega)
    obtain ⟨hz0, -⟩ := hi 0 (by omega)
    unfold Q at hQ1 hQL
    rw [e1, e2, e3, e4, e5.1, e5.2]
    refine ⟨by nlinarith, by nlinarith, hz1, hz2, hz0, hzL⟩

/-- **the cut constraints are nonnegative** at any point whose field values are the path values -/
theorem cutG_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (q : Rg) (x : ℕ → ℝ) (hq : q.ev x = pathR n m W) : ∀ g ∈ q.cutG (decide (Odd m)), 0 ≤ g.eval x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cutR_bounds n hn m W hW
  have hz0 : 0 ≤ W + 1 := by
    have e1 := (cutR_forms n m W).1
    have := delta_nonneg n (m + 3) hn (m + 2)
    have := delta_le_beta n (m + 3) hn (m + 2) (by omega)
    rw [e1] at h3; linarith
  have ez : q.z.eval x = W + 1 := by have := congrArg RgR.z hq; simpa [Rg.ev, pathR] using this
  intro g hg
  simp only [Rg.cutG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, ev_bL1, ev_dL1, ev_bL,
      ev_bmd, ev_bL2, ev_b0, hq, ez]
  · linarith
  · linarith
  · linarith
  · exact mul_nonneg hz0 (by linarith)
  · linarith
  · exact mul_nonneg hz0 (by linarith)
  · linarith
  · exact mul_nonneg hz0 (by linarith)
  · linarith
  · exact mul_nonneg hz0 (by linarith)

end EL.Vx

/-! ### valuations and the constraints of the regions -/

namespace EL.Vx
open EL EL.Path EL.Chain Finset

theorem internal_bounds (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ i < m + 3, beta n (m + 3) i ≤ W + 1 ∧ 0 ≤ Q (beta n (m + 3) i) (delta n (m + 3) i) W := by
  unfold WstarT at hW
  rw [show m + 4 - 1 = m + 3 by omega] at hW
  rcases Nat.even_or_odd m with hm | hm
  · have h1 : ¬ Odd (m + 4) := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, rfl⟩ := hm; exact ⟨k + 2, by ring⟩
    rw [if_neg h1] at hW
    exact (wstar_bounds_even n m hn hm W hW).1
  · have h1 : Odd (m + 4) := by obtain ⟨k, rfl⟩ := hm; exact ⟨k + 2, by ring⟩
    rw [if_pos h1] at hW
    exact (wstar_bounds n m hn W hW).1

theorem z_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : 0 ≤ W + 1 := by
  have h := (internal_bounds n hn m W hW 0 (by omega)).1
  have := delta_nonneg n (m + 3) hn 0
  have := delta_le_beta n (m + 3) hn 0 (by omega)
  linarith

/-- the valuation of region U -/
def xU (n : ℕ → ℝ) (m : ℕ) (W : ℝ) : ℕ → ℝ
  | 0 => n (m + 1) - 1
  | 1 => n (m + 2) - 1
  | 2 => n (m + 3) - 1
  | 3 => n 0 - 1
  | 4 => S0r n m
  | 5 => S1r n m
  | 6 => W + 1
  | _ => 0

theorem xU_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    ∀ i, 0 ≤ xU n m W i := by
  obtain ⟨h4, h5⟩ := S01_nonneg n hn m
  have h6 := z_nonneg n hn m W hW
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [xU] <;> linarith [hn (m + 1), hn (m + 2), hn (m + 3), hn 0]

theorem rgU_ev (n : ℕ → ℝ) (m : ℕ) (W : ℝ) : rgU.ev (xU n m W) = pathR n m W := by
  simp only [Rg.ev, rgU, pathR, Expr.eval_add', Expr.eval_var, Expr.eval_ofNat, Nat.cast_one, xU, Pim_eq]
  simp only [RgR.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [xU]

/-- the valuation of region D (stop tier τ, slice sl) -/
def xD (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (τ sl : ℕ) : ℕ → ℝ
  | 0 => n (m + 1) - 1
  | 1 => n (m + 2) - 1
  | 2 => n (m + 3) - 1
  | 3 => n 0 - 1
  | 4 => R0 n τ - (if sl = 3 then 2 else 0)
  | 5 => R1 n τ - (if sl = 3 then 1 else 0)
  | 6 => n τ - 1
  | 7 => E1 n τ m - (if sl = 1 ∨ sl = 3 then 1 else 0)
  | 8 => E2 n τ m
  | 9 => W + 1
  | _ => 0

/-- the slices: sl = 0 any 1 ≤ τ ≤ m; sl = 1: τ = 1 < m; sl = 3: τ ≥ 3 odd, τ < m -/
def SliceOK (τ m sl : ℕ) : Prop :=
  1 ≤ τ ∧ τ ≤ m ∧ (sl = 0 ∨ (sl = 1 ∧ τ = 1 ∧ τ < m) ∨ (sl = 3 ∧ 3 ≤ τ ∧ Odd τ ∧ τ < m))

theorem R0_ge_two (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (τ : ℕ) (h : 3 ≤ τ) : 2 ≤ R0 n τ ∧ 1 ≤ R1 n τ := by
  have h0 : ∀ u, 0 ≤ n u := fun u => by linarith [hn u]
  unfold R0 R1
  rw [WSI_split n _ 1 3 τ (by omega) h, WSI_split n (evenW n) 1 3 τ (by omega) h]
  have e1 : WSI n (oddW n) 1 3 = n 1 * (n 2 + 1) := by
    rw [WSI_bot n _ 1 3 (by omega), WSI_bot n _ 2 3 (by omega), WSI_empty]
    simp [oddW, prI_succ, prI_self, show Odd 1 by decide, show ¬ Odd 2 by decide]
  have e2 : WSI n (evenW n) 1 3 = n 2 := by
    rw [WSI_bot n _ 1 3 (by omega), WSI_bot n _ 2 3 (by omega), WSI_empty]
    simp [evenW, prI_self, show ¬ Even 1 by decide, show Even 2 by decide]
  have hp := prI_ge_one n h0 3 τ
  have w1 := WSI_nonneg n h0 (oddW n) (fun j => by unfold oddW; split_ifs <;> simp [h0 j]) 3 τ
  have w2 := WSI_nonneg n h0 (evenW n) (fun j => by unfold evenW; split_ifs <;> simp [h0 j]) 3 τ
  rw [e1, e2]
  have := hn 1; have := hn 2
  have h3 : 2 ≤ n 1 * (n 2 + 1) := by nlinarith
  have h4 : 2 * 1 ≤ n 1 * (n 2 + 1) * prI n 3 τ := mul_le_mul h3 hp (by norm_num) (by linarith)
  have h5 : 1 * 1 ≤ n 2 * prI n 3 τ := mul_le_mul (hn 2) hp (by norm_num) (by linarith)
  constructor <;> linarith

theorem xD_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ sl : ℕ)
    (hs : SliceOK τ m sl) : ∀ i, 0 ≤ xD n m W τ sl i := by
  obtain ⟨h1, h2, hs⟩ := hs
  obtain ⟨r0, r1⟩ := R_nonneg n hn τ
  obtain ⟨e1, e2⟩ := E_nonneg n hn τ m
  have hz := z_nonneg n hn m W hW
  have hE1 : sl = 1 ∨ sl = 3 → 1 ≤ E1 n τ m := by
    intro h; rcases hs with rfl | ⟨rfl, -, h3⟩ | ⟨rfl, -, -, h3⟩
    · simp at h
    · exact E1_ge_one n hn τ m h3
    · exact E1_ge_one n hn τ m h3
  have hR : sl = 3 → 2 ≤ R0 n τ ∧ 1 ≤ R1 n τ := by
    intro h; rcases hs with rfl | ⟨rfl, -, -⟩ | ⟨-, h3, -, -⟩
    · simp at h
    · simp at h
    · exact R0_ge_two n hn τ h3
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · simp [xD]; linarith [hn (m + 1)]
  · simp [xD]; linarith [hn (m + 2)]
  · simp [xD]; linarith [hn (m + 3)]
  · simp [xD]; linarith [hn 0]
  · simp only [xD]; split_ifs with h
    · linarith [(hR h).1]
    · linarith
  · simp only [xD]; split_ifs with h
    · linarith [(hR h).2]
    · linarith
  · simp [xD]; linarith [hn τ]
  · simp only [xD]; split_ifs with h
    · linarith [hE1 h]
    · linarith
  · simpa [xD] using e2
  · simpa [xD] using hz
  · simp [xD]

/-- the field values of the stop-tier region -/
theorem rdOf_ev (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (τ sl : ℕ) (hs : SliceOK τ m sl) :
    (rdOf sl).R0.eval (xD n m W τ sl) = R0 n τ ∧ (rdOf sl).R1.eval (xD n m W τ sl) = R1 n τ ∧
      (rdOf sl).E1.eval (xD n m W τ sl) = E1 n τ m ∧ (rdOf sl).E2.eval (xD n m W τ sl) = E2 n τ m := by
  obtain ⟨-, -, hs⟩ := hs
  rcases hs with rfl | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩
  · simp [rdOf, xD]
  · simp [rdOf, xD, R0, R1, WSI_empty]
  · simp [rdOf, xD]

theorem rgD_ev (n : ℕ → ℝ) (m : ℕ) (W : ℝ) (τ sl : ℕ) (hs : SliceOK τ m sl) :
    (rgD (rdOf sl) (decide (Odd m)) (decide (Odd τ))).ev (xD n m W τ sl) = pathR n m W := by
  obtain ⟨eR0, eR1, eE1, eE2⟩ := rdOf_ev n m W τ sl hs
  obtain ⟨h1, h2, -⟩ := hs
  have eNu : nuD.eval (xD n m W τ sl) = n τ := by simp [nuD, xD]
  have eN0 : n0D.eval (xD n m W τ sl) = n 0 := by simp [n0D, xD]
  have hP := Pim_tau n τ m h1 h2
  have hS0 := S0r_tau n τ m h1 h2
  have hS1 := S1r_tau n τ m h1 h2
  have hPp := Ppre_eq n τ h1
  have hL := Lam_eq n τ m h2
  simp only [Rg.ev, rgD, pathR, RgR.mk.injEq]
  refine ⟨by simp [xD], by simp [xD], by simp [xD], eN0, ?_, ?_, ?_, by simp [xD]⟩
  · simp only [RD.Pi, RD.Ppre, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eR0, eR1, eE1,
      eE2, eNu, hP, hPp, hL]
  · simp only [RD.S0, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eR0, eE1, eE2, eNu, hS0, hL]
    by_cases ht : Odd τ <;> by_cases hm : Odd m <;> simp [ht, hm, eNu, eE1, eE2, eR0, hL]
  · simp only [RD.S1, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eR1, eE1, eE2, eNu, hS1, hL]
    by_cases ht : Odd τ <;> by_cases hm : Odd m <;> simp [ht, hm, eNu, eE1, eE2, eR1, hL]

/-- **the constraints of region D** are nonnegative at the stop-tier valuation -/
theorem gD_nonneg (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (τ sl : ℕ)
    (hs : SliceOK τ m sl) (hx : sl = 1 → Even m) :
    ∀ g ∈ gD sl (decide (Odd m)) (decide (Odd τ)), 0 ≤ g.eval (xD n m W τ sl) := by
  have hev := rgD_ev n m W τ sl hs
  obtain ⟨eR0, eR1, eE1, eE2⟩ := rdOf_ev n m W τ sl hs
  have hs' := hs
  obtain ⟨h1, h2, hsl⟩ := hs'
  set x := xD n m W τ sl
  set r := rdOf sl
  set q := rgD r (decide (Odd m)) (decide (Odd τ))
  have eNu : nuD.eval x = n τ := by simp [x, nuD, xD]
  have eN0 : n0D.eval x = n 0 := by simp [x, n0D, xD]
  have ea : q.a.eval x = n (m + 1) := by simp [q, rgD, x, xD]
  have eb : q.b.eval x = n (m + 2) := by simp [q, rgD, x, xD]
  have ec : q.c.eval x = n (m + 3) := by simp [q, rgD, x, xD]
  have en0 : q.n0.eval x = n 0 := by simp [q, rgD, eN0]
  have ez : q.z.eval x = W + 1 := by simp [q, rgD, x, xD]
  have hz := z_nonneg n hn m W hW
  have ebt : (r.bt q (decide (Odd τ))).eval x = beta n (m + 3) τ := by
    rw [beta_tau n τ m h1 h2]
    simp only [RD.bt, RD.dt, RD.Pim1, RD.Ppre, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_sub', Expr.eval_ofNat,
      Nat.cast_one, Nat.cast_ofNat, eR0, eR1, eE1, eE2, eNu, eN0, ea, eb, ec, Ppre_eq n τ h1, Lam_eq n τ m h2]
    by_cases ht : Odd τ <;> simp [ht] <;> ring
  have edt : (r.dlt q).eval x = delta n (m + 3) τ := by
    rw [delta_tau n τ m h1 h2]
    simp only [RD.dlt, RD.Pim1, RD.Ppre, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_sub', Expr.eval_ofNat,
      Nat.cast_one, Nat.cast_ofNat, eR0, eR1, eE1, eE2, eNu, eN0, ea, eb, Ppre_eq n τ h1, Lam_eq n τ m h2]
  obtain ⟨hzt, hQt⟩ := internal_bounds n hn m W hW τ (by omega)
  unfold Q at hQt
  intro g hg
  simp only [gD, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact cutG_nonneg n hn m W hW q x hev g hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, ez, ebt, edt]
    · nlinarith
    · linarith
    · exact mul_nonneg hz (by linarith)
  · split_ifs at hg with h
    · subst h
      obtain ⟨rfl, -⟩ : τ = 1 ∧ 1 < m := by
        rcases hsl with h | ⟨-, h3, h4⟩ | ⟨h, -⟩ <;> first | omega | exact ⟨h3, by omega⟩
      have hme := hx rfl
      have hm2 : 2 ≤ m := by
        rcases hsl with h | ⟨-, -, h4⟩ | ⟨h, -⟩ <;> first | omega | (obtain ⟨k, rfl⟩ := hme; omega)
      have ebx : (r.bx q).eval x = betaExtra n (m + 3) := by
        rw [betaExtra_tau1 n m hme hm2]
        simp only [RD.bx, RD.e2x, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, Nat.cast_ofNat,
          eE1, eE2, eNu, en0, ea, eb, ec, Lam_eq n 1 m (by omega)]
      have edx : (r.dx q).eval x = deltaExtra n (m + 3) := by
        rw [deltaExtra_tau1 n m hme hm2]
        simp only [RD.dx, RD.Lam, Expr.eval_add', Expr.eval_mul', Expr.eval_ofNat, Nat.cast_one, eE1, eE2, eNu, en0, ea,
          eb, Lam_eq n 1 m (by omega)]
      have hW' := hW
      unfold WstarT at hW'
      rw [show m + 4 - 1 = m + 3 by omega] at hW'
      have hno : ¬ Odd (m + 4) := by
        rw [Nat.not_odd_iff_even]; obtain ⟨k, rfl⟩ := hme; exact ⟨k + 2, by ring⟩
      rw [if_neg hno] at hW'
      obtain ⟨-, -, -, hzx, hQx⟩ := wstar_bounds_even n m hn hme W hW'
      unfold Q at hQx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        simp only [Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_ofNat, Nat.cast_one, ez, ebx, edx]
      · nlinarith
      · linarith
      · exact mul_nonneg hz (by linarith)
    · simp at hg

end EL.Vx
