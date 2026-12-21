/-
  Phase 23: Proposition S150 for open-start paths of two tiers (a middle letter from the level-0 state, then a last
  letter).  By Proposition S60 the piece on tiers a, a + 1 (a ≥ 1) has W ≥ W*(n_{a−1}, n_a, n_{a+1}) ≥ β_0 − 1 ≥
  (n_a + 1)(n_{a+1} + 2) + n_a (n_{a+1} + 1) − 1 (the form at n_{a−1} = 1; `B2O_le`).  With this one bound all
  282 × 77 generator pairs through levels 1 and 2 pass the coefficient test (5,470 nonzero values; kernel checks in
  19 chunks of 15 first letters).  The start rows are not reduced here (the reduction to 12 + 36 extreme rows is for three tiers).
-/
import EnzymeLoadingLean.Short2C

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Path

/-- B = 7 + 5 a_0 + 3 a_1 + 2 a_0 a_1 = (n_0 + 1)(n_1 + 2) + n_0 (n_1 + 1) − 1 -/
def B2O : Poly := [(7, []), (5, [1]), (3, [0, 1]), (2, [1, 1])]

def ok2OP (g0 : Nat) : Bool := (gensOf 2).all (fun g1 => [1, 2].all (fun l => allNonneg (val2G B2O 1 0 g0 g1 l)))

set_option maxRecDepth 100000 in
theorem ok2O_0 : (((gensOf 1).drop 0).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_1 : (((gensOf 1).drop 15).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_2 : (((gensOf 1).drop 30).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_3 : (((gensOf 1).drop 45).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_4 : (((gensOf 1).drop 60).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_5 : (((gensOf 1).drop 75).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_6 : (((gensOf 1).drop 90).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_7 : (((gensOf 1).drop 105).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_8 : (((gensOf 1).drop 120).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_9 : (((gensOf 1).drop 135).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_10 : (((gensOf 1).drop 150).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_11 : (((gensOf 1).drop 165).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_12 : (((gensOf 1).drop 180).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_13 : (((gensOf 1).drop 195).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_14 : (((gensOf 1).drop 210).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_15 : (((gensOf 1).drop 225).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_16 : (((gensOf 1).drop 240).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_17 : (((gensOf 1).drop 255).take 15).all ok2OP = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2O_18 : (((gensOf 1).drop 270).take 15).all ok2OP = true := by decide +kernel

theorem ok2O_all : (gensOf 1).all ok2OP = true := by
  have hlen : (gensOf 1).length ≤ 15 * 19 := by decide +kernel
  have := all_of_chunks ok2OP (gensOf 1) 15 19 (fun j hj => by
    interval_cases j
    exacts [ok2O_0, ok2O_1, ok2O_2, ok2O_3, ok2O_4, ok2O_5, ok2O_6, ok2O_7, ok2O_8, ok2O_9, ok2O_10, ok2O_11, ok2O_12, ok2O_13, ok2O_14, ok2O_15, ok2O_16, ok2O_17, ok2O_18])
  rwa [List.take_of_length_le hlen] at this

/-- **Proposition S150, open-start paths of two tiers** -/
theorem open2 (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW : ((N 0 : ℝ) + 1) * (N 1 + 2) + N 0 * (N 1 + 1) - 1 ≤ W) (w : ℕ → ℕ) (hv : Valid false 2 w)
    (hc : Connected false 2 w) : 0 ≤ val false 2 N W w := by
  have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have h1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  refine piece2 false B2O (fun g0 hg0 g1 hg1 l hl => ?_) N hN W _ hW (fun w => ?_) (by nlinarith) (by nlinarith) w hv hc
  · exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok2O_all g0 hg0) g1 hg1) l hl
  · simp [B2O, Poly.eval, monoEval, ptA]; ring

/-- the bound of an open two-tier piece from the threshold of the path extended by one tier in front -/
theorem B2O_le (m : ℕ → ℝ) (hm : ∀ u, 1 ≤ m u) (W : ℝ) (hW : WstarT m 3 ≤ W) :
    (m 1 + 1) * (m 2 + 2) + m 1 * (m 2 + 1) - 1 ≤ W := by
  have hb := beta3_le m hm W hW
  rw [beta3_0] at hb
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have : 0 ≤ (m 0 - 1) * ((m 1 + 1) * (m 2 + 2)) := by
    have : 0 ≤ m 0 - 1 := by linarith
    positivity
  nlinarith

end EL.Short
