/-
  Phase 24: Proposition S150 for closed paths of three tiers, by the Kronecker test.

  The bounds are the three forms of the path: B_0 = β_0 − 1 (all but 372 generator triples), then β_1 − 1 and
  β_L − 1; the last 10 triples pass as value − Q_i with Q_i ≥ 0 above W* (the forms μQ of the paper, μ = 1).
  Each triple is one evaluation at the Kronecker point (S = 10, w = 64); the start row and the row after the middle
  letter are shared, so a triple costs nine products of big integers.
-/
import EnzymeLoadingLean.Short3F

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron EL.Path

/-- β_0 − 1, β_1 − 1, β_L − 1 of the path (n_0, n_1, n_2) in a_t = n_t − 1 -/
def B0 : Poly := [(7, []), (6, [1]), (5, [0, 1]), (3, [1, 1]), (3, [0, 0, 1]), (2, [1, 0, 1]), (2, [0, 1, 1]), (1, [1, 1, 1])]
def B1 : Poly := [(6, []), (3, [1]), (7, [0, 1]), (3, [1, 1]), (3, [0, 0, 1]), (1, [1, 0, 1]), (3, [0, 1, 1]), (1, [1, 1, 1])]
def BL : Poly := [(6, []), (4, [1]), (4, [0, 1]), (2, [1, 1]), (5, [0, 0, 1]), (2, [1, 0, 1]), (3, [0, 1, 1]), (1, [1, 1, 1])]

theorem B0_eval (n : ℕ → ℝ) : Poly.eval (fun i => n i - 1) B0 = beta n 2 0 - 1 := by
  simp [B0, Poly.eval, monoEval, beta3_0]; ring
theorem B1_eval (n : ℕ → ℝ) : Poly.eval (fun i => n i - 1) B1 = beta n 2 1 - 1 := by
  simp [B1, Poly.eval, monoEval, beta3_1]; ring
theorem BL_eval (n : ℕ → ℝ) : Poly.eval (fun i => n i - 1) BL = betaLast n 2 - 1 := by
  simp [BL, Poly.eval, monoEval, betaL3]; ring

/-- a polynomial in (n_0, n_1, n_2, W), terms (c, [e_0, e_1, e_2, e_W]), as a sum of products of tier factors -/
def gpoly (q : List (Int × List Nat)) : KE := sumKE (q.map (fun t =>
  KE.mul (KE.mul (KE.fac 0 [(t.1, [t.2.getD 0 0, t.2.getD 3 0])]) (KE.fac 1 [(1, [t.2.getD 1 0])]))
    (KE.fac 2 [(1, [t.2.getD 2 0])])))

/-- Q_i = (W + 1)^2 − β_i (W + 2) + δ_i for the forms 0, 1, L -/
def Q0 : List (Int × List Nat) := [(-1, [1, 1, 1, 1]), (-2, [1, 1, 1, 0]), (-2, [1, 1, 0, 1]), (-2, [1, 1, 0, 0]),
  (-1, [1, 0, 1, 1]), (-2, [1, 0, 1, 0]), (-2, [1, 0, 0, 1]), (-2, [1, 0, 0, 0]), (-1, [0, 1, 1, 1]), (-2, [0, 1, 1, 0]),
  (-1, [0, 1, 0, 1]), (-1, [0, 1, 0, 0]), (1, [0, 0, 0, 2]), (2, [0, 0, 0, 1]), (1, [0, 0, 0, 0])]
def Q1 : List (Int × List Nat) := [(-1, [1, 1, 1, 1]), (-2, [1, 1, 1, 0]), (-2, [1, 1, 0, 1]), (-2, [1, 1, 0, 0]),
  (-2, [0, 1, 1, 1]), (-4, [0, 1, 1, 0]), (-2, [0, 1, 0, 1]), (-2, [0, 1, 0, 0]), (1, [0, 0, 0, 2]), (2, [0, 0, 0, 1]),
  (1, [0, 0, 0, 0])]
def QL : List (Int × List Nat) := [(-1, [1, 1, 1, 1]), (-2, [1, 1, 1, 0]), (-1, [1, 1, 0, 1]), (-1, [1, 1, 0, 0]),
  (-1, [1, 0, 1, 1]), (-2, [1, 0, 1, 0]), (-1, [1, 0, 0, 1]), (-1, [1, 0, 0, 0]), (-2, [0, 1, 1, 1]), (-4, [0, 1, 1, 0]),
  (-1, [0, 0, 1, 1]), (-2, [0, 0, 1, 0]), (1, [0, 0, 0, 2]), (2, [0, 0, 0, 1]), (1, [0, 0, 0, 0])]

theorem Q0_eval (n : ℕ → ℝ) (W : ℝ) :
    evR (fun t => xs (n (t % 3)) W) (gpoly Q0) = Q (beta n 2 0) (delta n 2 0) W := by
  simp [gpoly, Q0, evR_sumKE, evR, Poly.eval, monoEval, xs, beta3_0, delta3_0, Q]; ring
theorem Q1_eval (n : ℕ → ℝ) (W : ℝ) :
    evR (fun t => xs (n (t % 3)) W) (gpoly Q1) = Q (beta n 2 1) (delta n 2 1) W := by
  simp [gpoly, Q1, evR_sumKE, evR, Poly.eval, monoEval, xs, beta3_1, delta3_1, Q]; ring
theorem QL_eval (n : ℕ → ℝ) (W : ℝ) :
    evR (fun t => xs (n (t % 3)) W) (gpoly QL) = Q (betaLast n 2) (deltaLast n 2) W := by
  simp [gpoly, QL, evR_sumKE, evR, Poly.eval, monoEval, xs, betaL3, deltaL3, Q]; ring

def withQ (e : KE) (q : List (Int × List Nat)) : KE := KE.add e (KE.mul (KE.fac 0 [(-1, [])]) (gpoly q))

def tr3 (t0 st g0 g1 g2 l1 l2 : Nat) : KE := tree3 (sL t0 st g0 l1) (mC g1 l1 l2) (rL g2 l2)

/-- the test of a closed triple: one of the three bounds, or value − Q_i with B_0 -/
def ok3C (g0 g1 g2 l1 l2 : Nat) : Bool :=
  kronOK 10 64 (evZ (ptK (WXof B0)) (tr3 0 1 g0 g1 g2 l1 l2)) ||
  kronOK 10 64 (evZ (ptK (WXof B1)) (tr3 0 1 g0 g1 g2 l1 l2)) ||
  kronOK 10 64 (evZ (ptK (WXof BL)) (tr3 0 1 g0 g1 g2 l1 l2)) ||
  [Q0, Q1, QL].any (fun q => kronOK 10 64 (evZ (ptK (WXof B0)) (withQ (tr3 0 1 g0 g1 g2 l1 l2) q)))

def shiftG (t : Nat) (s : Int) : List Nat := (gensOf t).filter (fun g => shOf (letterOf t g) == s)

/-- all triples with the first letter g0 through levels l₁, l₂ (B_0 with shared rows, the others when it fails) -/
def rowC (g0 l1 l2 : Nat) : Bool :=
  let WX := WXof B0
  let sZ := (sL 0 1 g0 l1).map (evalZ (ptK WX 0))
  (shiftG 1 ((l2 : Int) - l1)).all (fun g1 =>
    let vZ := (mC g1 l1 l2).map (fun mj => (List.zipWith (· * ·) sZ (mj.map (evalZ (ptK WX 1)))).sum)
    (shiftG 2 (3 - (l2 : Int))).all (fun g2 =>
      kronOK 10 64 (List.zipWith (· * ·) vZ ((rL g2 l2).map (evalZ (ptK WX 2)))).sum || ok3C g0 g1 g2 l1 l2))

theorem rowC_sound (g0 l1 l2 : Nat) (h : rowC g0 l1 l2 = true) :
    ∀ g1 ∈ shiftG 1 ((l2 : Int) - l1), ∀ g2 ∈ shiftG 2 (3 - (l2 : Int)), ok3C g0 g1 g2 l1 l2 = true := by
  intro g1 hg1 g2 hg2
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h g1 hg1) g2 hg2
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · simp only [ok3C, Bool.or_eq_true]; left; left; left
    rw [tr3, evZ_tree3]; exact h2
  · exact h2

/-! ## the entry bounds -/

/-- the entries of the generators: degree ≤ 3 and Σ|c| y^e ≤ 1024, 34000, 32000 for the three bounds -/
theorem entB0 : entOK 0 (yB B0) 1024 = true ∧ entOK 1 (yB B0) 34000 = true ∧ entOK 2 (yB B0) 32000 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem entB1 : entOK 0 (yB B1) 1024 = true ∧ entOK 1 (yB B1) 34000 = true ∧ entOK 2 (yB B1) 32000 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem entBL : entOK 0 (yB BL) 1024 = true ∧ entOK 1 (yB BL) 34000 = true ∧ entOK 2 (yB BL) 32000 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem linB0 : linB B0 = true := by decide
theorem linB1 : linB B1 = true := by decide
theorem linBL : linB BL = true := by decide

theorem gpoly_bounds : dg (gpoly Q0) ≤ 4 ∧ dg (gpoly Q1) ≤ 4 ∧ dg (gpoly QL) ≤ 4 ∧
    nA (imgB B0) (gpoly Q0) ≤ 10 ^ 6 ∧ nA (imgB B0) (gpoly Q1) ≤ 10 ^ 6 ∧ nA (imgB B0) (gpoly QL) ≤ 10 ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **a closed generator triple through levels l₁, l₂ is ≥ 0** above the threshold of the path -/
theorem ok3C_sound (g0 g1 g2 l1 l2 : Nat) (hg0 : g0 ∈ gensOf 0) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2)
    (hok : ok3C g0 g1 g2 l1 l2 = true) (n : ℕ → ℝ) (hn : ∀ t, 1 ≤ n t) (W : ℝ) (hW : WstarT n 3 ≤ W) :
    0 ≤ (mat (letterOf 0 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      1 19 := by
  obtain ⟨⟨hb0, hq0⟩, ⟨hb1, hq1⟩, ⟨hbL, hqL⟩⟩ := forms3_le n hn W hW
  have hv : (mat (letterOf 0 g0) (n 0) W * Pr l1 * mat (letterOf 1 g1) (n 1) W * Pr l2 * mat (letterOf 2 g2) (n 2) W)
      1 19 = evR (fun t => xs (n (t % 3)) W) (tr3 0 1 g0 g1 g2 l1 l2) := by
    rw [tr3, evR_tree3_xs]; exact gen3_val 0 g0 g1 g2 l1 l2 1 _ _ _ _
  have hbd : ∀ B, entOK 0 (yB B) 1024 = true ∧ entOK 1 (yB B) 34000 = true ∧ entOK 2 (yB B) 32000 = true →
      dg (tr3 0 1 g0 g1 g2 l1 l2) ≤ 9 ∧ nA (imgB B) (tr3 0 1 g0 g1 g2 l1 l2) ≤ 9 * (9 * (1024 * 34000) * 32000) :=
    fun B h => tree3_bounds B 0 1 g0 g1 g2 l1 l2 _ _ _ h.1 h.2.1 h.2.2 hg0 hg1 hg2
  rw [hv]
  simp only [ok3C, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false] at hok
  rcases hok with ((h | h) | h) | (h | h | h)
  · exact kron_at B0 linB0 _ (by have := (hbd B0 entB0).1; omega) (by have := (hbd B0 entB0).2; omega) h n hn W
      (by rw [B0_eval]; linarith)
  · exact kron_at B1 linB1 _ (by have := (hbd B1 entB1).1; omega) (by have := (hbd B1 entB1).2; omega) h n hn W
      (by rw [B1_eval]; linarith)
  · exact kron_at BL linBL _ (by have := (hbd BL entBL).1; omega) (by have := (hbd BL entBL).2; omega) h n hn W
      (by rw [BL_eval]; linarith)
  all_goals
    obtain ⟨d0, d1, dL, a0, a1, aL⟩ := gpoly_bounds
    obtain ⟨hd, ha⟩ := hbd B0 entB0
  · have := kron_at B0 linB0 (withQ _ Q0) (by simp only [withQ, dg, mdeg]; simp; omega)
      (by simp only [withQ, nA]; simp [absEvalN, nmono]; omega) h n hn W (by rw [B0_eval]; linarith)
    simp only [withQ, evR, Q0_eval] at this
    simp [Poly.eval, monoEval] at this; linarith
  · have := kron_at B0 linB0 (withQ _ Q1) (by simp only [withQ, dg, mdeg]; simp; omega)
      (by simp only [withQ, nA]; simp [absEvalN, nmono]; omega) h n hn W (by rw [B0_eval]; linarith)
    simp only [withQ, evR, Q1_eval] at this
    simp [Poly.eval, monoEval] at this; linarith
  · have := kron_at B0 linB0 (withQ _ QL) (by simp only [withQ, dg, mdeg]; simp; omega)
      (by simp only [withQ, nA]; simp [absEvalN, nmono]; omega) h n hn W (by rw [B0_eval]; linarith)
    simp only [withQ, evR, QL_eval] at this
    simp [Poly.eval, monoEval] at this; linarith

end EL.Short
