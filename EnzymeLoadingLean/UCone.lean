/-
  Phase 18 (Phase 26: the checks by the Kronecker test, UConeK): **the U parts of the class S88 lie in a cone with few
  generators.**

  The obligation (C1) of a U class u (`EL.S88Asm.C1U`) is: s_f + y₁ s₁ + y₂ s₂ ≥ 0 for every point y of the prefix hull.
  It is linear in the U part (s_f, s₁, s₂).  So if the U part of u is a nonnegative combination of the U parts of
  classes v₁, v₂, v₃ (coefficients depending on b, c, W but not on y), (C1) for v₁, v₂, v₃ gives (C1) for u.

  Certificate (Cramer): with D = det(U_{v₁}, U_{v₂}, U_{v₃}) and N_k the determinant with U_u in column k,
      D · U_u = N₁ U_{v₁} + N₂ U_{v₂} + N₃ U_{v₃}            (an identity of 3-vectors, `cramer`),
  and on the domain D > 0 and N_k ≥ 0 (or D < 0 and N_k ≤ 0).  The domain is b, c ≥ 1, W ≥ 8b + 5bc − 1, which holds on
  every actual path with W ≥ W* (`dom_A`, from W_link, Xq_one and Zhalf); the signs are read off the coefficients
  after b = 1 + B, c = 1 + C, W = 8b + 5bc − 1 + V, by the Kronecker test (UConeK).  The data (UConeData) are the
  triangles and the entries; no cross product is stored.

  Result (UConeSound): (C1) for the 28 base classes (24 extreme directions of the U parts outside the first family and
  4 classes without a triangle) implies (C1) for all 1,692 U classes outside the first family (`hU_of_base`).
-/
import EnzymeLoadingLean.UConeData
import EnzymeLoadingLean.ULowM

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow EL.ULowDom EL.ULowM
  EL.KPCov

/-- the domain variables: b = 1 + B, c = 1 + C, W = 8b + 5bc − 1 + V -/
noncomputable def zA (b c W : ℝ) : Nat → ℝ := tv (b - 1) (c - 1) (W + 1 - 8 * b - 5 * b * c)

/-- on every actual path with W ≥ W*: W ≥ 8b + 5bc − 1 (b = n_{L-1}, c = n_L) -/
theorem dom_A (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :
    8 * n (m + 2) + 5 * n (m + 2) * n (m + 3) - 1 ≤ W := by
  have hsum := XZ_sum n (m + 1)
  have hXq := Xq_one n hn (m + 1) (by omega)
  have hZh := Zhalf n hn (m + 1)
  have hL := W_link n hn m W hW
  have hP : 4 ≤ PiT n (m + 1) := by linarith
  have hX : 5 ≤ XT n (m + 1) := by linarith
  have hb := hn (m + 2); have hc := hn (m + 3)
  nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ n (m + 2) * n (m + 3))]

/-! ## Determinants as triple products -/

def rdet (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- Cramer's rule, dotted with (1, y₁, y₂) -/
theorem cramer (u1 u2 u3 a1 a2 a3 b1 b2 b3 c1 c2 c3 y1 y2 : ℝ) :
    rdet a1 a2 a3 b1 b2 b3 c1 c2 c3 * (u1 + y1 * u2 + y2 * u3) =
      rdet u1 u2 u3 b1 b2 b3 c1 c2 c3 * (a1 + y1 * a2 + y2 * a3) +
      rdet a1 a2 a3 u1 u2 u3 c1 c2 c3 * (b1 + y1 * b2 + y2 * b3) +
      rdet a1 a2 a3 b1 b2 b3 u1 u2 u3 * (c1 + y1 * c2 + y2 * c3) := by
  unfold rdet; ring

/-- the arithmetic of one certificate -/
theorem finish (D N1 N2 N3 Xu X1 X2 X3 : ℝ) (key : D * Xu = N1 * X1 + N2 * X2 + N3 * X3)
    (H1 : 0 ≤ X1) (H2 : 0 ≤ X2) (H3 : 0 ≤ X3)
    (hs : (0 < D ∧ 0 ≤ N1 ∧ 0 ≤ N2 ∧ 0 ≤ N3) ∨ (D < 0 ∧ N1 ≤ 0 ∧ N2 ≤ 0 ∧ N3 ≤ 0)) : 0 ≤ Xu := by
  rcases le_or_gt 0 Xu with h | hneg
  · exact h
  exfalso
  rcases hs with ⟨hD, h1, h2, h3⟩ | ⟨hD, h1, h2, h3⟩
  · have := mul_neg_of_pos_of_neg hD hneg
    nlinarith [mul_nonneg h1 H1, mul_nonneg h2 H2, mul_nonneg h3 H3]
  · have := mul_pos_of_neg_of_neg hD hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 H1, mul_nonpos_of_nonpos_of_nonneg h2 H2,
      mul_nonpos_of_nonpos_of_nonneg h3 H3]

/-! ## The stored U parts -/

/-- the U part of class u, component k, as a packed polynomial in b, c, W -/
def uK (u k : Nat) : KPoly := (ct (gd TailData.uRepC u 0)).getD k []
def tri (t : Nat) : Nat × Nat × Nat × Bool := UConeData.triples.getD t (0, 0, 0, true)

/-- Phase 20: a base class or a class with an entry -/
def direct (u : Nat) : Bool := UConeData.baseIds.contains u || UConeData.allEntries.any (fun e => e.1 == u)

/-- Phase 20: the U class u is in the first family (mode 4), direct, or the mirror of a direct class -/
def covP (u : Nat) : Bool := gd EL.TailPart.uModeC u 9 == 4 || direct u ||
  UConeData.mirPairs.any (fun q => q.1 == u && direct q.2)

end EL.UCone
