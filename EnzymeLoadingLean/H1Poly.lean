/-
  Phase 15 (Prop S59): the polynomial core of the last-form comparisons.  Each comparison is stated in a few
  real variables (sizes ≥ 1, c ≥ 1, d ≥ 0); after the substitution size = 1 + a, c = 1 + γ, all five
  conditions of the largest-root comparison are polynomials with nonnegative coefficients
  (ring_nf; positivity over nonnegative reals).
-/
import EnzymeLoadingLean.H1Mono

namespace EL.H1
open EL.Path

/-- z* ≥ 1 when δ ≤ β and β ≥ 1 -/
theorem zstar_ge_one (β δ : ℝ) (hd : δ ≤ β) (hb : 1 ≤ β) : 1 ≤ zstar β δ := by
  unfold zstar
  have h := Real.sqrt_le_sqrt (show β ^ 2 ≤ β ^ 2 + 4 * β - 4 * δ by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at h
  linarith

/-- the largest-root comparison in the form used below -/
theorem Wstar_le_of (βs δs βp δp : ℝ) (h1 : δs ≤ βs) (h2 : 1 ≤ βs) (h3 : δp ≤ βp) (h4 : βs ≤ βp)
    (h5 : δp - δs ≤ 2 * (βp - βs)) : Wstar βs δs ≤ Wstar βp δp :=
  Wstar_mono βs δs βp δp h1 (by linarith) h3 h4 h5 (zstar_ge_one _ _ h1 h2)

/-- replace a real variable x ≥ 1 by (a nonnegative real) + 1 -/
syntax "shift1 " ident : tactic
macro_rules
  | `(tactic| shift1 $x) =>
    `(tactic| (obtain ⟨$x, hx0, hxe⟩ : ∃ t : ℝ, 0 ≤ t ∧ $x = t + 1 := ⟨$x - 1, by linarith, by ring⟩;
               subst hxe; lift $x to NNReal using hx0))

/-- close a goal a ≤ b whose difference is a polynomial with nonnegative coefficients -/
syntax "nnpoly" : tactic
macro_rules
  | `(tactic| nnpoly) => `(tactic| (rw [← sub_nonneg]; ring_nf; positivity))

/-! ## Closed forms of the forms, as functions of c, d and sizes -/

/-- rule form of tier L - 1 -/
def fRuleB (c d N n : ℝ) : ℝ := N * (c * (n + 2) + 2 * d * (n + 1))
def fRuleD (c d N : ℝ) : ℝ := 2 * N * (c + d)
/-- last form, odd T -/
def fLastB (c d n : ℝ) : ℝ := (n + 1) * c + 2 * n * d - 1
def fLastD (c : ℝ) : ℝ := c - 1
/-- main last form, even T (c, d of tier L - 1, N = n_{L-1}) -/
def fMainB (c d N n : ℝ) : ℝ := (c - 1) * (n * (N + 1) + 1) + n * (2 * (N + 1) * d + N + 2)
def fMainD (c d n : ℝ) : ℝ := (2 * n + 1) * c + 2 * n * d - 1
/-- additional last form, even T (u = n_0, v = n_1, C, D of tier L - 2 of the path without two tiers) -/
def fExtraB (u v C D n : ℝ) : ℝ := u * v * (n + 1) * (C + D) + n * (2 * v * (C + D) + 2 * C + 1) + (n + 1) * (D - 1)
def fExtraD (u v C D : ℝ) : ℝ := u * v * (C + D) + D - 1

/-! ## The comparisons -/

/-- (C), even T: the last form of the path without its last tier against the rule form of tier L - 1 -/
theorem P_Ceven (c d N n : ℝ) (hc : 1 ≤ c) (hd : 0 ≤ d) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Wstar (fLastB c d N) (fLastD c) ≤ Wstar (fRuleB c d N n) (fRuleD c d N) := by
  unfold fLastB fLastD fRuleB fRuleD
  shift1 c; shift1 N; shift1 n; lift d to NNReal using hd
  apply Wstar_le_of <;> nnpoly

/-- (C), odd T: the main last form of the path without its last tier against the rule form of tier L - 1 -/
theorem P_Codd (C D x N n : ℝ) (hC : 1 ≤ C) (hD : 0 ≤ D) (hx : 1 ≤ x) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Wstar (fMainB C D x N) (fMainD C D N) ≤
      Wstar (fRuleB ((x + 1) * C - 1) ((x + 1) * D + 1) N n) (fRuleD ((x + 1) * C - 1) ((x + 1) * D + 1) N) := by
  unfold fMainB fMainD fRuleB fRuleD
  shift1 C; shift1 x; shift1 N; shift1 n; lift D to NNReal using hD
  apply Wstar_le_of <;> nnpoly

/-- (E), odd T, drop last: the additional form of the path without its last tier against the last form -/
theorem P_Elast (u v C D N n : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hC : 1 ≤ C) (hD : 0 ≤ D) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Wstar (fExtraB u v C D N) (fExtraD u v C D) ≤
      Wstar (fLastB (u * (v + 1) * (((N + 1) * C + 1) + ((N + 1) * D - 1)) + ((N + 1) * C + 1))
          (v * (((N + 1) * C + 1) + ((N + 1) * D - 1)) + ((N + 1) * D - 1)) n)
        (fLastD (u * (v + 1) * (((N + 1) * C + 1) + ((N + 1) * D - 1)) + ((N + 1) * C + 1))) := by
  unfold fExtraB fExtraD fLastB fLastD
  shift1 u; shift1 v; shift1 C; shift1 N; shift1 n; lift D to NNReal using hD
  apply Wstar_le_of <;> nnpoly

/-- (D), even T: the last form of the path without its first tier against the main last form -/
theorem P_Deven (u v C D N n : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hC : 1 ≤ C) (hD : 0 ≤ D) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Wstar (fLastB ((N + 1) * (v * (C + D) + D) + 1) ((N + 1) * C - 1) n) (fLastD ((N + 1) * (v * (C + D) + D) + 1)) ≤
      Wstar (fMainB (u * ((v * (C + D) + D) + C) + C) (v * (C + D) + D) N n)
        (fMainD (u * ((v * (C + D) + D) + C) + C) (v * (C + D) + D) n) := by
  unfold fLastB fLastD fMainB fMainD
  shift1 u; shift1 v; shift1 C; shift1 N; shift1 n; lift D to NNReal using hD
  apply Wstar_le_of <;> nnpoly

/-- (D), odd T: the main last form of the path without its first tier against the last form -/
theorem P_Dodd (u C D N n : ℝ) (hu : 1 ≤ u) (hC : 1 ≤ C) (hD : 0 ≤ D) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Wstar (fMainB C D N n) (fMainD C D n) ≤
      Wstar (fLastB (u * (((N + 1) * C - 1) + ((N + 1) * D + 1)) + ((N + 1) * D + 1)) ((N + 1) * C - 1) n)
        (fLastD (u * (((N + 1) * C - 1) + ((N + 1) * D + 1)) + ((N + 1) * D + 1))) := by
  unfold fLastB fLastD fMainB fMainD
  shift1 u; shift1 C; shift1 N; shift1 n; lift D to NNReal using hD
  apply Wstar_le_of <;> nnpoly

/-- (E), odd T, drop first: the additional form of the path without its first tier against the last form -/
theorem P_Efirst (u v w C D n : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hC : 1 ≤ C) (hD : 0 ≤ D) (hn : 1 ≤ n) :
    Wstar (fExtraB v w C D n) (fExtraD v w C D) ≤
      Wstar (fLastB (u * ((v * ((w * (C + D) + D) + C) + C) + (w * (C + D) + D)) + (w * (C + D) + D))
          (v * ((w * (C + D) + D) + C) + C) n)
        (fLastD (u * ((v * ((w * (C + D) + D) + C) + C) + (w * (C + D) + D)) + (w * (C + D) + D))) := by
  unfold fExtraB fExtraD fLastB fLastD
  shift1 u; shift1 v; shift1 w; shift1 C; shift1 n; lift D to NNReal using hD
  apply Wstar_le_of <;> nnpoly

end EL.H1
