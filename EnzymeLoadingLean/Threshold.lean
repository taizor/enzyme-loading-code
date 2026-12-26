/-
  The thresholds of Theorem 25 (definitions only): the forms (β, δ) for odd and even T and W* as the largest root.
  The formulas are those of the manuscript; FormsXY.lean rewrites them with two coefficients X, Y.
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

/-! ## even T -/

def Ge : ℝ := ∑ j ∈ (range (L - 2)).filter Even, n j * prI n (j + 1) (L - 1)
def e1 : ℝ := ∑ j ∈ (range (L - 1)).filter Odd, n j * prI n (j + 1) L
def g1 : ℝ := ∑ j ∈ (range (L - 2)).filter Even, n j * prI n (j + 1) (L - 2)
def f1 : ℝ := 1 + ∑ j ∈ (range (L - 3)).filter Odd, n j * prI n (j + 1) (L - 2)
def hh : ℝ := n L * (n (L - 1) + 1) + 1
def betaMain : ℝ := Ge n L * hh n L + n L * (2 * e1 n L + n (L - 1) + 2)
def deltaMain : ℝ := (n (L - 2) + 1) * ((2 * n L + 1) * g1 n L + 2 * n L * f1 n L)
def e2 : ℝ := n 1 * prI n 2 L + ∑ j ∈ (Ico 2 L).filter Even, n j * prI n (j + 1) L
def betaExtra : ℝ := n 0 * n 1 * P n L 2 + n L * (2 * e2 n L + 1) + ∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * P n L (j + 1)
def deltaExtra : ℝ :=
  (n (L - 1) + 1) * (n 0 * n 1 * prI n 2 (L - 1) + ∑ j ∈ (Ico 3 (L - 1)).filter Odd, n j * prI n (j + 1) (L - 1))

/-- W* of an even-T path: the main and the additional last forms and the forms of tiers 0..L-1 -/
noncomputable def WstarEven : ℝ :=
  WstarL (betaMain n L, deltaMain n L)
    ((betaExtra n L, deltaExtra n L) :: (range L).toList.map (fun i => (beta n L i, delta n L i)))

/-- W* of the path with T tiers -/
noncomputable def WstarT (T : ℕ) : ℝ := if Odd T then WstarOdd n (T - 1) else WstarEven n (T - 1)

end EL.Path
