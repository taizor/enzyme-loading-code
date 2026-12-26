/-
  Mass-action networks: the stoichiometric matrix, the Jacobian at a positive steady state, e_r, the stable sign, the loading.

  * stable sign: (-1)^r e_r(J) > 0, a NECESSARY condition for local exponential stability on the stoichiometric class, not a sufficient one;
  * loading of an enzyme E: the amount of E in the complexes in which E is the enzyme, divided by the free amount of E.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace EL.Network
open Finset Matrix

/-- a reaction network with finitely many species σ and reactions ρ (irreversible steps; a reversible reaction is
two reactions) -/
structure RNetwork (σ ρ : Type) [Fintype σ] [Fintype ρ] where
  reactant : ρ → σ → ℕ
  product : ρ → σ → ℕ

variable {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ]

/-- stoichiometric matrix S (species × reactions) -/
def RNetwork.stoich (N : RNetwork σ ρ) : Matrix σ ρ ℝ := fun s r => (N.product r s : ℝ) - N.reactant r s

/-- mass-action rate of reaction r -/
def RNetwork.rate (N : RNetwork σ ρ) (k : ρ → ℝ) (x : σ → ℝ) (r : ρ) : ℝ := k r * ∏ s, x s ^ N.reactant r s

/-- positive steady state for positive rate constants -/
def RNetwork.PosSteadyState (N : RNetwork σ ρ) (k : ρ → ℝ) (x : σ → ℝ) : Prop :=
  (∀ r, 0 < k r) ∧ (∀ s, 0 < x s) ∧ ∀ s, ∑ r, N.stoich s r * N.rate k x r = 0

/-- the Jacobian of mass-action kinetics at a positive state: ∂(S v)_s / ∂x_t = Σ_r S_{s r} y_{r t} v_r(x) / x_t -/
noncomputable def RNetwork.jac (N : RNetwork σ ρ) (k : ρ → ℝ) (x : σ → ℝ) : Matrix σ σ ℝ :=
  fun s t => ∑ r, N.stoich s r * ((N.reactant r t : ℝ) * N.rate k x r / x t)

/-- dimension r of the stoichiometric subspace (the range of S) -/
noncomputable def RNetwork.rank (N : RNetwork σ ρ) : ℕ := Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin N.stoich))

/-- e_r(J): the sum of the principal r × r minors -/
noncomputable def er (J : Matrix σ σ ℝ) (r : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset σ).powersetCard r, (J.submatrix (fun i : I => (i : σ)) (fun i : I => (i : σ))).det

/-- **stable sign** (necessary, not sufficient, for local exponential stability on the stoichiometric class) -/
def StableSign (J : Matrix σ σ ℝ) (r : ℕ) : Prop := 0 < (-1 : ℝ) ^ r * er J r

/-- catalytic loading of an enzyme species E: Σ of its catalytic complexes over its free amount -/
noncomputable def loading (x : σ → ℝ) (E : σ) (catalytic : Finset σ) : ℝ := (∑ c ∈ catalytic, x c) / x E

end EL.Network
