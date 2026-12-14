/-
  Phase 03 (Priority E): definitions for the final theorems (prototype).  Nothing here is proved about cascades;
  the statements are recorded as `Prop` definitions, separate from proved theorems.

  * stable sign: (-1)^r e_r(J) > 0, a NECESSARY condition for local exponential stability on the stoichiometric
    class, not a sufficient one (the manuscript's definition; no stability statement is made);
  * loading of an enzyme E: the amount of E in complexes where E acts as a catalyst, divided by the free amount of
    E (not the total occupancy of the protein, not complexes where E is a substrate).
-/
import Mathlib
import EnzymeLoadingLean.Theorem25Forms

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

/-- What a cascade model must provide (to be constructed in a later phase): for T tiers with sizes n, a network,
the two enzyme species K, P and their catalytic complexes. -/
structure CascadeModel where
  σ : ℕ → (ℕ → ℕ) → Type
  ρ : ℕ → (ℕ → ℕ) → Type
  [fσ : ∀ T n, Fintype (σ T n)]
  [fρ : ∀ T n, Fintype (ρ T n)]
  [dσ : ∀ T n, DecidableEq (σ T n)]
  net : ∀ T n, @RNetwork (σ T n) (ρ T n) (fσ T n) (fρ T n)
  K : ∀ T n, σ T n
  P : ∀ T n, σ T n
  catK : ∀ T n, Finset (σ T n)
  catP : ∀ T n, Finset (σ T n)

/-- **Statement of Theorem S151 (safe side), odd T, as a proposition (not proved).**  For every odd T ≥ 3, sizes
n ≥ 1, positive rates, positive steady state, and loadings of K and P at most 1/W* (boundary included), the
Jacobian has the stable sign.  `Wst T n` is W* of the forms of Theorem 25 (EL.Path.WstarOdd for odd T). -/
def S151StatementOdd (C : CascadeModel) : Prop :=
  ∀ (T : ℕ) (n : ℕ → ℕ), 3 ≤ T → Odd T → (∀ u, 1 ≤ n u) →
    letI := C.fσ T n; letI := C.fρ T n; letI := C.dσ T n
    ∀ (k : C.ρ T n → ℝ) (x : C.σ T n → ℝ), (C.net T n).PosSteadyState k x →
      loading x (C.K T n) (C.catK T n) ≤ 1 / EL.Path.WstarOdd (fun u => (n u : ℝ)) (T - 1) →
      loading x (C.P T n) (C.catP T n) ≤ 1 / EL.Path.WstarOdd (fun u => (n u : ℝ)) (T - 1) →
      StableSign ((C.net T n).jac k x) (C.net T n).rank

/-- **Statement of the unsafe side (Theorem S54), odd T, as a proposition (not proved).**  The threshold is sharp:
for every loading bound λ above 1/W*, some positive rates and positive steady state with both loadings at most λ
have the wrong sign.  (Not: a wrong sign for every W.) -/
def S54StatementOdd (C : CascadeModel) : Prop :=
  ∀ (T : ℕ) (n : ℕ → ℕ), 3 ≤ T → Odd T → (∀ u, 1 ≤ n u) →
    letI := C.fσ T n; letI := C.fρ T n; letI := C.dσ T n
    ∀ lam : ℝ, 1 / EL.Path.WstarOdd (fun u => (n u : ℝ)) (T - 1) < lam →
      ∃ (k : C.ρ T n → ℝ) (x : C.σ T n → ℝ), (C.net T n).PosSteadyState k x ∧
        loading x (C.K T n) (C.catK T n) ≤ lam ∧ loading x (C.P T n) (C.catP T n) ≤ lam ∧
        (-1 : ℝ) ^ (C.net T n).rank * er ((C.net T n).jac k x) (C.net T n).rank < 0

/-- **Statement of Theorem 25 (main text), odd T, as a proposition (not proved)**: the safe side and the unsafe
side together, i.e. λ* = 1/W*. -/
def Theorem25StatementOdd (C : CascadeModel) : Prop := S151StatementOdd C ∧ S54StatementOdd C

end EL.Network
