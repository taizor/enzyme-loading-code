/-
  Phase 03 (Priority E): definitions for the final theorems.  The statements are recorded as `Prop` definitions; `S151Statement` is
  proved for the cascade network in CascadeMain.lean (`EL.Cascade.S151`), `S54Statement` and `Theorem25Statement` in
  Sharp.lean (`EL.Cascade.S54`, `EL.Cascade.Theorem25`).

  * stable sign: (-1)^r e_r(J) > 0, a NECESSARY condition for local exponential stability on the stoichiometric
    class, not a sufficient one (the manuscript's definition; no stability statement is made);
  * loading of an enzyme E: the amount of E in complexes where E acts as a catalyst, divided by the free amount of
    E (not the total occupancy of the protein, not complexes where E is a substrate).
-/
import Mathlib
import EnzymeLoadingLean.Threshold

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

/-- What a cascade model must provide (constructed in CascadeNet.lean, `EL.Cascade.cascade`): for T tiers with sizes n, a network,
**the set of all catalytic enzyme species** (Phase 04, I2: the manuscript's "loading ≤ λ" means ℓ(E) ≤ λ for EVERY
enzyme E — the kinase K, the shared phosphatase P, and every active tier form acting as the kinase of the next tier),
and for each enzyme the set of complexes in which it acts as a catalyst.  K and P are named members. -/
structure CascadeModel where
  σ : ℕ → (ℕ → ℕ) → Type
  ρ : ℕ → (ℕ → ℕ) → Type
  [fσ : ∀ T n, Fintype (σ T n)]
  [fρ : ∀ T n, Fintype (ρ T n)]
  [dσ : ∀ T n, DecidableEq (σ T n)]
  net : ∀ T n, @RNetwork (σ T n) (ρ T n) (fσ T n) (fρ T n)
  enzymes : ∀ T n, Finset (σ T n)
  cat : ∀ T n, σ T n → Finset (σ T n)
  K : ∀ T n, σ T n
  P : ∀ T n, σ T n
  K_mem : ∀ T n, K T n ∈ enzymes T n
  P_mem : ∀ T n, P T n ∈ enzymes T n

/-- loading ≤ λ in the manuscript's sense: every catalytic enzyme has loading at most λ -/
def LoadingLE (C : CascadeModel) (T : ℕ) (n : ℕ → ℕ) (x : C.σ T n → ℝ) (lam : ℝ) : Prop :=
  ∀ E ∈ C.enzymes T n, loading x E (C.cat T n E) ≤ lam

/-- the threshold W* of Theorem 25 for T tiers (both parities; EL.Path.WstarT: the odd forms for odd T, plus the
main and the additional last forms for even T) -/
noncomputable def Wst (T : ℕ) (n : ℕ → ℕ) : ℝ := EL.Path.WstarT (fun u => (n u : ℝ)) T

/-- **Statement of Theorem S151 (safe side), both parities, as a proposition (proved: `EL.Cascade.S151`).**  For every T ≥ 3,
sizes n ≥ 1, positive rates, positive steady state, and every catalytic enzyme loaded at most 1/W* (boundary
included), the Jacobian has the stable sign. -/
def S151Statement (C : CascadeModel) : Prop :=
  ∀ (T : ℕ) (n : ℕ → ℕ), 3 ≤ T → (∀ u, 1 ≤ n u) →
    letI := C.fσ T n; letI := C.fρ T n; letI := C.dσ T n
    ∀ (k : C.ρ T n → ℝ) (x : C.σ T n → ℝ), (C.net T n).PosSteadyState k x →
      LoadingLE C T n x (1 / Wst T n) → StableSign ((C.net T n).jac k x) (C.net T n).rank

/-- **Statement of the unsafe side (Theorem S54), both parities, as a proposition (proved: `EL.Cascade.S54`).**  Sharpness: for
EVERY λ above 1/W* there are positive rates and a positive steady state with every enzyme loaded at most λ and
the wrong sign.  (The quantifier is ∀ λ > 1/W*, ∃ state; not a wrong sign for every W.) -/
def S54Statement (C : CascadeModel) : Prop :=
  ∀ (T : ℕ) (n : ℕ → ℕ), 3 ≤ T → (∀ u, 1 ≤ n u) →
    letI := C.fσ T n; letI := C.fρ T n; letI := C.dσ T n
    ∀ lam : ℝ, 1 / Wst T n < lam →
      ∃ (k : C.ρ T n → ℝ) (x : C.σ T n → ℝ), (C.net T n).PosSteadyState k x ∧ LoadingLE C T n x lam ∧
        (-1 : ℝ) ^ (C.net T n).rank * er ((C.net T n).jac k x) (C.net T n).rank < 0

/-- **Statement of Theorem 25 (main text), both parities, as a proposition (proved: `EL.Cascade.Theorem25`)**: λ* = 1/W*. -/
def Theorem25Statement (C : CascadeModel) : Prop := S151Statement C ∧ S54Statement C

/-- for odd T the unified threshold is the Phase 03 odd threshold -/
theorem Wst_odd (T : ℕ) (n : ℕ → ℕ) (hT : Odd T) : Wst T n = EL.Path.WstarOdd (fun u => (n u : ℝ)) (T - 1) := by
  unfold Wst EL.Path.WstarT; rw [if_pos hT]

/-- for even T it is the even threshold, which contains the additional last form -/
theorem Wst_even (T : ℕ) (n : ℕ → ℕ) (hT : ¬ Odd T) : Wst T n = EL.Path.WstarEven (fun u => (n u : ℝ)) (T - 1) := by
  unfold Wst EL.Path.WstarT; rw [if_neg hT]

end EL.Network
