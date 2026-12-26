/-
  **All definitions and all statements.**  To know what is proved, read this file only.  The proofs are in the other files; `Core.lean`
  proves `EL.Statement.All`, the conjunction of the statements at the end of this file.

  1. mass-action networks, Jacobian, stable sign, loading        2. enzymatic networks: tiers of reversible steps
  3. paths of tiers and the two families of networks             4. the thresholds W*                          5. the statements
-/
import Mathlib.Analysis.Complex.Trigonometric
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
import Mathlib.Algebra.BigOperators.Intervals

/-! ## 1. Mass-action networks

  * stable sign: (-1)^r e_r(J) > 0, a NECESSARY condition for local exponential stability on the stoichiometric class, not a sufficient one;
  * loading of an enzyme E: the amount of E in the complexes in which E is the enzyme, divided by the free amount of E. -/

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

/-! ## 2. Enzymatic networks -/

namespace EL.Gen
open Finset EL.Network

/-- tiers τ, external enzymes ε -/
structure Arch (τ ε : Type) where
  n : τ → ℕ
  hn : ∀ t, 1 ≤ n t
  /-- the enzymes of a step of a tier: external ones, or forms of tiers -/
  act : (t : τ) → Fin (n t) → Finset (ε ⊕ (Σ t : τ, Fin (n t + 1)))
  hact : ∀ t i, (act t i).Nonempty
  hext : ∀ e, ∃ t i, Sum.inl e ∈ act t i

variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε]

/-- free species: external enzymes and forms -/
abbrev Arch.Free (A : Arch τ ε) : Type := ε ⊕ (Σ t : τ, Fin (A.n t + 1))
/-- complexes: tier, step, enzyme -/
abbrev Arch.Cpx (A : Arch τ ε) : Type := Σ (t : τ) (i : Fin (A.n t)), A.act t i
abbrev Arch.Sp (A : Arch τ ε) : Type := A.Free ⊕ A.Cpx

section
variable (A : Arch τ ε)

def Arch.enz (c : A.Cpx) : A.Free := c.2.2.1
def Arch.low (c : A.Cpx) : A.Free := .inr ⟨c.1, c.2.1.castSucc⟩
def Arch.high (c : A.Cpx) : A.Free := .inr ⟨c.1, c.2.1.succ⟩

instance : DecidableEq A.Sp := fun a b => by
  haveI h1 : DecidableEq A.Free := inferInstance
  haveI h2 : DecidableEq A.Cpx := inferInstance
  exact instDecidableEqSum a b

/-- 0: E + low → C, 1: C → E + low, 2: C → E + high, 3: E + high → C -/
abbrev Arch.Re : Type := A.Cpx × Fin 4
instance : DecidableEq A.Re := fun a b => by
  haveI h2 : DecidableEq A.Cpx := inferInstance
  exact instDecidableEqProd a b
def Arch.lhs (r : A.Re) : List A.Sp := ![[.inl (A.enz r.1), .inl (A.low r.1)], [.inr r.1], [.inr r.1], [.inl (A.enz r.1), .inl (A.high r.1)]] r.2
def Arch.rhs (r : A.Re) : List A.Sp := ![[.inr r.1], [.inl (A.enz r.1), .inl (A.low r.1)], [.inl (A.enz r.1), .inl (A.high r.1)], [.inr r.1]] r.2
/-- **the network** -/
def Arch.net : RNetwork A.Sp A.Re := ⟨fun r s => (A.lhs r).count s, fun r s => (A.rhs r).count s⟩
/-- the complexes in which the free species f is the enzyme -/
def Arch.cat (f : A.Free) : Finset A.Sp := (univ.filter (fun c => A.enz c = f)).image .inr
/-- every loading is ≤ lam (a species that is no enzyme has loading 0) -/
def Arch.LoadLE (x : A.Sp → ℝ) (lam : ℝ) : Prop := ∀ f : A.Free, loading x (.inl f) (A.cat f) ≤ lam

/-- **safe at loading lam** -/
def Arch.Safe (lam : ℝ) : Prop := ∀ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x → A.LoadLE x lam → StableSign (A.net.jac k x) A.net.rank

/-- **the safe loading is exactly 1/Ws**: safe at 1/Ws, and at every larger loading some state has a positive real eigenvalue -/
def Arch.Exact (Ws : ℝ) : Prop := 0 < Ws ∧ A.Safe (1 / Ws) ∧ ∀ lam, 1 / Ws < lam →
  ∃ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x ∧ A.LoadLE x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : A.Sp → ℝ, v ≠ 0 ∧ (A.net.jac k x).mulVec v = μ • v

/-- the network with the amount of the external enzyme e held fixed (*clamped*): e is absorbed into the rate constants -/
def Arch.clamp (e : ε) : RNetwork {s : A.Sp // s ≠ .inl (.inl e)} A.Re := ⟨fun r s => A.net.reactant r s, fun r s => A.net.product r s⟩

/-- the form k of tier u drives tier t -/
def Arch.Drives (u : τ) (k : Fin (A.n u + 1)) (t : τ) : Prop := ∃ i, Sum.inr ⟨u, k⟩ ∈ A.act t i

/-- feed-forward: the tiers can be numbered so that every form drives only tiers with larger numbers -/
def Arch.Feedforward : Prop := ∃ ρ : τ → ℕ, ∀ u k t, A.Drives u k t → ρ u < ρ t

/-- a link: (⟨u, k⟩, t) with the form k of u driving t -/
abbrev Arch.Link (A : Arch τ ε) : Type := (Σ u : τ, Fin (A.n u + 1)) × τ
def Arch.IsLink (l : A.Link) : Prop := A.Drives l.1.1 l.1.2 l.2

/-- the graph of the tiers is a forest -/
structure Arch.Forest : Prop where
  self : ∀ u k, ¬ A.Drives u k u
  leaf : ∀ S : Finset τ, S.Nonempty → ∃ t ∈ S, ∀ l l' : A.Link, A.IsLink l → A.IsLink l' → l.1.1 ∈ S → l.2 ∈ S → l'.1.1 ∈ S → l'.2 ∈ S →
    (l.1.1 = t ∨ l.2 = t) → (l'.1.1 = t ∨ l'.2 = t) → l = l'

/-- **the graph of the modules is a forest**: β t is the module of tier t.  Every nonempty set S of modules has a member b such that all links between b and other members of S
are links between b and one other module, by one form -/
def Arch.ModuleForest {B : Type} (β : τ → B) : Prop := ∀ S : Finset B, S.Nonempty → ∃ b ∈ S, ∀ l l' : A.Link, A.IsLink l → A.IsLink l' → β l.1.1 ∈ S → β l.2 ∈ S → β l'.1.1 ∈ S → β l'.2 ∈ S →
  β l.1.1 ≠ β l.2 → β l'.1.1 ≠ β l'.2 → (β l.1.1 = b ∨ β l.2 = b) → (β l'.1.1 = b ∨ β l'.2 = b) → l.1 = l'.1 ∧ β l.2 = β l'.2
end

/-! ### Modules (Theorem 12)

  A module certificate is stated for numbers z on the free species (relative changes of the amounts at fixed one-way fluxes).  W: the inverse of the loading. -/

section
variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- the law of a free species: an external enzyme, or a tier -/
def Arch.lw (f : A.Free) : ε ⊕ τ := Sum.map id Sigma.fst f

/-- the free species of a set of tiers T: their forms and their enzymes -/
def Arch.On (T : Finset τ) (f : A.Free) : Prop := (∃ t ∈ T, ∃ k, f = .inr ⟨t, k⟩) ∨ ∃ t ∈ T, ∃ i, f ∈ A.act t i

/-- a set C of conservation laws (a law is named by its enzyme, or by any form of its tier) that is closed under three rules on the tiers in T; lo t, hi t: the least
and the greatest z of the forms of tier t.  (m) a tier with both signs is in C.  (e) a tier of one sign is in C if some enzyme in C has the opposite sign and is at least as
large as the least |z| of the tier.  (s) an enzyme of a tier in C is in C if the tier reaches -(W + 1) z of the enzyme -/
structure Arch.ClosedOn (W : ℝ) (T : Finset τ) (lo hi : τ → ℝ) (z : A.Free → ℝ) (C : A.Free → Prop) : Prop where
  same : ∀ t ∈ T, ∀ k k', C (.inr ⟨t, k⟩) → C (.inr ⟨t, k'⟩)
  m : ∀ t ∈ T, lo t ≤ 0 → 0 ≤ hi t → ∀ k, C (.inr ⟨t, k⟩)
  e : ∀ t ∈ T, ∀ i, ∀ e ∈ A.act t i, C e → ((hi t < 0 ∧ 0 < z e ∧ -hi t ≤ z e) ∨ (0 < lo t ∧ z e < 0 ∧ lo t ≤ -z e)) → ∀ k, C (.inr ⟨t, k⟩)
  s : ∀ t ∈ T, ∀ i, ∀ e ∈ A.act t i, (∀ k, C (.inr ⟨t, k⟩)) → ((0 ≤ z e ∧ lo t ≤ -((W + 1) * z e)) ∨ (z e ≤ 0 ∧ -((W + 1) * z e) ≤ hi t)) → C e

/-- **the certificate of a module** T at loading 1/W: z = 0 is the only z for which every step is smaller than the spread of its enzymes and every closed set contains all
laws.  Enzymes that are forms of other tiers count as enzymes with a law of their own -/
def Arch.Cert (W : ℝ) (T : Finset τ) : Prop := ∀ (z : A.Free → ℝ) (lo hi : τ → ℝ),
  (∀ t ∈ T, ∀ (i : Fin (A.n t)) (u v : ℝ), u < v → (∀ e ∈ A.act t i, u ≤ z e ∧ z e ≤ v) → |z (.inr ⟨t, i.succ⟩) - z (.inr ⟨t, i.castSucc⟩)| < v - u) →
  (∀ t ∈ T, (∀ k, lo t ≤ z (.inr ⟨t, k⟩) ∧ z (.inr ⟨t, k⟩) ≤ hi t) ∧ ∃ k k', lo t = z (.inr ⟨t, k⟩) ∧ hi t = z (.inr ⟨t, k'⟩)) →
  (∀ C, A.ClosedOn W T lo hi z C → ∀ f, A.On T f → C f) → ∀ f, A.On T f → z f = 0

/-- the parts T₁ and T₂ have only the free species f in common: a form of T₁ that drives T₂, or an external enzyme of both -/
def Arch.Joint (T₁ T₂ : Finset τ) (f : A.Free) : Prop := A.On T₁ f ∧ (∀ g, A.On T₁ g → A.On T₂ g → g = f) ∧ ∀ t ∈ T₂, ∀ k, ¬ A.On T₁ (.inr ⟨t, k⟩)

/-- the tiers in T are put together from modules, each time joined at one free species -/
inductive Arch.Assembled (M : Finset τ → Prop) : Finset τ → Prop
  | module {T} : M T → Arch.Assembled M T
  | join {T₁ T₂ f} : Arch.Assembled M T₁ → Arch.Assembled M T₂ → Disjoint T₁ T₂ → A.Joint T₁ T₂ f → Arch.Assembled M (T₁ ∪ T₂)

/-- the network does not fall into two parts without a common species: a set of laws that contains with a tier its enzymes, and with an enzyme its tiers, is everything -/
def Arch.Connected : Prop := ∀ C : ε ⊕ τ → Prop, (∃ l, C l) → (∀ t i, ∀ e ∈ A.act t i, (C (.inr t) ↔ C (A.lw e))) → ∀ l, C l
end

/-! ## 3. Paths of tiers -/

section
variable {ε : Type} [Fintype ε] [DecidableEq ε]

/-- the enzymes of tier t of a path -/
def pathAct (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (t : Fin T) : Finset (ε ⊕ (Σ t : Fin T, Fin (n t + 1))) :=
  (ext t).image Sum.inl ∪ if h : 0 < t.1 then {Sum.inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩} else ∅

theorem mem_pathAct (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (t : Fin T) (f : ε ⊕ (Σ t : Fin T, Fin (n t + 1))) : f ∈ pathAct T n ext t ↔
    (∃ e ∈ ext t, f = .inl e) ∨ ∃ h : 0 < t.1, f = .inr ⟨⟨t.1 - 1, by omega⟩, Fin.last _⟩ := by
  unfold pathAct
  by_cases h : 0 < t.1
  · rw [dite_eq_left h, mem_union, mem_singleton, mem_image]
    constructor
    · rintro (⟨e, he, rfl⟩ | h')
      exacts [Or.inl ⟨e, he, rfl⟩, Or.inr ⟨h, h'⟩]
    · rintro (⟨e, he, rfl⟩ | ⟨_, h'⟩)
      exacts [Or.inl ⟨e, he, rfl⟩, Or.inr h']
  · rw [dite_eq_right h, union_empty, mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨h', _⟩)
      exacts [⟨e, he, rfl⟩, absurd h' h]

/-- the path -/
def path (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (hn : ∀ t, 1 ≤ n t) (h0 : (ext 0).Nonempty) (hext : ∀ e, ∃ t < T, e ∈ ext t) : Arch (Fin T) ε where
  n t := n t
  hn t := hn t
  act t _ := pathAct T n ext t
  hact t _ := by
    by_cases h : 0 < t.1
    · exact ⟨_, (mem_pathAct T n ext t _).2 (Or.inr ⟨h, rfl⟩)⟩
    · have : t.1 = 0 := by omega
      obtain ⟨e, he⟩ := h0
      exact ⟨_, (mem_pathAct T n ext t _).2 (Or.inl ⟨e, by rw [this]; exact he, rfl⟩)⟩
  hext e := by
    obtain ⟨t, ht, he⟩ := hext e
    exact ⟨⟨t, ht⟩, ⟨0, hn t⟩, (mem_pathAct T n ext ⟨t, ht⟩ _).2 (Or.inl ⟨e, he, rfl⟩)⟩
end

/-- the external enzymes of a path with one shared enzyme: the shared one; the own enzyme of tier s for the tiers s in O; one more own enzyme of
tier 0 if E holds -/
abbrev Enz (T : ℕ) (O : ℕ → Prop) (E : Prop) : Type := Unit ⊕ {s : Fin T // O s} ⊕ {_x : Unit // E}
noncomputable instance (T : ℕ) (O : ℕ → Prop) (E : Prop) : Fintype (Enz T O E) := Fintype.ofFinite _

open Classical in
/-- the enzymes of tier t; the shared one acts on the tiers in S -/
noncomputable def extS (T : ℕ) (S O : ℕ → Prop) (E : Prop) (t : ℕ) : Finset (Enz T O E) := univ.filter fun e => match e with
  | .inl _ => S t
  | .inr (.inl s) => s.1.1 = t
  | .inr (.inr _) => t = 0

/-- **a path with one shared enzyme**: T tiers of n t sites; the enzymes of tier t are the top form of tier t - 1 (t > 0), the shared enzyme (S t), an own
enzyme (O t) and, for t = 0, one more own enzyme (E).  All steps are reversible, so kinases and phosphatases are the same kind of object -/
noncomputable def shared (T : ℕ) (S O : ℕ → Prop) (E : Prop) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (hT : 0 < T) (hS : ∃ t < T, S t) (h0 : S 0 ∨ O 0) : Arch (Fin T) (Enz T O E) :=
  path T n (extS T S O E) hn
    (h0.elim (fun h => ⟨.inl (), by simp [extS, h]⟩) (fun h => ⟨.inr (.inl ⟨⟨0, hT⟩, h⟩), by simp [extS]⟩))
    (fun e => match e with
      | .inl _ => hS.imp fun t h => ⟨h.1, by simp [extS, h.2]⟩
      | .inr (.inl s) => ⟨s.1.1, s.1.2, by simp [extS]⟩
      | .inr (.inr _) => ⟨0, hT, by simp [extS]⟩)

/-- Theorems 18, 19, 20: the phosphatase is shared by all T tiers; tier 0 has a kinase -/
noncomputable abbrev net20 (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := shared T (fun _ => True) (fun _ => False) True n hn hT ⟨0, hT, trivial⟩ (.inl trivial)
/-- Theorems 21, 22: the kinase is shared by the tiers a < b; every tier has its phosphatase; tier 0 has its own kinase if a > 0 -/
noncomputable abbrev net22 (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) :=
  shared T (fun t => t = a ∨ t = b) (fun _ => True) (0 < a) n hn (by omega) ⟨b, hb, .inr rfl⟩ (.inr trivial)
/-- Theorem 23: the kinase is shared by all T tiers; every tier has its phosphatase -/
noncomputable abbrev net23 (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := shared T (fun _ => True) (fun _ => True) False n hn hT ⟨0, hT, trivial⟩ (.inl trivial)

/-- Theorems 5, 24, 25: 0 = the kinase, 1 = the phosphatase, both on all T tiers -/
def extKP : ℕ → Finset (Fin 2) := fun _ => {0, 1}
def netKP (T : ℕ) (hT : 0 < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) := path T n extKP hn ⟨0, by simp [extKP]⟩ (fun e => ⟨0, hT, by fin_cases e <;> simp [extKP]⟩)

/-- Theorem 13: the kinases of the two tiers of `net20 2` -/
noncomputable def kin2 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Fin 2 → (net20 2 two_pos n hn).Free := fun t => if t = 0 then .inl (.inr (.inr ⟨(), trivial⟩)) else .inr ⟨(0 : Fin 2), Fin.last _⟩
/-- the shared phosphatase -/
noncomputable def pho2 (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Fin 2 → (net20 2 two_pos n hn).Free := fun _ => .inl (.inl ())


/-! ## 4. The thresholds

  n 0, n 1, ... are the numbers of sites, L = T - 1 is the last tier. -/

noncomputable def root (B C : ℝ) : ℝ := (B + Real.sqrt (B ^ 2 + 4 * C)) / 2

/-- W* of Theorem 18: max (a, W_rr), a = n_down (n_up + 2) - 1, W_rr the largest root of
W² - (n_up - 1)(n_down + 2) W - (2 n_up - 1)(n_down + 1) -/
noncomputable def W18 (nu nd : ℝ) : ℝ := max (nd * (nu + 2) - 1) (root ((nu - 1) * (nd + 2)) ((2 * nu - 1) * (nd + 1)))
/-- W* of Theorem 24: W_q is the largest root of W² - (n₀(n₁ + 2) - 2) W - (2 n₀(n₁ + 1) - 1) -/
noncomputable def W24 (n0 n1 : ℝ) : ℝ := max (n1 * (n0 + 2) - 1) (root (n0 * (n1 + 2) - 2) (2 * n0 * (n1 + 1) - 1))

/-- q t, pp t: the largest s (negative) and u (positive) before a tier with both signs -/
noncomputable def qp (n : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (n 0, 0)
  | t + 1 => (max (n (t + 1) * ((qp n t).1 + 2)) ((n (t + 1) + 1) * (qp n t).2), (n (t + 1) + 1) * (qp n t).1 + 2 * n (t + 1))
/-- the value at the first tier with both signs, plus 1 -/
noncomputable def pv (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => n 0
  | t + 1 => max (n (t + 1) * ((qp n t).1 + 2)) (n (t + 1) * (qp n t).2)
/-- the values of the words of (f | g m)* on the tiers 1 .. t -/
inductive WordA (n : ℕ → ℝ) : ℕ → ℝ → Prop
  | nil : WordA n 0 (n 0)
  | f {t v} : WordA n t v → WordA n (t + 1) (n (t + 1) * (v + 2))
  | gm {t v} : WordA n t v → WordA n (t + 2) ((n (t + 2) + 1) * ((n (t + 1) + 1) * v + 2 * n (t + 1)))

/-- the values of the words P of Theorem 20: empty, or (f | g m)* (f | g f₀) -/
inductive WordP (n : ℕ → ℝ) : ℕ → ℝ → Prop
  | nil : WordP n 0 (n 0)
  | f {t v} : WordA n t v → WordP n (t + 1) (n (t + 1) * (v + 2))
  | gf {t v} : WordA n t v → WordP n (t + 2) (n (t + 2) * ((n (t + 1) + 1) * v + 2 * n (t + 1)))

/-- alternating signs through the last k tiers, from the value x of the right sign at tier t -/
noncomputable def alt (n : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => x
  | k + 1, t, x => alt n k (t + 1) ((n (t + 1) + 1) * x + if k % 2 = 1 then 2 * n (t + 1) else 0)
/-- ∏ (n_j + 1) over the k tiers after tier t -/
noncomputable def pr (n : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, t => (n (t + 1) + 1) * pr n k (t + 1)
/-- the largest root of (W - K)(W - e) = D -/
noncomputable def root2 (K e D : ℝ) : ℝ := (K + e + Real.sqrt ((K - e) ^ 2 + 4 * D)) / 2

/-- **W\* of Theorem 20** for the tiers 0 .. L: the maximum over the tier t of the first tier with both signs of the linear form
alt (L - t) t (pv t - 1); for odd L (an even number of tiers) also the root R_T of (W - K)(W - n₀ + 1) = n₀² ∏ (n_j + 1),
K = alt L 0 (n₀ - 1).  In the words of the paper: pv t is the value of the best word in (f | g m)*(f | g f₀), then d, then (m | ε)(g m)*. -/
noncomputable def W20 (n : ℕ → ℝ) (L : ℕ) : ℝ :=
  max ((range (L + 1)).sup' ⟨0, by simp⟩ (fun t => alt n (L - t) t (pv n t - 1))) (if L % 2 = 1 then root2 (alt n L 0 (n 0 - 1)) (n 0 - 1) (n 0 ^ 2 * pr n L 0) else 0)

/-! ### Flux directions and affinities, for networks with two enzymes per tier: the kinase K t and the phosphatase F t -/

section
variable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- no net flux of a kinase runs backwards (the complexes with the kinase of their tier: binding of the low form is at least as fast as its release) -/
def Arch.NonnegFlux (K : τ → A.Free) (k : A.Re → ℝ) (x : A.Sp → ℝ) : Prop := ∀ c : A.Cpx, A.enz c = K c.1 → A.net.rate k x (c, 1) ≤ A.net.rate k x (c, 0)
/-- all net fluxes of the kinases run forward -/
def Arch.PosFlux (K : τ → A.Free) (k : A.Re → ℝ) (x : A.Sp → ℝ) : Prop := ∀ c : A.Cpx, A.enz c = K c.1 → A.net.rate k x (c, 1) < A.net.rate k x (c, 0)
/-- every step has the affinity η: around the cycle low form -kinase-> high form -phosphatase-> low form the product of the rate constants forward is
e^η times the product backward -/
def Arch.Affinity (K F : τ → A.Free) (η : ℝ) (k : A.Re → ℝ) : Prop := ∀ c c' : A.Cpx, A.enz c = K c.1 → A.enz c' = F c'.1 → A.low c = A.low c' →
  k (c, 0) * k (c, 2) * (k (c', 1) * k (c', 3)) = Real.exp η * (k (c, 1) * k (c, 3) * (k (c', 0) * k (c', 2)))
end

/-! ### Three kinds of modules -/

section
variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε)

/-- two tiers with the same two enzymes e, p on every step -/
structure Arch.Twins (t t' : τ) (e p : A.Free) : Prop where
  ne : t ≠ t'
  act : ∀ i, A.act t i = {e, p}
  act' : ∀ i, A.act t' i = {e, p}
  laws : A.lw e ≠ A.lw p
  out : A.lw e ≠ .inr t ∧ A.lw e ≠ .inr t' ∧ A.lw p ≠ .inr t ∧ A.lw p ≠ .inr t'

/-- a run of tiers s 0, .., s L with one phosphatase p: the kinase of s 0 is e, the kinase of s (t + 1) is the top form of s t -/
structure Arch.SharedRun (L : ℕ) (s : ℕ → τ) (e p : A.Free) : Prop where
  inj : ∀ t ≤ L, ∀ t' ≤ L, s t = s t' → t = t'
  first : ∀ i, A.act (s 0) i = {e, p}
  next : ∀ t < L, ∀ i, A.act (s (t + 1)) i = {.inr ⟨s t, Fin.last _⟩, p}
  laws : A.lw e ≠ A.lw p
  out : ∀ t ≤ L, A.lw e ≠ .inr (s t) ∧ A.lw p ≠ .inr (s t)

/-- the modules that are safe at loading 1/W: a tier of at most W + 1 sites with any enzymes, twins with n + n' ≤ W + 1, a run with one phosphatase and W* ≤ W (Theorem 20) -/
inductive Arch.Module (W : ℝ) : Finset τ → Prop
  | tier (t) : (∀ i k, Sum.inr ⟨t, k⟩ ∉ A.act t i) → (A.n t : ℝ) - 1 ≤ W → Arch.Module W {t}
  | twins (t t' e p) : A.Twins t t' e p → (A.n t : ℝ) + A.n t' - 1 ≤ W → Arch.Module W {t, t'}
  | run (L s e p) : 1 ≤ L → A.SharedRun L s e p → W20 (fun t => A.n (s t)) L ≤ W → Arch.Module W ((range (L + 1)).image s)

/-- some module has the threshold W -/
inductive Arch.Attains (W : ℝ) : Prop
  | tier (t e p) : (∀ i, A.act t i = {e, p}) → A.lw e ≠ A.lw p → A.lw e ≠ .inr t → A.lw p ≠ .inr t → (A.n t : ℝ) - 1 = W → Arch.Attains W
  | twins (t t' e p) : A.Twins t t' e p → (A.n t : ℝ) + A.n t' - 1 = W → Arch.Attains W
  | run (L s e p) : 1 ≤ L → A.SharedRun L s e p → W20 (fun t => A.n (s t)) L = W → Arch.Attains W
end

/-- W* of Theorem 21 -/
noncomputable def W21 (nA nB : ℝ) : ℝ := max (nB * (nA + 2) - 1) (nA * (nB + 2) - 1)

/-- K_i of the paper on the span a .. b: n_i (∏_{j ≠ i} (n_j + 1) + ε) - 1, with ε = 1 for an even number of tiers in the span and 0 for an odd one -/
noncomputable def K22 (n : ℕ → ℝ) (a b i : ℕ) : ℝ := n i * (∏ j ∈ (Icc a b).erase i, (n j + 1) + if (b - a) % 2 = 1 then 1 else 0) - 1
/-- **W\* of Theorem 22** for T tiers: K_i on the span and n_t - 1 outside -/
noncomputable def W22 (n : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (a b : ℕ) : ℝ :=
  (range T).sup' ⟨0, mem_range.2 hT⟩ (fun i => if a ≤ i ∧ i ≤ b then K22 n a b i else n i - 1)

/-- B_t of the paper: B_0 = n_0, B_t = (n_t + 1) B_{t-1} + c_t n_t, c_t = 2 for odd t and 1 for even t -/
noncomputable def BB (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => n 0
  | t + 1 => (n (t + 1) + 1) * BB n t + if t % 2 = 0 then 2 * n (t + 1) else n (t + 1)
/-- B_{i-1}, with B_{-1} = 0 -/
noncomputable def Bp (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => BB n i
/-- A_t of the paper for k = L - t: the sum of n_j P_{j+1} over j > t with j ≡ L - 1 (mod 2) -/
noncomputable def AA (n : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => AA n k (t + 1) + if k % 2 = 1 then n (t + 1) * pr n k (t + 1) else 0
/-- the largest root of X² - b X + c -/
noncomputable def rt (b c : ℝ) : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
/-- K_i of the paper: for an even number of tiers (L odd) and even i the largest root of (W + 1)(W - n_i ((B_{i-1} + 1) P_{i+1} + 1) - A_i + 1) + n_i A_i,
otherwise n_i (B_{i-1} + 1 + [i odd]) P_{i+1} + A_i - 1 -/
noncomputable def KK (n : ℕ → ℝ) (L i : ℕ) : ℝ :=
  if L % 2 = 1 ∧ i % 2 = 0 then rt (n i * ((Bp n i + 1) * pr n (L - i) i + 1) + AA n (L - i) i) (n i * AA n (L - i) i) - 1
  else n i * (Bp n i + 1 + if i % 2 = 1 then 1 else 0) * pr n (L - i) i + AA n (L - i) i - 1
/-- **W\\* of Theorem 23** -/
noncomputable def W23 (n : ℕ → ℝ) (L : ℕ) : ℝ := (range (L + 1)).sup' ⟨0, by simp⟩ (KK n L)

/-- **W\\* of Corollary 27**: a run of tiers a .. a + L with one phosphatase in a path of T tiers; the other tiers t have the threshold n_t - 1 -/
noncomputable def W27 (n : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (a L : ℕ) : ℝ :=
  (range T).sup' ⟨0, mem_range.2 hT⟩ (fun t => if a ≤ t ∧ t ≤ a + L then W20 (fun u => n (a + u)) L else n t - 1)
/-- W_rev of Theorem 14: the largest root of W² - 3 (n - 1) W - 2 (2 n - 1) -/
noncomputable def Wrev (n : ℝ) : ℝ := root (3 * (n - 1)) (2 * (2 * n - 1))

/-- Corollary 27: the phosphatase is shared by the tiers a .. a + L of a path of T tiers; every other tier has its own one -/
noncomputable abbrev net27 (T a L : ℕ) (h : a + L < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) :=
  shared T (fun t => a ≤ t ∧ t ≤ a + L) (fun t => ¬ (a ≤ t ∧ t ≤ a + L)) True n hn (by omega) ⟨a, by omega, le_rfl, Nat.le_add_right _ _⟩ (em _)

/-- Proposition 11, parallel cycles: tier 0 has the enzymes 0, 2 and tier 1 the enzymes 1, 2 -/
def netPar (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Arch (Fin 2) (Fin 3) where
  n t := n t
  hn t := hn t
  act t _ := if t = 0 then {.inl 0, .inl 2} else {.inl 1, .inl 2}
  hact t _ := by split_ifs <;> exact ⟨_, mem_insert_self _ _⟩
  hext e := by fin_cases e <;> [exact ⟨0, ⟨0, hn 0⟩, by simp⟩; exact ⟨1, ⟨0, hn 1⟩, by simp⟩; exact ⟨0, ⟨0, hn 0⟩, by simp⟩]

/-- Proposition 11, siblings: tier 0 has the enzymes 0, 1; its top form drives the tiers 1 and 2, which share the enzyme 2 -/
def netSib (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Arch (Fin 3) (Fin 3) where
  n t := n t
  hn t := hn t
  act t _ := if t = 0 then {.inl 0, .inl 1} else {.inr ⟨0, Fin.last _⟩, .inl 2}
  hact t _ := by split_ifs <;> exact ⟨_, mem_insert_self _ _⟩
  hext e := by fin_cases e <;> [exact ⟨0, ⟨0, hn 0⟩, by simp⟩; exact ⟨0, ⟨0, hn 0⟩, by simp⟩; exact ⟨1, ⟨0, hn 1⟩, by simp⟩]

end EL.Gen

/-! ### The forms of Theorem 25 -/

namespace EL.Path
open Finset

section
variable (n : ℕ → ℝ)

/-- the paper's pr(a, b - 1) -/
def prI (a b : ℕ) : ℝ := ∏ u ∈ Ico a b, (n u + 1)

/-- Π_i = pr(0, i - 1) -/
def Pi (i : ℕ) : ℝ := prI n 0 i

/-- d_0 = 0, d_{i+1} = (n_i + 1) d_i + (-1)^i -/
def d : ℕ → ℝ
  | 0 => 0
  | i + 1 => (n i + 1) * d i + (-1) ^ i

/-- c_i = Π_i - d_i -/
def c (i : ℕ) : ℝ := Pi n i - d n i

/-- the largest root in z = W + 1 of z^2 - β z + (δ - β) (the real part when there is no real root) -/
noncomputable def zstar (β δ : ℝ) : ℝ := (β + Real.sqrt (β ^ 2 + 4 * β - 4 * δ)) / 2

/-- the largest root W of Q -/
noncomputable def Wstar (β δ : ℝ) : ℝ := zstar β δ - 1

/-- W* of a nonempty family of forms: the largest of their largest roots -/
noncomputable def WstarL (f0 : ℝ × ℝ) (fs : List (ℝ × ℝ)) : ℝ :=
  fs.foldr (fun f m => max (Wstar f.1 f.2) m) (Wstar f0.1 f0.2)
end

section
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
end
end EL.Path

/-! ## 5. The statements

  `Exact W`: at loadings ≤ 1/W every positive steady state has the stable sign, and at every larger loading some positive steady state has a
  positive real eigenvalue. -/

namespace EL.Statement
open EL.Gen Finset EL.Network

/-- the numbers of sites as real numbers -/
abbrev r (n : ℕ → ℕ) : ℕ → ℝ := fun t => n t

/-- the n-site cycle -/
def T5 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), 2 ≤ n 0 → (netKP 1 one_pos n hn).Exact ((n 0 : ℝ) - 1)
/-- composition: a forest of tiers in which every external enzyme acts on one tier -/
def T7 : Prop := ∀ (τ ε : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (W : ℝ), 0 < W → (∀ t, (A.n t : ℝ) - 1 ≤ W) → A.Forest →
  (∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → t = t') → A.Safe (1 / W)
def T18 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net20 2 two_pos n hn).Exact (W18 (n 0) (n 1))
def T19 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net20 3 three_pos n hn).Exact
  (max (max ((n 2 + 1) * ((n 0 + 1) * (n 1 + 1) - 2)) ((n 2 + 1) * (n 1 * (n 0 + 2) - 1)))
    (max (n 2 * ((n 0 + 2) * (n 1 + 1) - 2) - 1) (n 2 * ((n 0 + 2) * n 1 + 2) - 1)) : ℝ)
def T20 : Prop := ∀ (L : ℕ) (_ : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net20 (L + 1) L.succ_pos n hn).Exact (W20 (r n) L)
/-- the words of Theorem 20: `pv n t` in `W20` is the largest value of a word P on the tiers 0 .. t -/
def T20W : Prop := ∀ n : ℕ → ℝ, (∀ t, 1 ≤ n t) → ∀ t, IsGreatest {v | WordP n t v} (pv n t)
def T21 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net22 2 0 1 one_pos one_lt_two n hn).Exact (W21 (n 0) (n 1))
def T22 : Prop := ∀ (T a b : ℕ) (hab : a < b) (hb : b < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net22 T a b hab hb n hn).Exact (W22 (r n) T (by omega) a b)
def T23 : Prop := ∀ (L : ℕ) (_ : 1 ≤ L) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net23 (L + 1) L.succ_pos n hn).Exact (W23 (r n) L)
def T24 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (netKP 2 two_pos n hn).Exact (W24 (n 0) (n 1))
def T25 : Prop := ∀ (T : ℕ) (hT : 3 ≤ T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (netKP T (by omega) n hn).Exact (EL.Path.WstarT (r n) T)


/-! ### Consequences and further statements of the paper -/

/-- some positive steady state with all loadings ≤ lam, with the property P, has a positive real eigenvalue -/
def Unstable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (lam : ℝ) (P : (A.Re → ℝ) → (A.Sp → ℝ) → Prop) : Prop :=
  ∃ k x, A.net.PosSteadyState k x ∧ P k x ∧ A.LoadLE x lam ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ v : A.Sp → ℝ, v ≠ 0 ∧ (A.net.jac k x).mulVec v = μ • v
/-- every positive steady state with all loadings ≤ lam and the property P has the stable sign -/
def Stable {τ ε : Type} [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (lam : ℝ) (P : (A.Re → ℝ) → (A.Sp → ℝ) → Prop) : Prop :=
  ∀ k x, A.net.PosSteadyState k x → P k x → A.LoadLE x lam → StableSign (A.net.jac k x) A.net.rank

/-- the hypotheses can be satisfied: every network has positive steady states with all loadings ≤ 1/W; every path of tiers is a forest and feed-forward -/
def Sat : Prop := (∀ (τ ε : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (W : ℝ), 0 < W → ∃ k x, A.net.PosSteadyState k x ∧ A.LoadLE x (1 / W)) ∧
  ∀ (ε : Type) [Fintype ε] [DecidableEq ε] (T : ℕ) (n : ℕ → ℕ) (ext : ℕ → Finset ε) (hn : ∀ t, 1 ≤ n t) (h0 : (ext 0).Nonempty) (hext : ∀ e, ∃ t < T, e ∈ ext t),
    (path T n ext hn h0 hext).Forest ∧ (path T n ext hn h0 hext).Feedforward

/-- determinant factorization, for any network: w one-way fluxes, E = S diag(w) ν the matrix of the tangent equations, L independent laws, R independent solutions of
E z = 0, as many as laws.  κ does not depend on the state x -/
def T1 : Prop := ∀ (σ ρ : Type) [Fintype σ] [Fintype ρ] [DecidableEq σ] (N : RNetwork σ ρ) (w : ρ → ℝ) (m : ℕ) (L : Matrix (Fin m) σ ℝ) (R : Matrix σ (Fin m) ℝ),
  LinearIndependent ℝ L.row → LinearIndependent ℝ R.col → L * N.stoich = 0 → N.stoich * (Matrix.of fun r t => w r * N.reactant r t) * R = 0 →
  (N.stoich * (Matrix.of fun r t => w r * N.reactant r t)).rank = N.rank → N.rank + m = Fintype.card σ →
  ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (k : ρ → ℝ) (x : σ → ℝ), (∀ s, 0 < x s) → N.rate k x = w → er (N.jac k x) N.rank * ∏ s, x s = κ * (L * Matrix.diagonal x * R).det
/-- the rank condition of T1 holds for every feed-forward network and all positive one-way fluxes, steady or not; there is one law per external enzyme and one per tier -/
def T1R : Prop := ∀ (τ ε : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε), A.Feedforward → ∀ w : A.Re → ℝ, (∀ r, 0 < w r) →
  (A.net.stoich * (Matrix.of fun r t => w r * A.net.reactant r t)).rank = A.net.rank ∧ A.net.rank + (Fintype.card ε + Fintype.card τ) = Fintype.card A.Sp
/-- Theorem 5, the last sentence: with the kinase clamped a phosphatase loading ≤ 1/W is safe, W > 0, W ≥ n - 1 -/
def T5C : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (W : ℝ), 0 < W → (n 0 : ℝ) - 1 ≤ W → ∀ (k : (netKP 1 one_pos n hn).Re → ℝ) (x : _ → ℝ), ((netKP 1 one_pos n hn).clamp 0).PosSteadyState k x →
  (∑ c with (netKP 1 one_pos n hn).enz c = .inl 1, x ⟨.inr c, by simp⟩) / x ⟨.inl (.inl 1), by simp⟩ ≤ 1 / W → StableSign (((netKP 1 one_pos n hn).clamp 0).jac k x) ((netKP 1 one_pos n hn).clamp 0).rank
/-- Theorem 18, the crossover: W_rr > a if and only if 2 n₀ ≥ 3 n₁ -/
def T18X : Prop := ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ((m : ℝ) * (n + 2) - 1 < root (((n : ℝ) - 1) * (m + 2)) ((2 * n - 1) * (m + 1)) ↔ 3 * m ≤ 2 * n)
/-- the dual cycle and the 3-site cycle -/
def P4 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (n 0 = 2 → (netKP 1 one_pos n hn).Exact 1) ∧ (n 0 = 3 → (netKP 1 one_pos n hn).Exact 2)
/-- the n-site cycle with the affinity η on every step -/
def C6 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (η : ℝ), 0 < η →
  (1 < n 0 * Real.tanh (η / 4) → Stable (netKP 1 one_pos n hn) (1 / (n 0 * Real.tanh (η / 4) - 1)) (fun k _ => (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k) ∧
    ∀ lam, 1 / (n 0 * Real.tanh (η / 4) - 1) < lam → Unstable (netKP 1 one_pos n hn) lam (fun k _ => (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k)) ∧
  (n 0 * Real.tanh (η / 4) ≤ 1 → ∀ lam, 0 < lam → Stable (netKP 1 one_pos n hn) lam (fun k _ => (netKP 1 one_pos n hn).Affinity (fun _ => .inl 0) (fun _ => .inl 1) η k))
/-- a phosphatase shared off a common path, cycles of any size: parallel cycles do not lower the threshold; for siblings it is max (n₀ - 1) (n₁ + n₂ - 1) -/
def P11 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (∀ W : ℝ, 0 < W → (n 0 : ℝ) - 1 ≤ W → (n 1 : ℝ) - 1 ≤ W → (netPar n hn).Safe (1 / W)) ∧
  (netSib n hn).Exact (max ((n 0 : ℝ) - 1) (n 1 + n 2 - 1))
/-- composition: parts with a certificate at 1/W that are joined one after the other, each time at one species -/
def T12 : Prop := ∀ (τ ε : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (W : ℝ), 0 < W → A.Assembled (A.Cert W) univ → A.Safe (1 / W)
/-- composition of the modules above; the threshold is exact if the network is connected and W is the threshold of one module -/
def T12M : Prop := ∀ (τ ε : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] (A : Arch τ ε) (W : ℝ), 0 < W → A.Assembled (A.Module W) univ →
  A.Safe (1 / W) ∧ (A.Connected → A.Attains W → A.Exact W)
/-- the same in the words of the paper: the graph of the modules is a forest, every external enzyme acts in one module only.  With one tier per module this is Theorem 7, with one run
Corollary 27 -/
def T12F : Prop := ∀ (τ ε B : Type) [Fintype τ] [Fintype ε] [DecidableEq τ] [DecidableEq ε] [DecidableEq B] (A : Arch τ ε) (β : τ → B) (W : ℝ), 0 < W → A.ModuleForest β →
  (∀ e t t' i i', Sum.inl e ∈ A.act t i → Sum.inl e ∈ A.act t' i' → β t = β t') → (∀ t, A.Module W (univ.filter fun u => β u = β t)) →
  A.Safe (1 / W) ∧ (A.Connected → A.Attains W → A.Exact W)
/-- forward fluxes, all sizes: the threshold is exactly 1/a, a = n₁ (n₀ + 2) - 1 (the unsafe side is the theorem of the paper) -/
def T13 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), Stable (net20 2 two_pos n hn) (1 / ((n 1 : ℝ) * (n 0 + 2) - 1)) ((net20 2 two_pos n hn).NonnegFlux (kin2 n hn)) ∧
  ∀ lam, 1 / ((n 1 : ℝ) * (n 0 + 2) - 1) < lam → Unstable (net20 2 two_pos n hn) lam ((net20 2 two_pos n hn).PosFlux (kin2 n hn))
def T14 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), ∀ lam, 1 / Wrev (n 0) < lam → Unstable (net20 2 two_pos n hn) lam (fun _ _ => True)
/-- the thresholds of Propositions 15, 16 and 17 (Tables 1 and 3) -/
def P17 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), ∀ p ∈ ([(1, 1, 2), (1, 2, 5), (1, 3, 8), (1, 4, 11), (2, 1, (3 + √33) / 2), (2, 2, 7), (2, 3, 11), (2, 4, 15), (3, 1, 3 + √19), (3, 2, 4 + √31), (3, 3, 14),
  (4, 1, (9 + √137) / 2), (4, 2, 6 + √57), (5, 1, 6 + √54), (5, 2, 8 + √91)] : List (ℕ × ℕ × ℝ)), n 0 = p.1 → n 1 = p.2.1 → (net20 2 two_pos n hn).Exact p.2.2
/-- the MAPK cascade 1, 2, 2: one phosphatase on the last two tiers, or on the first two -/
def C26 : Prop := ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), n 0 = 1 → n 1 = 2 → n 2 = 2 → (net27 3 1 1 (by norm_num) n hn).Exact 7 ∧ (net27 3 0 1 (by norm_num) n hn).Exact 5
def C27 : Prop := ∀ (T a L : ℕ) (_ : 1 ≤ L) (h : a + L < T) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), (net27 T a L h n hn).Exact (W27 (r n) T (by omega) a L)

/-- **everything that is proved here** -/
def All : Prop := Sat ∧ T5 ∧ T7 ∧ T18 ∧ T19 ∧ T20 ∧ T20W ∧ T21 ∧ T22 ∧ T23 ∧ T24 ∧ T25 ∧ T1 ∧ T1R ∧ T5C ∧ T18X ∧ P4 ∧ C6 ∧ P11 ∧ T12 ∧ T12M ∧ T12F ∧ T13 ∧ T14 ∧ P17 ∧ C26 ∧ C27
end EL.Statement
