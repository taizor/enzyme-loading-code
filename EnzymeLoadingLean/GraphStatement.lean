/-
  **Statements about any pattern of enzyme sharing** (not in the paper).  Together with sections 1 and 2 of `Statement.lean` this file contains every definition that is
  needed to read them; `EL.graphs` (`Graph.lean`) proves them.
-/
import EnzymeLoadingLean.Statement

namespace EL.Gen
open Finset EL.Network

section
variable {τ ε : Type} [DecidableEq τ] [DecidableEq ε]

/-- every tier t has the two enzymes e t, p t; their laws are different, and they are not the laws of tiers -/
structure Arch.Edges (A : Arch τ ε) (e p : τ → A.Free) : Prop where
  act : ∀ t i, A.act t i = {e t, p t}
  ne : ∀ t, e t ≠ p t
  inj : ∀ f g : A.Free, (∃ t, f = e t ∨ f = p t) → (∃ t, g = e t ∨ g = p t) → A.lw f = A.lw g → f = g
  out : ∀ t t', A.lw (e t) ≠ .inr t' ∧ A.lw (p t) ≠ .inr t'

/-- a circuit: k ≥ 2 different tiers t 0, .., t (k-1) and k different enzymes c 0, .., c (k-1), c k = c 0; the tier t i has the enzymes c i and c (i+1) -/
structure Arch.Ring (A : Arch τ ε) (k : ℕ) (c : ℕ → A.Free) (t : ℕ → τ) : Prop where
  two : 2 ≤ k
  act : ∀ i < k, ∀ j, A.act (t i) j = {c i, c (i + 1)}
  last : c k = c 0
  injt : ∀ i < k, ∀ j < k, t i = t j → i = j
  injc : ∀ i < k, ∀ j < k, c i = c j → i = j

/-- the factor of a tier with n sites; s: its enzymes have the same sign -/
noncomputable def rho (n ω : ℝ) (s : Prop) [Decidable s] : ℝ := if s then (ω + n) / (n + 1) else (ω - n) / n

/-- the product around a circuit; S: the tiers whose enzymes have the same sign -/
noncomputable def ringProd (A : Arch τ ε) (k : ℕ) (t : ℕ → τ) (S : Finset ℕ) (ω : ℝ) : ℝ := ∏ i ∈ range k, rho (A.n (t i)) ω (i ∈ S)

/-- the critical numbers ω = W + 1: the size of a tier, or a root of "product = 1" on a circuit with an even number (≠ 0) of tiers outside S -/
def Arch.Crit (A : Arch τ ε) (ω : ℝ) : Prop := (∃ t, (A.n t : ℝ) = ω) ∨
  ∃ k c t, A.Ring k c t ∧ ∃ S ⊆ range k, S.card % 2 = k % 2 ∧ S ≠ range k ∧ (∀ i < k, i ∉ S → (A.n (t i) : ℝ) ≤ ω) ∧ ringProd A k t S ω = 1

/-- the total amount of the substrate of tier t: its forms and its complexes -/
noncomputable def Arch.substrateTotal [Fintype τ] (A : Arch τ ε) (x : A.Sp → ℝ) (t : τ) : ℝ := ∑ k, x (.inl (.inr ⟨t, k⟩)) + ∑ c : A.Cpx, if c.1 = t then x (.inr c) else 0

/-- the total amount of the enzyme f: free and bound -/
noncomputable def Arch.enzymeTotal [Fintype τ] (A : Arch τ ε) (x : A.Sp → ℝ) (f : A.Free) : ℝ := x (.inl f) + ∑ c ∈ A.cat f, x c
end

/-- m tiers, the enzymes 0 and 1 on all of them -/
def netSame (m : ℕ) (hm : 1 ≤ m) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Arch (Fin m) (Fin 2) where
  n t := n t
  hn t := hn t
  act _ _ := {.inl 0, .inl 1}
  hact _ _ := ⟨_, mem_insert_self _ _⟩
  hext e := ⟨⟨0, hm⟩, ⟨0, hn 0⟩, by fin_cases e <;> simp⟩

/-- the next number around the ring -/
def nxt {N : ℕ} (t : Fin N) : Fin N := ⟨(t + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt t.2)⟩

/-- N tiers and N enzymes in a ring: tier t has the enzymes t and t + 1, the last tier the enzymes N - 1 and 0 -/
def netRing (N : ℕ) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) : Arch (Fin N) (Fin N) where
  n t := n t
  hn t := hn t
  act t _ := {.inl t, .inl (nxt t)}
  hact _ _ := ⟨_, mem_insert_self _ _⟩
  hext e := ⟨e, ⟨0, hn e⟩, by simp⟩

/-- the roots for the ring; S: the tiers whose enzymes have the same sign -/
def ringRoots (N : ℕ) (n : ℕ → ℕ) : Set ℝ := {ω | ∃ S : Finset (Fin N), S.card % 2 = N % 2 ∧ S ≠ univ ∧ (∀ t, t ∉ S → (n t : ℝ) ≤ ω) ∧
  (∏ t ∈ univ \ S, (ω - n t) / n t) * ∏ t ∈ S, (ω + n t) / (n t + 1) = 1}
end EL.Gen

namespace EL.Statement
open Finset EL.Gen EL.Network

/-- any pattern of sharing, two enzymes on every tier: the safe loading is decided by the largest critical number ω.  It is exactly 1/(ω - 1); if ω = 1, every loading is safe -/
def Sharing : Prop := ∀ (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] [Nonempty τ] (A : Arch τ ε) (e p : τ → A.Free), A.Edges e p →
  ∃ ω, IsGreatest {ω | A.Crit ω} ω ∧ (∀ W, 0 < W → ω ≤ W + 1 → A.Safe (1 / W)) ∧ (A.Connected → 1 < ω → A.Exact (ω - 1))
/-- whatever the pattern is: if every tier has at most N sites, the loading 1/(2N - 1) is safe.  For two tiers with N sites and the same two enzymes it is the exact value (`SamePair`) -/
def AnyPattern : Prop := ∀ (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] (A : Arch τ ε) (e p : τ → A.Free), A.Edges e p → ∀ N : ℕ, (∀ t, A.n t ≤ N) → 1 ≤ N →
  A.Safe (1 / (2 * N - 1))
/-- no circuit (the graph is a forest): the largest tier decides; with one site per tier every loading is safe -/
def NoCircuit : Prop := ∀ (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] (A : Arch τ ε) (e p : τ → A.Free), A.Edges e p → (∀ k c t, ¬ A.Ring k c t) →
  ∀ W, 0 < W → (∀ t, (A.n t : ℝ) ≤ W + 1) → A.Safe (1 / W)
/-- a circuit of even length whose tiers all have the largest size N: 1/(2N - 1) is the exact value, whatever the length is.  If every tier has a kinase and a phosphatase, all circuits have even length -/
def EvenCircuit : Prop := ∀ (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] (A : Arch τ ε) (e p : τ → A.Free), A.Edges e p → A.Connected → ∀ N : ℕ, (∀ t, A.n t ≤ N) → 1 ≤ N →
  ∀ k c t, A.Ring k c t → k % 2 = 0 → (∀ i < k, A.n (t i) = N) → A.Exact (2 * N - 1)
/-- a safe loading 1/W in terms of total amounts: every steady state has the stable sign if for every enzyme the substrates on which it acts amount to at most 1/(W + 1) of the enzyme.
With `Sharing` the factor W + 1 can be the largest critical number (if it is > 1), with `AnyPattern` it can be 2N for every pattern -/
def Totals : Prop := ∀ (τ ε : Type) [DecidableEq τ] [DecidableEq ε] [Fintype τ] [Fintype ε] (A : Arch τ ε) (e p : τ → A.Free), A.Edges e p → ∀ W, 0 < W → A.Safe (1 / W) →
  ∀ (k : A.Re → ℝ) (x : A.Sp → ℝ), A.net.PosSteadyState k x →
  (∀ t₀, ∀ f ∈ ({e t₀, p t₀} : Finset A.Free), (W + 1) * (∑ t with f ∈ ({e t, p t} : Finset A.Free), A.substrateTotal x t) ≤ A.enzymeTotal x f) → StableSign (A.net.jac k x) A.net.rank
/-- m tiers with the same two enzymes: the two largest tiers a and b decide, W* = n_a + n_b - 1 -/
def SamePair : Prop := ∀ (m : ℕ) (hm : 1 ≤ m) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t) (a b : Fin m), a ≠ b → (∀ t t' : Fin m, t ≠ t' → n t + n t' ≤ n a + n b) →
  (netSame m hm n hn).Exact ((n a : ℝ) + n b - 1)
/-- a ring of N ≥ 2 enzymes and N tiers: W* + 1 is the largest root -/
def RingOfEnzymes : Prop := ∀ (N : ℕ), 2 ≤ N → ∀ (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ n t), ∃ ω, IsGreatest (ringRoots N n) ω ∧ (netRing N n hn).Exact (ω - 1)
def Graphs : Prop := Sharing ∧ AnyPattern ∧ Totals ∧ SamePair ∧ RingOfEnzymes ∧ NoCircuit ∧ EvenCircuit
end EL.Statement
