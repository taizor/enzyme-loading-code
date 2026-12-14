/-
  Phase 06 (A2-A4): the state space of the exterior transfer, the local exterior signs and the sign gauge.

  * States (A2): after a tier the state is e_I ⊗ e_J with I ⊆ {U_t, K, P} (laws) and J ⊆ {P_t, z_K, z_P} (rows) of equal
    size j (the degree count of EXTERIOR_TRANSFER_THEOREM.md), so 1 + 9 + 9 + 1 = 20 states.  Bits (k, p, u; z_k, z_p, pi)
    as in TIER_LETTER_DATABASE.json; numbering as in converter/tierdb_to_lean.py.
  * Local exterior signs (A3): on the ordered local basis prev < cur < K < P (laws; rows alike), the wedge of basis
    blades e_I ∧ e_J = wedgeSign I J · e_{I ∪ J} with wedgeSign the inversion count (Lemma S52); associativity, graded
    antisymmetry and e_i ∧ e_i = 0 are kernel-checked; the contraction of the leading element prev has no sign.
  * Sign gauge (A4): D(s) = (-1)^((j-1)(u+pi)) (TRANSFER_SIGN_GAUGE.md); conjugation D M D, its compatibility with
    products, words, and what survives at the ends (full words, prefixes, partial paths).
-/
import Mathlib

namespace EL.Transfer

/-! ### the 20 states -/

/-- the 20 states in the numbering of converter/tierdb_to_lean.py: (k, p, u, z_k, z_p, pi) -/
def stateList : List (Bool × Bool × Bool × Bool × Bool × Bool) := [
  (false, false, false, false, false, false),
  (false, false, true, false, false, true),  -- f
  (false, false, true, true, false, false),  -- e1
  (false, false, true, false, true, false),  -- e2
  (true, false, false, false, false, true),  -- c
  (true, false, false, true, false, false),  -- d1
  (true, false, false, false, true, false),  -- d2
  (false, true, false, false, false, true),  -- p
  (false, true, false, true, false, false),  -- q1
  (false, true, false, false, true, false),  -- q2
  (true, false, true, true, false, true),
  (true, false, true, false, true, true),
  (true, false, true, true, true, false),
  (false, true, true, true, false, true),
  (false, true, true, false, true, true),
  (false, true, true, true, true, false),
  (true, true, false, true, false, true),
  (true, true, false, false, true, true),
  (true, true, false, true, true, false),
  (true, true, true, true, true, true)]

/-- (k, p, u, z_k, z_p, pi) of state i -/
def stateBits (i : Fin 20) : Bool × Bool × Bool × Bool × Bool × Bool := stateList.getD i.val (false, false, false, false, false, false)

def bn (b : Bool) : Nat := if b then 1 else 0

/-- law degree k + p + u -/
def lawDeg (i : Fin 20) : Nat := let s := stateBits i; bn s.1 + bn s.2.1 + bn s.2.2.1
/-- row degree z_k + z_p + pi -/
def rowDeg (i : Fin 20) : Nat := let s := stateBits i; bn s.2.2.2.1 + bn s.2.2.2.2.1 + bn s.2.2.2.2.2

/-- the states are distinct -/
theorem stateBits_injective : Function.Injective stateBits := by decide

/-- every state has equal degrees on the law side and the row side -/
theorem degrees_equal : ∀ i, lawDeg i = rowDeg i := by decide

/-- **completeness**: every bit vector with equal degrees is a state (so there are exactly 20) -/
theorem states_complete : ∀ b : Bool × Bool × Bool × Bool × Bool × Bool,
    bn b.1 + bn b.2.1 + bn b.2.2.1 = bn b.2.2.2.1 + bn b.2.2.2.2.1 + bn b.2.2.2.2.2 → ∃ i, stateBits i = b := by decide

/-- the levels 0..3 have 1, 9, 9, 1 states -/
theorem level_counts : (List.finRange 20).map lawDeg = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] := by
  decide

/-- the initial state (0,0,1; 0,0,1) = f of Lemma S52 and the final state (1,1,1; 1,1,1) -/
def initial : Fin 20 := 1
def final : Fin 20 := 19
/-- the U states f, e1, e2 (level 1, u = 1) -/
def isU (i : Fin 20) : Bool := i == 1 || i == 2 || i == 3

theorem isU_spec : ∀ i, isU i = true ↔ (lawDeg i = 1 ∧ (stateBits i).2.2.1 = true) := by decide

/-! ### local exterior signs -/

/-- e_I ∧ e_J = wedgeSign I J · e_{I ∪ J} on the ordered basis Fin 4 (prev < cur < K < P; rows prev < cur < z_K < z_P):
0 if I, J meet, else (-1)^#{(i, j) ∈ I × J : j < i} (the inversion count of Lemma S52) -/
def wedgeSign (I J : Finset (Fin 4)) : Int :=
  if Disjoint I J then (-1) ^ ((I ×ˢ J).filter (fun p => p.2 < p.1)).card else 0

/-- e_i ∧ e_i = 0 -/
theorem wedge_self (i : Fin 4) : wedgeSign {i} {i} = 0 := by revert i; decide

/-- graded antisymmetry: e_I ∧ e_J = (-1)^{|I||J|} e_J ∧ e_I -/
theorem wedge_antisymm : ∀ I J : Finset (Fin 4), wedgeSign I J = (-1) ^ (I.card * J.card) * wedgeSign J I := by decide

/-- associativity of the signs: (e_I ∧ e_J) ∧ e_K = e_I ∧ (e_J ∧ e_K) -/
theorem wedge_assoc : ∀ I J K : Finset (Fin 4),
    wedgeSign I J * wedgeSign (I ∪ J) K = wedgeSign J K * wedgeSign I (J ∪ K) := by decide

/-- the empty blade is the unit -/
theorem wedge_unit : ∀ I : Finset (Fin 4), wedgeSign ∅ I = 1 ∧ wedgeSign I ∅ = 1 := by decide

/-- contraction of the leading element prev (= 0) of a blade containing it has no sign: prev is the smallest element,
so e_{I} = e_0 ∧ e_{I \ {0}} with sign +1 -/
theorem contract_leading : ∀ I : Finset (Fin 4), 0 ∈ I → wedgeSign {0} (I.erase 0) = 1 := by decide

/-- the bilinear wedge on coefficient functions over blades (the exterior algebra of the local 4-space in the basis of
blades) -/
def wedge (a b : Finset (Fin 4) → ℝ) (S : Finset (Fin 4)) : ℝ :=
  ∑ I : Finset (Fin 4), ∑ J : Finset (Fin 4), if I ∪ J = S then (wedgeSign I J : ℝ) * a I * b J else 0

/-- the basis blade e_I -/
def blade (I : Finset (Fin 4)) (S : Finset (Fin 4)) : ℝ := if S = I then 1 else 0

theorem wedge_blade (I J : Finset (Fin 4)) : wedge (blade I) (blade J) = fun S => if I ∪ J = S then (wedgeSign I J : ℝ) else 0 := by
  funext S
  unfold wedge blade
  rw [Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single J]
    · simp
    · intro J' _ hJ'; simp [hJ']
    · simp
  · intro I' _ hI'; simp [hI']
  · simp

/-! ### the sign gauge -/

/-- D(s) = (-1)^((j - 1)(u + pi)) -/
def gauge (i : Fin 20) : Int :=
  let s := stateBits i
  if (lawDeg i + 1) % 2 == 0 then 1 else (if (bn s.2.2.1 + bn s.2.2.2.2.2) % 2 == 0 then 1 else -1)

theorem gauge_sq : ∀ i, gauge i * gauge i = 1 := by decide

/-- D = -1 exactly at (0,1,1; 1,1,0), (1,0,1; 1,1,0), (1,1,0; 0,1,1), (1,1,0; 1,0,1) -/
theorem gauge_minus : ∀ i, gauge i = -1 ↔ (i = 12 ∨ i = 15 ∨ i = 17 ∨ i = 16) := by decide

/-- D = 1 on level 1 (so the U, K, P blocks are convention-free), at the initial and at the final state -/
theorem gauge_level1 : ∀ i, lawDeg i = 1 → gauge i = 1 := by decide
theorem gauge_ends : gauge initial = 1 ∧ gauge final = 1 := by decide

abbrev Mat := Matrix (Fin 20) (Fin 20) ℝ

/-- the diagonal gauge matrix -/
def Dg : Mat := Matrix.diagonal (fun i => (gauge i : ℝ))

theorem Dg_sq : Dg * Dg = 1 := by
  unfold Dg; rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; funext i
  have := gauge_sq i; exact_mod_cast this

/-- the letter in the convention of Theorem S53: D M D -/
def conj (M : Mat) : Mat := Dg * M * Dg

theorem conj_apply (M : Mat) (a b : Fin 20) : conj M a b = gauge a * gauge b * M a b := by
  unfold conj Dg
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

/-- conjugation is multiplicative (D² = 1) -/
theorem conj_mul (A B : Mat) : conj A * conj B = conj (A * B) := by
  unfold conj
  calc Dg * A * Dg * (Dg * B * Dg) = Dg * A * (Dg * Dg) * B * Dg := by simp only [Matrix.mul_assoc]
    _ = Dg * (A * B) * Dg := by rw [Dg_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **words**: the product of the S53 letters is the S53 form of the product -/
theorem conj_word (w : List Mat) : (w.map conj).prod = conj w.prod := by
  induction w with
  | nil => simp [conj, Dg_sq]
  | cons A w ih => simp [List.prod_cons, ih, conj_mul]

/-- **what survives at the ends**: the (a, b) entry of a word differs by D(a) D(b) between the conventions; full words
(initial → final) agree, prefixes (initial → s) and suffixes (s → final) differ by D(s) -/
theorem word_entry (w : List Mat) (a b : Fin 20) : (w.map conj).prod a b = gauge a * gauge b * w.prod a b := by
  rw [conj_word, conj_apply]

theorem full_word (w : List Mat) : (w.map conj).prod initial final = w.prod initial final := by
  rw [word_entry]; simp [gauge_ends.1, gauge_ends.2]

theorem prefix_word (w : List Mat) (s : Fin 20) : (w.map conj).prod initial s = gauge s * w.prod initial s := by
  rw [word_entry]; simp [gauge_ends.1]

/-- on level 1 the two conventions agree entrywise -/
theorem level1_entry (M : Mat) (a b : Fin 20) (ha : lawDeg a = 1) (hb : lawDeg b = 1) : conj M a b = M a b := by
  rw [conj_apply, gauge_level1 a ha, gauge_level1 b hb]; simp

end EL.Transfer
