/-
  Phase 24: three-tier pieces — the value through the cut levels, and the reduction to generator triples.
-/
import EnzymeLoadingLean.ShortK

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron

theorem prefix1_zero (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed 3 w) (k : Fin 20)
    (hk : (levN k.val : ℤ) ≠ lvl closed 3 w 1) : tierMat closed 3 N W w 0 (startSt closed) k = 0 := by
  have := prefix_support closed 3 N W w hv 1 (by norm_num) k hk
  simpa [prodFrom] using this

theorem prefix2_zero (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed 3 w) (j : Fin 20)
    (hj : (levN j.val : ℤ) ≠ lvl closed 3 w 2) :
    (tierMat closed 3 N W w 0 * tierMat closed 3 N W w 1) (startSt closed) j = 0 := by
  have := prefix_support closed 3 N W w hv 2 (by norm_num) j hj
  simpa [prodFrom] using this

theorem val3_eq (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) :
    val closed 3 N W w = (tierMat closed 3 N W w 0 * tierMat closed 3 N W w 1 * tierMat closed 3 N W w 2)
      (startSt closed) 19 := by
  unfold val; simp [prodFrom]

/-- the value of a three-tier word through levels l₁, l₂ at the cuts -/
theorem val3_proj (closed : Bool) (N : ℕ → ℕ) (W : ℝ) (w : ℕ → ℕ) (hv : Valid closed 3 w) (l1 l2 : ℕ)
    (hl1 : lvl closed 3 w 1 = l1) (hl2 : lvl closed 3 w 2 = l2) :
    val closed 3 N W w = (tierMat closed 3 N W w 0 * Pr l1 * tierMat closed 3 N W w 1 * Pr l2 *
      tierMat closed 3 N W w 2) (startSt closed) 19 := by
  rw [val3_eq, proj_entry, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with hj
  · congr 1
    rw [proj_entry, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hk
    · rfl
    · rw [prefix1_zero closed N W w hv k (by rw [hl1]; exact_mod_cast hk), zero_mul]
  · rw [prefix2_zero closed N W w hv j (by rw [hl2]; exact_mod_cast hj), zero_mul]

theorem lvl_cases (closed : Bool) (w : ℕ → ℕ) (c : ℕ) (h0 : lvl closed 3 w c ≠ 0) (h3 : lvl closed 3 w c ≠ 3) :
    (∃ l : ℕ, (l = 1 ∨ l = 2) ∧ lvl closed 3 w c = l) ∨ ∀ k : Fin 20, (levN k.val : ℤ) ≠ lvl closed 3 w c := by
  by_cases h : ∃ l : ℕ, (l = 1 ∨ l = 2) ∧ lvl closed 3 w c = l
  · exact Or.inl h
  · right; push Not at h; intro k hk
    have := levN_le k.val
    rcases (show levN k.val = 0 ∨ levN k.val = 1 ∨ levN k.val = 2 ∨ levN k.val = 3 by omega) with e | e | e | e <;>
      rw [e] at hk
    · exact h0 (by rw [← hk]; rfl)
    · exact h 1 (Or.inl rfl) hk.symm
    · exact h 2 (Or.inr rfl) hk.symm
    · exact h3 (by rw [← hk]; rfl)

/-- **a connected three-tier word** is ≥ 0 when every generator triple through levels 1, 2 is -/
theorem piece3 (closed : Bool) (N : ℕ → ℕ) (hN : ∀ u, 1 ≤ N u) (W : ℝ)
    (hW0 : 2 * (N 0 : ℝ) - 1 ≤ W) (hW1 : 2 * (N 1 : ℝ) - 1 ≤ W) (hW2 : 2 * (N 2 : ℝ) - 1 ≤ W)
    (hgen : ∀ g0 ∈ gensOf (tierType closed 3 0), ∀ g1 ∈ gensOf 1, ∀ g2 ∈ gensOf 2, ∀ l1 l2 : ℕ,
      (l1 = 1 ∨ l1 = 2) → (l2 = 1 ∨ l2 = 2) →
      0 ≤ (mat (letterOf (tierType closed 3 0) g0) (N 0) W * Pr l1 * mat (letterOf 1 g1) (N 1) W * Pr l2 *
        mat (letterOf 2 g2) (N 2) W) (startSt closed) 19)
    (w : ℕ → ℕ) (hv : Valid closed 3 w) (hc : Connected closed 3 w) : 0 ≤ val closed 3 N W w := by
  have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN 0
  have h1 : (1 : ℝ) ≤ N 1 := by exact_mod_cast hN 1
  have h2 : (1 : ℝ) ≤ N 2 := by exact_mod_cast hN 2
  have ht0 : tierType closed 3 0 < 3 := tierType_lt closed 3 0
  have ht1 : tierType closed 3 1 = 1 := by simp [tierType]
  have ht2 : tierType closed 3 2 = 2 := by simp [tierType]
  obtain ⟨c10, c13⟩ := hc 1 le_rfl (by norm_num)
  obtain ⟨c20, c23⟩ := hc 2 (by norm_num) (by norm_num)
  have e0 : tierMat closed 3 N W w 0 = mat (letterOf (tierType closed 3 0) (w 0)) (N 0) W := rfl
  have e1 : tierMat closed 3 N W w 1 = mat (letterOf 1 (w 1)) (N 1) W := by simp only [tierMat, letAt, ht1]
  have e2 : tierMat closed 3 N W w 2 = mat (letterOf 2 (w 2)) (N 2) W := by simp only [tierMat, letAt, ht2]
  rcases lvl_cases closed w 2 c20 c23 with ⟨l2, hl2, hl2e⟩ | hz2
  · rcases lvl_cases closed w 1 c10 c13 with ⟨l1, hl1, hl1e⟩ | hz1
    · rw [val3_proj closed N W w hv l1 l2 hl1e hl2e, e0, e1, e2]
      have hF := letter_inCone _ ht0 (w 0) (by rw [← countOf_eq _ ht0]; exact hv.2.2 0 (by norm_num)) (N 0) W h0 hW0
      have hM := letter_inCone 1 (by norm_num) (w 1)
        (by have := hv.2.2 1 (by norm_num); rw [ht1] at this; rwa [← countOf_eq 1 (by norm_num)]) (N 1) W h1 hW1
      have hE := letter_inCone 2 (by norm_num) (w 2)
        (by have := hv.2.2 2 (by norm_num); rw [ht2] at this; rwa [← countOf_eq 2 (by norm_num)]) (N 2) W h2 hW2
      have hcone := inCone_mul _ _ _ _ (inCone_mul _ _ _ _ (inCone_mul _ _ _ _
        (inCone_mul _ _ _ _ hF (inCone_of_mem {Pr l1} (Pr l1) rfl)) hM) (inCone_of_mem {Pr l2} (Pr l2) rfl)) hE
      refine entry_nonneg_of_inCone _ _ hcone _ _ ?_
      rintro G ⟨A, ⟨B, ⟨C, ⟨F, ⟨g0, hg0, rfl⟩, P, hP, rfl⟩, M, ⟨g1, hg1, rfl⟩, rfl⟩, Q, hQ, rfl⟩, E, ⟨g2, hg2, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff.1 hP, Set.mem_singleton_iff.1 hQ]
      exact hgen g0 hg0 g1 hg1 g2 hg2 l1 l2 hl1 hl2
    · rw [val3_eq, Matrix.mul_apply]
      refine le_of_eq (Eq.symm (Finset.sum_eq_zero (fun j _ => ?_)))
      rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [prefix1_zero closed N W w hv k (hz1 k), zero_mul]),
        zero_mul]
  · rw [val3_eq, Matrix.mul_apply]
    refine le_of_eq (Eq.symm (Finset.sum_eq_zero (fun j _ => ?_)))
    rw [prefix2_zero closed N W w hv j (hz2 j), zero_mul]

end EL.Short

namespace EL.Short
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen EL.S58 EL.Kron

/-! ## the lists of a generator triple -/

def sL (t0 st g0 l1 : Nat) : List Poly := (levF l1).map (fun k => entryP (letterOf t0 g0) st k.val)
def mC (g1 l1 l2 : Nat) : List (List Poly) :=
  (levF l2).map (fun j => (levF l1).map (fun k => entryP (letterOf 1 g1) k.val j.val))
def rL (g2 l2 : Nat) : List Poly := (levF l2).map (fun j => entryP (letterOf 2 g2) j.val 19)

/-- the value of a generator triple through levels l₁, l₂, as a sum over the states of the levels -/
theorem gen3_val (t0 g0 g1 g2 l1 l2 : Nat) (st : Fin 20) (n0 n1 n2 W : ℝ) :
    (mat (letterOf t0 g0) n0 W * Pr l1 * mat (letterOf 1 g1) n1 W * Pr l2 * mat (letterOf 2 g2) n2 W) st 19 =
    (List.zipWith (fun mj rj => (List.zipWith (fun sk mkj => Poly.eval (xs n0 W) sk * Poly.eval (xs n1 W) mkj)
      (sL t0 st.val g0 l1) mj).sum * Poly.eval (xs n2 W) rj) (mC g1 l1 l2) (rL g2 l2)).sum := by
  rw [proj_entry, sum_lev]
  unfold mC rL sL
  rw [List.zipWith_map, List.zipWith_self]
  congr 1; apply List.map_congr_left; intro j _
  rw [proj_entry, sum_lev, List.zipWith_map, List.zipWith_self]
  simp [mat, ev, List.sum_map_mul_right]

/-! ## bounds on the entries -/

theorem mdeg_append (p q : Poly) : mdeg (p ++ q) = max (mdeg p) (mdeg q) := by
  induction p with
  | nil => simp [mdeg]
  | cons t p ih => simp only [mdeg, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, max_assoc]

theorem mdeg_entryP (L : Ent) (x y d : Nat) (h : ∀ e ∈ L, mdeg (decodeP e.2.2) ≤ d) : mdeg (entryP L x y) ≤ d := by
  induction L with
  | nil => simp [entryP, mdeg]
  | cons e L ih =>
    simp only [entryP, List.foldr_cons] at ih ⊢
    have ih' := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    split_ifs
    · rw [mdeg_append]; exact max_le (h e List.mem_cons_self) ih'
    · exact ih'

theorem absEvalN_append (y : Nat → Nat) (p q : Poly) : absEvalN y (p ++ q) = absEvalN y p + absEvalN y q := by
  simp [absEvalN]

theorem absEvalN_entryP (L : Ent) (x y : Nat) (yv : Nat → Nat) (A : Nat) (hk : (keysOf L).Nodup)
    (h : ∀ e ∈ L, absEvalN yv (decodeP e.2.2) ≤ A) : absEvalN yv (entryP L x y) ≤ A := by
  induction L with
  | nil => simp [entryP, absEvalN]
  | cons e L ih =>
    simp only [keysOf, List.map_cons, List.nodup_cons] at hk
    have ih' := ih hk.2 (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [entryP, List.foldr_cons] at ih' ⊢
    split_ifs with hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hm
      have hnil : entryP L x y = [] := entryP_nil_of L x y (by rw [← hm.1, ← hm.2]; exact hk.1)
      simp only [entryP] at hnil
      rw [absEvalN_append, hnil]; simpa [absEvalN] using h e List.mem_cons_self
    · exact ih'

def yB (B : Poly) : Nat → Nat := fun j => if j = 0 then 2 else if j = 1 then normA B + 1 else 1

theorem yB_eq (B : Poly) (t : Nat) : (fun j => normA ((imgB B t).getD j Kron.one)) = yB B := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · simp [imgB, onePlus, normA, yB]
  · simp [imgB, normA, yB]
  · rw [List.getD_eq_default _ _ (by simp [imgB]; omega)]
    simp [Kron.one, normA, yB, show j ≠ 0 by omega, show j ≠ 1 by omega]

/-- the entries of the generators of a tier type: monomials of degree ≤ 3, distinct keys, Σ|c| y^e ≤ A -/
def entOK (t : Nat) (yv : Nat → Nat) (A : Nat) : Bool := (gensOf t).all (fun g =>
  decide (keysOf (letterOf t g)).Nodup && (letterOf t g).all (fun e => decide (mdeg (decodeP e.2.2) ≤ 3) &&
    decide (absEvalN yv (decodeP e.2.2) ≤ A)))

theorem entOK_sound (t : Nat) (yv : Nat → Nat) (A : Nat) (h : entOK t yv A = true) (g : Nat) (hg : g ∈ gensOf t)
    (x y : Nat) : mdeg (entryP (letterOf t g) x y) ≤ 3 ∧ absEvalN yv (entryP (letterOf t g) x y) ≤ A := by
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  exact ⟨mdeg_entryP _ x y 3 (fun e he => (h1.2 e he).1),
    absEvalN_entryP _ x y yv A h1.1 (fun e he => (h1.2 e he).2)⟩

/-- the bounds of a triple expression from the entry checks -/
theorem tree3_bounds (B : Poly) (t0 st g0 g1 g2 l1 l2 A0 A1 A2 : Nat)
    (h0 : entOK t0 (yB B) A0 = true) (h1 : entOK 1 (yB B) A1 = true) (h2 : entOK 2 (yB B) A2 = true)
    (hg0 : g0 ∈ gensOf t0) (hg1 : g1 ∈ gensOf 1) (hg2 : g2 ∈ gensOf 2) :
    dg (tree3 (sL t0 st g0 l1) (mC g1 l1 l2) (rL g2 l2)) ≤ 9 ∧
    nA (imgB B) (tree3 (sL t0 st g0 l1) (mC g1 l1 l2) (rL g2 l2)) ≤ 9 * (9 * (A0 * A1) * A2) := by
  have hl : ∀ l, (levF l).length ≤ 9 := by
    intro l
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l by omega) with rfl | rfl | rfl | rfl | h4
    · decide
    · decide
    · decide
    · decide
    · rw [show levF l = [] from List.filter_eq_nil_iff.2 (fun k _ => by
        have := levN_le k.val; simp only [beq_iff_eq]; omega)]; simp
  constructor
  · refine dg_tree3 _ _ _ 3 3 3 ?_ ?_ ?_
    · intro p hp; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp; exact (entOK_sound _ _ _ h0 g0 hg0 _ _).1
    · intro mj hmj p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hmj; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
      exact (entOK_sound _ _ _ h1 g1 hg1 _ _).1
    · intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp; exact (entOK_sound _ _ _ h2 g2 hg2 _ _).1
  · refine nA_tree3 _ _ _ _ A0 A1 A2 ?_ ?_ ?_ (by simp only [sL, List.length_map]; exact hl l1) (by simp only [rL, List.length_map]; exact hl l2)
    · intro p hp; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
      simp only [nA]; rw [yB_eq]; exact (entOK_sound _ _ _ h0 g0 hg0 _ _).2
    · intro mj hmj p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hmj; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
      simp only [nA]; rw [yB_eq]; exact (entOK_sound _ _ _ h1 g1 hg1 _ _).2
    · intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
      simp only [nA]; rw [yB_eq]; exact (entOK_sound _ _ _ h2 g2 hg2 _ _).2

end EL.Short
