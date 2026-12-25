/-
  Phase 44: Lemma S52 without global determinants, part 2: **the 20 states are the minors of a 3 × 3 matrix and the
  transfer is the elimination of one variable**.

  After the tiers 0..t the laws U_0..U_{t-1} and the rows P_0..P_{t-1} are eliminated; what is left is a 3 × 3 matrix S on
  (U_t, K, P) × (P_t, zK, zP), with 1 + 9 + 9 + 1 = 20 minors (`mu S`).  The next tier adds its 4 × 4 matrix A;
  eliminating (U_t, P_t) with the pivot p = S 0 0 + A 0 0 gives the next S' (`schur`), and
      Σ_s mu S s · T A s s' = p · mu S' s'      (`transfer_schur`).
-/
import EnzymeLoadingLean.Minors

set_option Elab.async false

namespace EL.Mn
open EL EL.LGen

/-- the test of `rcontrib` for the masks (J, J') from the incoming masks I to the outgoing state so -/
def cnd (typ : Nat) (I : Nat × Nat) (so J J' : Nat) : Bool :=
  let Ml := I.1 ||| J
  let Mr := I.2 ||| J'
  J &&& I.1 == 0 && J' &&& I.2 == 0 && (bitsOf Ml).length == (bitsOf Mr).length &&
  (if typ = 0 then !Ml.testBit 0 && !Mr.testBit 0 else Ml.testBit 0 && Mr.testBit 0) &&
  (outState (if typ = 0 then Ml else Ml - 1) (if typ = 0 then Mr else Mr - 1) == some so) && !(typ == 2 && so != 19)
def inI (typ s : Nat) : Nat × Nat := if typ = 0 then (0, 0) else inMasks s
/-- the masks (with sign) that lead from s to so: at most one -/
def tr (typ s so : Nat) : List (Int × Nat × Nat) :=
  (List.range 16).flatMap (fun J => (List.range 16).filterMap (fun J' =>
    if cnd typ (inI typ s) so J J' then some (msgn (inI typ s).1 J * msgn (inI typ s).2 J', J, J') else none))
/-- the entry (s, so) of the transfer of a tensor -/
def ext (typ : Nat) (g : ℕ → ℕ → ℝ) (s so : Nat) : ℝ := ((tr typ s so).map (fun q => (q.1 : ℝ) * g q.2.1 q.2.2)).sum

noncomputable def mu (S : ℕ → ℕ → ℝ) (s : ℕ) : ℝ := mn S (inMasks s).1 (inMasks s).2

/-- the tier matrix with the incoming 3 × 3 matrix added on the bits 0, 2, 3 -/
def addS (S A : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := (if i = 1 ∨ j = 1 then 0 else S i j) + A i j
/-- bit 1 (the current tier) becomes bit 0 (the previous tier) of the next step -/
def up (i : ℕ) : ℕ := if i = 0 then 1 else i
noncomputable def schur (B : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := B (up i) (up j) - B (up i) 0 * B 0 (up j) / B 0 0

/-- the table of the transfer: the masks from s to so (rows so, columns s) -/
def trL : List (List (List (Int × Nat × Nat))) :=
  [[[(1, 1, 1)], [(1, 0, 0)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[(1, 3, 3)],
  [(1, 2, 2)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[(1, 3, 5)], [(1, 2, 4)],
  [(-1, 2, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[(1, 3, 9)], [(1, 2, 8)], [],
  [(-1, 2, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[(1, 5, 3)], [(1, 4, 2)], [], [],
  [(-1, 1, 2)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], [[(1, 5, 5)], [(1, 4, 4)], [(-1, 4, 1)],
  [], [(-1, 1, 4)], [(1, 1, 1)], [], [], [], [], [(1, 0, 0)], [], [], [], [], [], [], [], [], []], [[(1, 5, 9)], [(1,
  4, 8)], [], [(-1, 4, 1)], [(-1, 1, 8)], [], [(1, 1, 1)], [], [], [], [], [(1, 0, 0)], [], [], [], [], [], [], [],
  []], [[(1, 9, 3)], [(1, 8, 2)], [], [], [], [], [], [(-1, 1, 2)], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(1, 9, 5)], [(1, 8, 4)], [(-1, 8, 1)], [], [], [], [], [(-1, 1, 4)], [(1, 1, 1)], [], [], [], [], [(1, 0, 0)], [],
  [], [], [], [], []], [[(1, 9, 9)], [(1, 8, 8)], [], [(-1, 8, 1)], [], [], [], [(-1, 1, 8)], [], [(1, 1, 1)], [], [],
  [], [], [(1, 0, 0)], [], [], [], [], []], [[(1, 7, 7)], [(1, 6, 6)], [(1, 6, 3)], [], [(1, 3, 6)], [(1, 3, 3)], [],
  [], [], [], [(1, 2, 2)], [], [], [], [], [], [], [], [], []], [[(1, 7, 11)], [(1, 6, 10)], [], [(1, 6, 3)], [(1, 3,
  10)], [], [(1, 3, 3)], [], [], [], [], [(1, 2, 2)], [], [], [], [], [], [], [], []], [[(1, 7, 13)], [(1, 6, 12)],
  [(-1, 6, 9)], [(1, 6, 5)], [(1, 3, 12)], [(-1, 3, 9)], [(1, 3, 5)], [], [], [], [(-1, 2, 8)], [(1, 2, 4)], [(-1, 2,
  1)], [], [], [], [], [], [], []], [[(1, 11, 7)], [(1, 10, 6)], [(1, 10, 3)], [], [], [], [], [(1, 3, 6)], [(1, 3,
  3)], [], [], [], [], [(1, 2, 2)], [], [], [], [], [], []], [[(1, 11, 11)], [(1, 10, 10)], [], [(1, 10, 3)], [], [],
  [], [(1, 3, 10)], [], [(1, 3, 3)], [], [], [], [], [(1, 2, 2)], [], [], [], [], []], [[(1, 11, 13)], [(1, 10, 12)],
  [(-1, 10, 9)], [(1, 10, 5)], [], [], [], [(1, 3, 12)], [(-1, 3, 9)], [(1, 3, 5)], [], [], [], [(-1, 2, 8)], [(1, 2,
  4)], [(-1, 2, 1)], [], [], [], []], [[(1, 13, 7)], [(1, 12, 6)], [(1, 12, 3)], [], [(-1, 9, 6)], [(-1, 9, 3)], [],
  [(1, 5, 6)], [(1, 5, 3)], [], [(-1, 8, 2)], [], [], [(1, 4, 2)], [], [], [(-1, 1, 2)], [], [], []], [[(1, 13, 11)],
  [(1, 12, 10)], [], [(1, 12, 3)], [(-1, 9, 10)], [], [(-1, 9, 3)], [(1, 5, 10)], [], [(1, 5, 3)], [], [(-1, 8, 2)],
  [], [], [(1, 4, 2)], [], [], [(-1, 1, 2)], [], []], [[(1, 13, 13)], [(1, 12, 12)], [(-1, 12, 9)], [(1, 12, 5)],
  [(-1, 9, 12)], [(1, 9, 9)], [(-1, 9, 5)], [(1, 5, 12)], [(-1, 5, 9)], [(1, 5, 5)], [(1, 8, 8)], [(-1, 8, 4)], [(1,
  8, 1)], [(-1, 4, 8)], [(1, 4, 4)], [(-1, 4, 1)], [(1, 1, 8)], [(-1, 1, 4)], [(1, 1, 1)], [(1, 0, 0)]], [[(1, 15,
  15)], [(1, 14, 14)], [(1, 14, 11)], [(-1, 14, 7)], [(1, 11, 14)], [(1, 11, 11)], [(-1, 11, 7)], [(-1, 7, 14)], [(-1,
  7, 11)], [(1, 7, 7)], [(1, 10, 10)], [(-1, 10, 6)], [(-1, 10, 3)], [(-1, 6, 10)], [(1, 6, 6)], [(1, 6, 3)], [(-1, 3,
  10)], [(1, 3, 6)], [(1, 3, 3)], [(1, 2, 2)]]]
set_option maxRecDepth 100000 in
theorem tr_eq : ∀ so < 20, ∀ s < 20, tr 1 s so = (trL.getD so []).getD s [] := by decide +kernel
theorem inMasks_tab : (List.range 20).map inMasks = [(0, 0), (1, 1), (1, 4), (1, 8), (4, 1), (4, 4), (4, 8), (8, 1), (8, 4),
    (8, 8), (5, 5), (5, 9), (5, 12), (9, 5), (9, 9), (9, 12), (12, 5), (12, 9), (12, 12), (13, 13)] := by decide +kernel
def inL : List (Nat × Nat) := [(0, 0), (1, 1), (1, 4), (1, 8), (4, 1), (4, 4), (4, 8), (8, 1), (8, 4),
    (8, 8), (5, 5), (5, 9), (5, 12), (9, 5), (9, 9), (9, 12), (12, 5), (12, 9), (12, 12), (13, 13)]
theorem inMasks_eq : ∀ s < 20, inMasks s = inL.getD s (0, 0) := by decide +kernel
/-- the masks of the outgoing state with the eliminated bit 0 -/
def outL : List (Nat × Nat) := [(1, 1), (3, 3), (3, 5), (3, 9), (5, 3), (5, 5), (5, 9), (9, 3), (9, 5), (9, 9), (7, 7), (7, 11), (7, 13),
    (11, 7), (11, 11), (11, 13), (13, 7), (13, 11), (13, 13), (15, 15)]

set_option maxHeartbeats 4000000 in
/-- the cut sum over the 20 states is a minor of the sum -/
theorem cut_sum (S A : ℕ → ℕ → ℝ) (so : ℕ) (hso : so < 20) :
    ∑ s ∈ Finset.range 20, mu S s * ext 1 (mn A) s so = mn (addS S A) (outL.getD so (0, 0)).1 (outL.getD so (0, 0)).2 := by
  have h : ∑ s ∈ Finset.range 20, mu S s * ext 1 (mn A) s so =
      ∑ s ∈ Finset.range 20, mn S (inL.getD s (0, 0)).1 (inL.getD s (0, 0)).2 *
        (((trL.getD so []).getD s []).map (fun q => (q.1 : ℝ) * mn A q.2.1 q.2.2)).sum :=
    Finset.sum_congr rfl (fun s hs => by
      rw [mu, ext, tr_eq so hso s (Finset.mem_range.1 hs), inMasks_eq s (Finset.mem_range.1 hs)])
  rw [h]; clear h
  interval_cases so <;>
    simp [Finset.sum_range_succ, trL, inL, outL, mn, bitsOf, Nat.testBit, ldet, addS, List.range_succ, List.eraseIdx] <;> ring

set_option maxHeartbeats 4000000 in
/-- the elimination of one variable -/
theorem schur_minor (B : ℕ → ℕ → ℝ) (hp : B 0 0 ≠ 0) (so : ℕ) (hso : so < 20) :
    mn B (outL.getD so (0, 0)).1 (outL.getD so (0, 0)).2 = B 0 0 * mu (schur B) so := by
  rw [mu, inMasks_eq so hso]
  interval_cases so <;>
    simp [inL, outL, mn, bitsOf, Nat.testBit, ldet, schur, up, List.range_succ, List.eraseIdx] <;> field_simp <;> ring

/-- **the transfer is an elimination** -/
theorem transfer_schur (S A : ℕ → ℕ → ℝ) (hp : addS S A 0 0 ≠ 0) (so : ℕ) (hso : so < 20) :
    ∑ s ∈ Finset.range 20, mu S s * ext 1 (mn A) s so = addS S A 0 0 * mu (schur (addS S A)) so := by
  rw [cut_sum S A so hso, schur_minor _ hp so hso]

end EL.Mn
