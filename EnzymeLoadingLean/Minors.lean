/-
  Phase 44: Lemma S52 without global determinants, part 1: **the minors of a local 4 × 4 matrix**.

  A tier acts on the laws Up, U, K, P (bits 0..3) and on the rows Pp, Pt, zK, zP (bits 0..3).  `mn A J J'` is the minor
  of A on the bit masks J, J'.  Adding a rank-one matrix λ ρᵀ changes the minors by one wedge step (`mn_add`), the wedge
  steps commute (`st_comm`) and square to 0 when the laws agree (`st_law_same`).
-/
import EnzymeLoadingLean.LetterSem

set_option Elab.async false

namespace EL.Mn
open EL EL.LGen

/-- the determinant on a list of rows and a list of columns, expanded along the last row -/
def ldet (A : ℕ → ℕ → ℝ) : List ℕ → List ℕ → ℝ
  | [], [] => 1
  | [], _ :: _ => 0
  | r :: rs, cs => ((List.range cs.length).map (fun i => (-1) ^ i * A r (cs.getD i 0) * ldet A rs (cs.eraseIdx i))).sum

def mn (A : ℕ → ℕ → ℝ) (J J' : ℕ) : ℝ := ldet A (bitsOf J) (bitsOf J')

/-- the wedge with a vector on one side: coefficients on masks -/
def wd (l : ℕ → ℝ) (g : ℕ → ℝ) (m : ℕ) : ℝ := ((bitsOf m).map (fun b => (sgn (m - 2 ^ b) b : ℝ) * g (m - 2 ^ b) * l b)).sum

/-- the wedge step with the pair (l, r) on tensors -/
def st (l r : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (J J' : ℕ) : ℝ := wd l (fun a => wd r (g a) J') J

theorem bits_tab : (List.range 16).map bitsOf = [[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2], [3], [0, 3], [1, 3],
    [0, 1, 3], [2, 3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]] := by decide

theorem wd_comm (l l' g : ℕ → ℝ) (m : ℕ) (hm : m < 16) : wd l (wd l' g) m = -wd l' (wd l g) m := by
  interval_cases m <;> simp [wd, bitsOf, Nat.testBit, sgn] <;> ring
theorem wd_self (l g : ℕ → ℝ) (m : ℕ) (hm : m < 16) : wd l (wd l g) m = 0 := by
  have := wd_comm l l g m hm; linarith

theorem wd_congr (l g g' : ℕ → ℝ) (m : ℕ) (hm : m < 16) (h : ∀ a < 16, g a = g' a) : wd l g m = wd l g' m := by
  unfold wd; congr 1; apply List.map_congr_left; intro b _; rw [h _ (lt_of_le_of_lt (Nat.sub_le _ _) hm)]
theorem wd_add (l g g' : ℕ → ℝ) (m : ℕ) : wd l (fun a => g a + g' a) m = wd l g m + wd l g' m := by
  unfold wd; rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro b _; ring
theorem wd_smul (l g : ℕ → ℝ) (k : ℝ) (m : ℕ) : wd l (fun a => k * g a) m = k * wd l g m := by
  unfold wd; rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro b _; ring
theorem wd_zero (l : ℕ → ℝ) (m : ℕ) : wd l (fun _ => 0) m = 0 := by
  have := wd_smul l (fun _ => 0) 0 m; simpa using this
theorem wd_neg (l g : ℕ → ℝ) (m : ℕ) : wd l (fun a => -g a) m = -wd l g m := by
  have := wd_smul l g (-1) m; simpa using this
theorem wd_lsum (l : ℕ → ℝ) (L : List ℕ) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    wd l (fun a => (L.map (fun b => f b a)).sum) m = (L.map (fun b => wd l (f b) m)).sum := by
  induction L with
  | nil => simpa using wd_zero l m
  | cons b L ih => simp only [List.map_cons, List.sum_cons]; rw [wd_add l (f b) (fun a => (L.map (fun b => f b a)).sum), ih]
theorem wd_swap (l r : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (m m' : ℕ) :
    wd l (fun a => wd r (h a) m') m = wd r (fun c => wd l (fun a => h a c) m) m' := by
  show wd l (fun a => ((bitsOf m').map (fun b => (sgn (m' - 2 ^ b) b : ℝ) * h a (m' - 2 ^ b) * r b)).sum) m = _
  rw [wd_lsum l (bitsOf m') (fun b a => (sgn (m' - 2 ^ b) b : ℝ) * h a (m' - 2 ^ b) * r b)]
  show _ = ((bitsOf m').map (fun b => (sgn (m' - 2 ^ b) b : ℝ) * wd l (fun a => h a (m' - 2 ^ b)) m * r b)).sum
  congr 1; apply List.map_congr_left; intro b _
  rw [show (fun a => (sgn (m' - 2 ^ b) b : ℝ) * h a (m' - 2 ^ b) * r b) =
    (fun a => ((sgn (m' - 2 ^ b) b : ℝ) * r b) * h a (m' - 2 ^ b)) by funext a; ring, wd_smul]; ring

/-! ### wedge steps on tensors -/

/-- equality of tensors on the masks -/
def EqM (g g' : ℕ → ℕ → ℝ) : Prop := ∀ J < 16, ∀ J' < 16, g J J' = g' J J'

theorem EqM.symm {g g'} (h : EqM g g') : EqM g' g := fun J hJ J' hJ' => (h J hJ J' hJ').symm
theorem EqM.trans {g g' g''} (h : EqM g g') (h' : EqM g' g'') : EqM g g'' :=
  fun J hJ J' hJ' => (h J hJ J' hJ').trans (h' J hJ J' hJ')

theorem st_congr (l r : ℕ → ℝ) (g g' : ℕ → ℕ → ℝ) (h : EqM g g') : EqM (st l r g) (st l r g') := fun J hJ J' hJ' =>
  wd_congr l _ _ J hJ (fun a ha => wd_congr r _ _ J' hJ' (fun c hc => h a ha c hc))
theorem st_add (l r : ℕ → ℝ) (g g' : ℕ → ℕ → ℝ) : st l r (fun J J' => g J J' + g' J J') = fun J J' => st l r g J J' + st l r g' J J' := by
  funext J J'; unfold st; rw [← wd_add]; congr 1; funext a; exact wd_add r _ _ J'
theorem st_smul (l r : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (k : ℝ) : st l r (fun J J' => k * g J J') = fun J J' => k * st l r g J J' := by
  funext J J'; unfold st; rw [← wd_smul]; congr 1; funext a; exact wd_smul r _ k J'

theorem st_st (l r l' r' : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (J J' : ℕ) :
    st l r (st l' r' g) J J' = wd l (wd l' (fun a => wd r (wd r' (g a)) J')) J := by
  unfold st; congr 1; funext a; exact (wd_swap l' r (fun a' => wd r' (g a')) a J').symm

theorem st_comm (l r l' r' : ℕ → ℝ) (g : ℕ → ℕ → ℝ) : EqM (st l r (st l' r' g)) (st l' r' (st l r g)) := by
  intro J hJ J' hJ'
  rw [st_st, st_st, wd_comm l l' _ J hJ, ← wd_neg, ]
  refine wd_congr _ _ _ J hJ (fun a ha => ?_)
  rw [← wd_neg]
  exact wd_congr _ _ _ a ha (fun c hc => by rw [wd_comm r r' _ J' hJ', neg_neg])
theorem st_law_same (l r r' : ℕ → ℝ) (g : ℕ → ℕ → ℝ) : EqM (st l r (st l r' g)) (fun _ _ => 0) := by
  intro J hJ J' hJ'; rw [st_st, wd_self l _ J hJ]

/-! ### the minors of A + l rᵀ -/

/-- the empty tensor: 1 on the empty masks -/
def unit (J J' : ℕ) : ℝ := if J = 0 ∧ J' = 0 then 1 else 0

theorem mn_zero : EqM (mn (fun _ _ => 0)) unit := by
  intro J hJ J' hJ'
  interval_cases J <;> interval_cases J' <;> simp [mn, unit, bitsOf, Nat.testBit, ldet]

set_option maxHeartbeats 4000000 in
theorem mn_add (A : ℕ → ℕ → ℝ) (l r : ℕ → ℝ) :
    EqM (mn (fun i j => A i j + l i * r j)) (fun J J' => mn A J J' + st l r (mn A) J J') := by
  intro J hJ J' hJ'
  interval_cases J <;> interval_cases J' <;>
    simp [mn, st, wd, bitsOf, Nat.testBit, ldet, sgn, List.range_succ, List.eraseIdx] <;> ring

end EL.Mn
