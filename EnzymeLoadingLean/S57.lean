/-
  Phase 17: **Lemma S57** (the open end), simplified.  The entries of a middle letter into the final state (19) are,
  entry for entry, the entries of some last letter into the final state, or there are none (only the middle letter
  528).  So every middle letter's column into the final state equals a last letter's column (coefficient 1), for all
  n and W, and no certificate or sign condition is needed.  (Phase 16 checked 727 combination certificates instead.)
-/
import EnzymeLoadingLean.Words

namespace EL.S57
open EL EL.S88 EL.Deriv EL.Cone EL.Words EL.LGen

/-- the entries of a letter into the final state -/
def colR (L : Ent) : Ent := L.filter (fun e => e.2.1 == 19)

theorem entryP_colR (L : Ent) (x : Nat) : entryP (colR L) x 19 = entryP L x 19 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold colR at ih ⊢
    rw [List.filter_cons]
    by_cases h : e.2.1 = 19
    · simp only [h, beq_self_eq_true, ↓reduceIte, entryP, List.foldr_cons]
      unfold entryP at ih; rw [ih]
    · simp only [show (e.2.1 == 19) = false from by simpa using h, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; unfold entryP; simp only [List.foldr_cons]
      simp [h]

theorem ev_colR (L : Ent) (n W : ℝ) (x : Nat) : ev (colR L) n W x 19 = ev L n W x 19 := by
  unfold ev; rw [entryP_colR]

/-- the check: every middle letter's final entries are empty or are those of a last letter -/
def coincOK : Bool :=
  TierDB.midL.all (fun L => (colR L).isEmpty || (TierDB.lastL.map colR).contains (colR L))

theorem coinc_ok : coincOK = true := by decide +kernel

/-- **Lemma S57**: the column of a middle letter into the final state is zero or equals the column of a last letter. -/
theorem S57_col (g : ℕ) (n W : ℝ) :
    (∀ x, ev (letterOf 1 g) n W x 19 = 0) ∨
      ∃ j < 271, ∀ x, ev (letterOf 1 g) n W x 19 = ev (letterOf 2 j) n W x 19 := by
  by_cases hg : g < cntOf 1
  · have hmem : letterOf 1 g ∈ TierDB.midL := letterOf_mem 1 (by norm_num) g hg
    have h := List.all_eq_true.1 coinc_ok _ hmem
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem, List.mem_map] at h
    rcases h with h | ⟨L', hL', heq⟩
    · left; intro x; rw [← ev_colR, h]; simp [ev, entryP, Poly.eval]
    · right
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL'
      have hlen : TierDB.lastL.length = 271 := cntOf_len 2 (by norm_num)
      refine ⟨j, by omega, fun x => ?_⟩
      have hl : letterOf 2 j = TierDB.lastL[j] := by
        rw [letterOf_eq]; exact List.getD_eq_getElem _ _ hj
      rw [← ev_colR, ← heq, ev_colR, hl]
  · left; intro x
    have : letterOf 1 g = [] := by
      rw [letterOf_eq]; exact List.getD_eq_default _ _ (by rw [cntOf_len 1 (by norm_num)]; omega)
    rw [this]; simp [ev, entryP, Poly.eval]

end EL.S57
