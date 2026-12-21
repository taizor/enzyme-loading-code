/-
  Phase 18 (Phase 26: the entries by the Kronecker test, `C1U_of_entryK`): soundness of the cone reduction.  (C1) for
  the base classes of a triangle gives (C1) for every class of an entry of that triangle; with the checks and the cover, (C1) for the 28 base classes gives (C1) for all
  1,692 U classes outside the first family (`hU_of_base`).  Phase 20: the entries cover one class of each mirror pair;
  the other class follows by the mirror symmetry (`EL.UMirror.C1U_mirror`).
-/
import EnzymeLoadingLean.UConeAll
import EnzymeLoadingLean.UConeK

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow EL.ULowDom EL.ULowM
  EL.KPCov

theorem base_lt : ∀ v ∈ UConeData.baseIds, v < 1716 := by decide

end EL.UCone

namespace EL.UCone
open EL EL.S88 EL.Deriv EL.LGen EL.TailCov EL.Tails EL.Cone EL.Path EL.S88Asm EL.ULow

/-- (C1) of a direct class, from (C1) of the base classes -/
theorem C1U_direct (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) (u : Nat) (hd : direct u = true) : C1U n W m u := by
  simp only [direct, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true] at hd
  rcases hd with hb | ⟨e, he, heu⟩
  · exact hB u hb
  · have hok := List.all_eq_true.1 entK_all e he
    have ht2 : e.2 < UConeData.nTri := by
      simp only [entK, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.2
    have htr := List.all_eq_true.1 triK_all e.2 (List.mem_range.2 ht2)
    have hmem : (tri e.2).1 ∈ UConeData.baseIds ∧ (tri e.2).2.1 ∈ UConeData.baseIds ∧
        (tri e.2).2.2.1 ∈ UConeData.baseIds := by
      have h' := htr
      simp only [triK, Bool.and_eq_true, List.contains_iff_mem] at h'
      exact ⟨h'.1.1.1.2, h'.1.1.2, h'.1.2⟩
    have := C1U_of_entryK n hn m W hW e hok htr (hB _ hmem.1) (hB _ hmem.2.1) (hB _ hmem.2.2)
    rw [show u = e.1 by simpa using heu.symm]; exact this

/-- **(C1) from the base classes**: (C1) for the base classes gives (C1) for every U class outside the first
family, on every actual path with W ≥ W* (directly, or by the mirror symmetry `EL.UMirror.C1U_mirror`) -/
theorem hU_of_base (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u := by
  intro u hu hm
  have hc := cov_all u hu
  simp only [covP, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with (h4 | hd) | ⟨q, hq, hqu, hd⟩
  · exact absurd h4 hm
  · exact C1U_direct n hn m W hW hB u hd
  · have hmir := List.all_eq_true.1 mir_all q hq
    rw [← hqu]
    exact EL.UMirror.C1U_mirror n W m q.2 q.1 hmir (C1U_direct n hn m W hW hB q.2 hd)

end EL.UCone
