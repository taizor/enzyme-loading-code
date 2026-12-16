/-
  Phase 11 (D): assembly of the multiplier certificates.
  * `idsM_ok`: every listed class passes `uclsM` with its certificate (31 kernel chunks).
  * `C1U_idsM` (BASE-REMAINING-CLOSURE, partial): C1U for every class of `idsM` (309 classes of the remaining base 317).
  * `idsM_sub_rem`: they are all in the remaining set of Phase 10 (no overlap with the 1,333 certified classes).
  * `remaining_hU11` (HU-REMAINING): the U obligation of `S88_assembly` reduces to `remList` minus `idsM`.
-/
import EnzymeLoadingLean.ULowMA
import EnzymeLoadingLean.ULowMB
import EnzymeLoadingLean.ULowMC
import EnzymeLoadingLean.ULowMD
import EnzymeLoadingLean.RemSet

namespace EL.ULowM
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov EL.ULowM.Data EL.RemSet EL.ULowData EL.U44

theorem all_ok : (Data.chunks.flatten).all (fun e => uclsM e.1 e.2) = true := by
  simp only [Data.chunks, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true,
    mcls_0, mcls_1, mcls_2, mcls_3, mcls_4, mcls_5, mcls_6, mcls_7, mcls_8, mcls_9, mcls_10, mcls_11, mcls_12, mcls_13, mcls_14, mcls_15, mcls_16, mcls_17, mcls_18, mcls_19, mcls_20, mcls_21, mcls_22, mcls_23, mcls_24, mcls_25, mcls_26, mcls_27, mcls_28, mcls_29, mcls_30]

def idsM : List Nat := (Data.chunks.flatten).map Prod.fst

theorem idsM_facts : idsM.length = 309 ∧ idsM.Nodup ∧ idsM.all (fun u => remList.contains u) = true ∧
    idsM.all (fun u => gd EL.TailPart.uModeC u 9 == 0) = true := by decide +kernel

theorem idsM_lt (u : Nat) (h : u ∈ idsM) : u < 1716 := by
  have := List.all_eq_true.1 idsM_facts.2.2.1 u h
  simp only [List.contains_iff_mem] at this
  exact ((rem_iff u).1 (by simpa using this)).1

/-- **C1U for the multiplier-certified classes** -/
theorem C1U_idsM (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (h : u ∈ idsM) : C1U n W m u := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact C1U_of_uM n hn m W hW e.1 (idsM_lt _ h) e.2 (List.all_eq_true.1 all_ok e he)

/-- the remaining set after Phase 11 -/
def remList11 : List Nat := remList.filter (fun u => !idsM.contains u)

theorem rem11_facts : remList11.length = 50 ∧
    (remList11.filter (fun u => gd EL.TailPart.uModeC u 9 == 0)).length = 8 := by decide +kernel

/-- **HU-REMAINING** (Phase 11): the U obligation reduces to the 50 classes of `remList11` -/
theorem remaining_hU11 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (h : ∀ u ∈ remList11, C1U n W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  EL.ULow.remaining_hU10 n hn m W hW (fun u hu hm h44 hp => by
    by_cases hM : u ∈ idsM
    · exact C1U_idsM n hn m W hW u hM
    · apply h
      simp only [remList11, List.mem_filter]
      refine ⟨(rem_iff u).2 ⟨hu, hm, h44, hp⟩, ?_⟩
      simpa using hM)

end EL.ULowM
