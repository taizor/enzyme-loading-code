/-
  Phase 10 (C): assembly of the low-dimensional U certificates.
  * `passList_ok`: every class of `passList` (1,302 indices) passes `uclsOK`, from the 66 kernel chunks.
  * `C1U_passList`: the actual obligation `C1U` holds for every member (soundness `C1U_of_uLow`).
  * `remaining_hU10`: the U obligation of `S88_assembly` reduces to the classes outside the 44 and outside `passList`.
-/
import EnzymeLoadingLean.S88Asm44
import EnzymeLoadingLean.ULowA
import EnzymeLoadingLean.ULowB
import EnzymeLoadingLean.ULowC

namespace EL.ULow
open EL EL.S88 EL.TailCov EL.Tails EL.Path EL.S88Asm EL.ULowData EL.U44

theorem passList_ok : passList.all uclsOK = true := by
  simp only [passList, chunks, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true,
    ucls_0, ucls_1, ucls_2, ucls_3, ucls_4, ucls_5, ucls_6, ucls_7, ucls_8, ucls_9, ucls_10, ucls_11, ucls_12, ucls_13, ucls_14, ucls_15, ucls_16, ucls_17, ucls_18, ucls_19, ucls_20, ucls_21, ucls_22, ucls_23, ucls_24, ucls_25, ucls_26, ucls_27, ucls_28, ucls_29, ucls_30, ucls_31, ucls_32, ucls_33, ucls_34, ucls_35, ucls_36, ucls_37, ucls_38, ucls_39, ucls_40, ucls_41, ucls_42, ucls_43, ucls_44, ucls_45, ucls_46, ucls_47, ucls_48, ucls_49, ucls_50, ucls_51, ucls_52, ucls_53, ucls_54, ucls_55, ucls_56, ucls_57, ucls_58, ucls_59, ucls_60, ucls_61, ucls_62, ucls_63, ucls_64, ucls_65]

theorem passList_lt : passList.all (· < 1716) = true := by decide +kernel
theorem passList_len : passList.length = 1302 := by decide +kernel

/-- **BASE-C1U-COVERAGE** (low-dimensional part) -/
theorem C1U_passList (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (h : u ∈ passList) : C1U n W m u :=
  C1U_of_uLow n hn m W hW u (by simpa using List.all_eq_true.1 passList_lt u h) (List.all_eq_true.1 passList_ok u h)

/-- **HU-REMAINING** (Phase 10): the remaining U obligation are the classes outside the 44 and outside `passList` -/
theorem remaining_hU10 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (h : ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → (∀ k < 44, (hint44.getD k default).2 - 1 ≠ u) → u ∉ passList →
      C1U n W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  remaining_hU n hn m W hW (fun u hu hm h44 => by
    by_cases hp : u ∈ passList
    · exact C1U_passList n hn m W hW u hp
    · exact h u hu hm h44 hp)

/-- the count of remaining U classes after Phase 10 (non-first-family, outside 44 ∪ passList) -/
def remU : List Nat := (List.range 1716).filter (fun u => gd EL.TailPart.uModeC u 9 != 4 &&
  !((List.range 44).any (fun k => (hint44.getD k default).2 - 1 == u)) && !passList.contains u)

end EL.ULow
