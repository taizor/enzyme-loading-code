/-
  Phase 11 (continued): the last 8 base U classes by the extended multiplier certifier.
  * `m2cls`: the 8 certificates pass `uclsM2` in the kernel; `C1U_idsM2`.
  * `remaining_hU12` (HU-REMAINING): the U obligation reduces to the 42 classes of `remList12` (split 8, base4 2,
    vertex 32); `rem12_facts`: no base class remains, i.e. all 1,650 base U classes satisfy C1U.
-/
import EnzymeLoadingLean.ULowMDataM2
import EnzymeLoadingLean.ULowMAll

namespace EL.ULowM
open EL EL.S88 EL.Path EL.S88Asm EL.TailCov EL.RemSet

theorem m2cls : DataM2.mch_0.all (fun e => uclsM2 e.1 e.2) = true := by decide +kernel

def idsM2 : List Nat := DataM2.mch_0.map Prod.fst

theorem idsM2_facts : idsM2 = [170, 175, 217, 262, 314, 317, 538, 638] ∧
    idsM2.all (fun u => remList11.contains u) = true := by decide +kernel

theorem C1U_idsM2 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) (u : Nat)
    (h : u ∈ idsM2) : C1U n W m u := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  have hu : e.1 < 1716 := by
    have := List.all_eq_true.1 idsM2_facts.2 e.1 h
    simp only [remList11, List.contains_iff_mem, List.mem_filter] at this
    exact ((rem_iff e.1).1 this.1).1
  exact C1U_of_uM2 n hn m W hW e.1 hu e.2 (List.all_eq_true.1 m2cls e he)

def remList12 : List Nat := remList11.filter (fun u => !idsM2.contains u)

/-- the remaining set: 42 classes, none of them base (all 1,650 base classes are certified) -/
theorem rem12_facts : remList12.length = 42 ∧
    (remList12.filter (fun u => gd EL.TailPart.uModeC u 9 == 0)).length = 0 ∧
    (remList12.filter (fun u => gd EL.TailPart.uModeC u 9 == 1)).length = 8 ∧
    (remList12.filter (fun u => gd EL.TailPart.uModeC u 9 == 2)).length = 2 ∧
    (remList12.filter (fun u => gd EL.TailPart.uModeC u 9 == 3)).length = 32 := by decide +kernel

/-- **HU-REMAINING** (Phase 11, continued) -/
theorem remaining_hU12 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (h : ∀ u ∈ remList12, C1U n W m u) :
    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U n W m u :=
  remaining_hU11 n hn m W hW (fun u hu => by
    by_cases hM : u ∈ idsM2
    · exact C1U_idsM2 n hn m W hW u hM
    · apply h
      simp only [remList12, List.mem_filter]
      exact ⟨hu, by simpa using hM⟩)

end EL.ULowM
