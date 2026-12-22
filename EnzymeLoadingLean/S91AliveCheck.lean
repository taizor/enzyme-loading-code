/-
  Phase 30: the kernel checks of the alive vectors of the 48 coupled tails (two sides, four signs, 14 U triangles).
-/
import EnzymeLoadingLean.S91AliveDef

set_option Elab.async false

namespace EL.S91
open EL EL.S88 EL.Deriv EL.Kron EL.Tails EL.TailCov EL.Cone

set_option maxRecDepth 100000 in
theorem atri_all : (List.range S91AliveData.atris.length).all atriOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem aliveH_len : S91AliveData.aliveH.length = 48 := by decide +kernel

set_option maxRecDepth 100000 in
theorem alive_cover : aliveCover = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem alive_0 : (List.range' 0 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem alive_1 : (List.range' 8 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem alive_2 : (List.range' 16 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem alive_3 : (List.range' 24 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem alive_4 : (List.range' 32 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem alive_5 : (List.range' 40 8).all (fun i => aliveOK (S91AliveData.aliveH.getD i (0, 0, [], []))) = true := by
  decide +kernel

theorem alive_all (q : Nat × Nat × List Nat × List Nat) (hq : q ∈ S91AliveData.aliveH) : aliveOK q = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hi' : i < 48 := by rw [← aliveH_len]; exact hi
  have key : ∀ i < 48, aliveOK (S91AliveData.aliveH.getD i (0, 0, [], [])) = true := by
    intro i hi
    have h6 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) := by
      omega
    rcases h6 with h | h | h | h | h | h
    · exact List.all_eq_true.1 alive_0 i (List.mem_range'.2 ⟨i, by omega, by omega⟩)
    · exact List.all_eq_true.1 alive_1 i (List.mem_range'.2 ⟨i - 8, by omega, by omega⟩)
    · exact List.all_eq_true.1 alive_2 i (List.mem_range'.2 ⟨i - 16, by omega, by omega⟩)
    · exact List.all_eq_true.1 alive_3 i (List.mem_range'.2 ⟨i - 24, by omega, by omega⟩)
    · exact List.all_eq_true.1 alive_4 i (List.mem_range'.2 ⟨i - 32, by omega, by omega⟩)
    · exact List.all_eq_true.1 alive_5 i (List.mem_range'.2 ⟨i - 40, by omega, by omega⟩)
  have := key i hi'
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

end EL.S91
