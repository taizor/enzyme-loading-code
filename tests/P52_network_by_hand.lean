-- Positive: the network of Theorem 25 for T = 3, n = 1 read off by hand: 2 external enzymes and 6 forms, 8 complexes; the enzymes
-- of tier 0 are K, P; those of tier 1 are K, P and the top form of tier 0; and the four reactions of the complex of tier 1 with that form.
import EnzymeLoadingLean.SafeSide
open EL.Gen
abbrev N := netKP 3 (by norm_num) (fun _ => 1) (fun _ => le_rfl)
theorem act_eq : ∀ t i, N.act t i = pathAct 3 (fun _ => 1) extKP t := fun _ _ => rfl
theorem positive1 : Fintype.card N.Free = 8 ∧ Fintype.card N.Cpx = 8 := by decide +kernel
theorem positive2 : pathAct 3 (fun _ => 1) extKP 0 = {.inl 0, .inl 1} ∧ pathAct 3 (fun _ => 1) extKP 1 = {.inl 0, .inl 1, .inr ⟨0, 1⟩} ∧
    pathAct 3 (fun _ => 1) extKP 2 = {.inl 0, .inl 1, .inr ⟨1, 1⟩} := by decide +kernel
def z0 : Fin (N.n 1) := ⟨0, by decide⟩
def f (t : Fin 3) (k : Fin 2) : N.Free := .inr ⟨t, k⟩
def c : N.Cpx := ⟨1, z0, ⟨f 0 1, by decide +kernel⟩⟩
theorem positive3 : N.lhs (c, 0) = [.inl (f 0 1), .inl (f 1 0)] ∧ N.rhs (c, 0) = [.inr c] ∧
    N.lhs (c, 2) = [.inr c] ∧ N.rhs (c, 2) = [.inl (f 0 1), .inl (f 1 1)] := by decide +kernel
theorem positive4 : ∀ r : N.Re, N.lhs (N.rev r) = N.rhs r ∧ N.rhs (N.rev r) = N.lhs r := by decide +kernel
