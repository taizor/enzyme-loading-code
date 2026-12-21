-- Positive (Phase 26): the cone reduction of the S88 U parts by the Kronecker test: (C1) for the 28 base classes gives
-- (C1) for every U class outside the first family; the target for the route to Theorem S151 builds alone.
import EnzymeLoadingLean.Core
open EL EL.Path EL.S88Asm EL.UCone
example (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W)
    (hB : ∀ v ∈ UConeData.baseIds, C1U n W m v) := hU_of_base n hn m W hW hB
example : (List.range UConeData.nTri).all triK = true ∧ UConeData.allEntries.all entK = true := ⟨triK_all, entK_all⟩
