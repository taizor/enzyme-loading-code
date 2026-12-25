-- Refutation (Phase 44): the top form of the last tier is not in the list of enzymes.
import EnzymeLoadingLean.CascadeNet
open EL.Cascade
theorem refute : ¬ decide (Species.F (T := 3) (n := fun _ => 1) ⟨⟨2, 1⟩, by decide⟩ ∈ enzymes 3 (fun _ => 1)) = true := by decide +kernel
