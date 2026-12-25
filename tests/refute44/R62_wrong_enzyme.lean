-- Refutation (Phase 44): the enzyme of the complex (1, 0, 0) is the top form of tier 0, not K.
import EnzymeLoadingLean.CascadeNet
open EL.Cascade
theorem refute : ¬ decide (enz (T := 3) (n := fun _ => 1) ⟨⟨1, 0, 0⟩, by decide⟩ = Species.K) = true := by decide +kernel
