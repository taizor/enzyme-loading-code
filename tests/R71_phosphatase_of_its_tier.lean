-- Refutation: in Theorem 23 the phosphatase of tier 0 does not act on tier 1.
import EnzymeLoadingLean.AllK
open EL.Gen
theorem refute : ¬ decide (some 0 ∈ AllK.ext23 1 1) = true := by decide +kernel
