-- Fail-closed (Phase 12): the point (0, 0) of H₀ does not dominate the point (n₀, −n₀) on the sign pattern (+, −).
import EnzymeLoadingLean.VxSem3
open EL EL.Vx
example : pdom true false 1 0 = true := by decide
