-- Refutation (Phase 41): the cone of S140 cannot be the one of S98: with D = 2 (n₀ + 1) M - 1 = 2 a b + 2 b - 1 the
-- last letter 165 fails at W + 1 = n₀ M (3 n_L + 4).
import EnzymeLoadingLean.S140Def
open EL EL.S98 EL.S140
def Dwide : EL.Kron.KE := .fac 3 [(2, [1, 1]), (2, [0, 1]), (-1, [])]
theorem refute : ¬ ((R2 Dwide).all (fun ψ => chkG iWe (pullR 2 (TierDB.lastL.getD 165 []) ψ 19))) = true := by
  decide +kernel
