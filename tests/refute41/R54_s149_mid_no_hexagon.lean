-- Refutation (Phase 41): |y₁ - y₂| ≤ B' (without + Π') is not kept by the letter 529 (level 1 → 1).
import EnzymeLoadingLean.S149Def
open EL EL.S98 EL.S140 EL.S149
theorem refute : ¬ (H1 Bo' Bo').all (fun ψ => onH (chkG iWo) Bo Eo (pullL 2 (TierDB.midL.getD 529 []) ψ)) = true := by
  decide +kernel
