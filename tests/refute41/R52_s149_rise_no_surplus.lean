-- Refutation (Phase 41): without the surplus 4 n₀ Π'² / W the ratio B' is not kept by the rise 1 → 2 of letter 8.
import EnzymeLoadingLean.S149Def
open EL EL.S98 EL.S140 EL.S149
theorem refute : ¬ (O2k Bo' one').all (fun ψ => onH (chkH iWo) Bo Eo (pullL 2 (TierDB.midL.getD 8 []) ψ)) = true := by
  decide +kernel
