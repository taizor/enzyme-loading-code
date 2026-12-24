-- Refutation (Phase 41): |y₁ - y₂| ≤ B (without + Π) fails at the first letter 12 (level 0 → 1).
import EnzymeLoadingLean.S149Def
open EL EL.S98 EL.S140 EL.S149
theorem refute : ¬ (H1 Ds Ds).all (fun ψ => chkG iWe (pullL 0 (TierDB.midL.getD 12 []) ψ 0)) = true := by decide +kernel
