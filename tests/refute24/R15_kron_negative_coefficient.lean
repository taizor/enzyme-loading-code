-- Refutation (Phase 24): the Kronecker test rejects a polynomial with a negative coefficient (a₀ − 1).
import EnzymeLoadingLean.KronCN
open EL EL.Kron
theorem refute : ¬ kronOK 10 64 (evalZ (Xk 10 64) [(1, [1]), (-1, [])]) = true := by decide +kernel
