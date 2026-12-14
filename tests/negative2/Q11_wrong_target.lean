import EnzymeLoadingLean.Batch.Check1
namespace EL.S88.Batch
open EL EL.S88
set_option maxRecDepth 200000
-- a wrong target polynomial (w^3 subtracted)
def bad : Bool := Cert.checkStrict 7 { certOf U001 0 with target := (certOf U001 0).target - Expr.var 6 * Expr.var 6 * Expr.var 6 }
#eval bad  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad = true := by decide +kernel
end EL.S88.Batch
