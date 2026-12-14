import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- wrong target: the identity D*T = sum + residual no longer holds with a nonnegative residual
def bad : Cert := { cert false 0 with target := (cert false 0).target - Expr.var 6 * Expr.var 6 * Expr.var 6 }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
