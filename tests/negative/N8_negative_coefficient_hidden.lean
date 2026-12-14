import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- try to pass x0 - x1 >= 0 using the base x1 - x0 >= 0 with multiplier 1 (wrong direction)
def bad : Cert := { target := Expr.var 0 - Expr.var 1, base := [Expr.var 1 - Expr.var 0], den := 1, mult := [(0, 1, [])] }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
