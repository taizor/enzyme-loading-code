import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- x0 - 1 >= 0 is false (x0 = 0); no certificate can exist
def bad : Cert := { target := Expr.var 0 - 1, base := [], den := 1, mult := [] }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
