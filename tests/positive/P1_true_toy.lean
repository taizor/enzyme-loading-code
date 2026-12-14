import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- (x0 + 1)^2 >= 0 needs no hypothesis; 3 - x0 >= 0 from 6 - 2 x0 >= 0 with the rational multiplier 1/2
def good : Cert := { target := (Expr.var 0 + 1) ^ 2, base := [], den := 1, mult := [] }
def good2 : Cert := { target := 3 - Expr.var 0, base := [6 - 2 * Expr.var 0], den := 2, mult := [(0, 1, [])] }
theorem good_ok : good.check = true := by decide +kernel
theorem good2_ok : good2.check = true := by decide +kernel
/-- the statement it gives -/
example (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (h : 0 ≤ 6 - 2 * x 0) : 0 ≤ 3 - x 0 := by
  have := Cert.sound good2 good2_ok x hx (by simpa [good2, Expr.eval] using h)
  simpa [good2, Expr.eval] using this
#print axioms good_ok
#print axioms good2_ok
end EL.S88
