import EnzymeLoadingLean.S88UPart
namespace EL.S88
set_option maxRecDepth 200000
-- the multipliers removed: the target alone has a negative coefficient (Python check_mult also rejects)
def bad : Cert := { cert false 0 with mult := [] }
#eval bad.check  -- diagnostic only (compiled evaluation, not part of any proof)
theorem bad_ok : bad.check = true := by decide +kernel
end EL.S88
