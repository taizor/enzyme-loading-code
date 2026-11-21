"""(C2)/(C3) for the K/P rows of the class rising at L-2 that fail the base test of ksp_rise2_sym.py: retried on the
domains z >= z0 implied by the forms (ksp_uvert3_sym.domains, both parities) and with splits a, b, c = 1 / >= 2.
Usage: ksp_rise2_kp.py"""
import sys, pickle
sys.argv = ["x"]
import ksp_fl as F, ksp_uvert3_sym as M, ksp_rise2_sym as S
a, b, c, W = F.a, F.b, F.c, F.W
tails = F.load(); fail = pickle.load(open("ksp_rise2_sym.pkl", "rb"))["fail"]
rows = {}
for i, tags in fail.items():
    r = tails[i][2]
    if "C2" in tags: rows.setdefault(str((r[3], r[4], r[5])), (r[3], r[4], r[5]))
    if "C3" in tags: rows.setdefault(str((r[6], r[8], r[7])), (r[6], r[8], r[7]))
print(len(rows), "distinct failing K/P rows")
def ok_on(row, Dd):
    S.D = Dd; F_ = S.kp_ok(*row); return F_
res = {}; left = []
for k, row in rows.items():
    got = None
    for even in (True, False):
        g = None
        for dn, z0 in [("base", 2 * M.kap * (a + 1))] + list(M.domains(even).items()):
            if ok_on(row, F.domain_split(z0, None)): g = dn; break
            parts = [((i, "eq", 1), (i, "ge", 2)) for i in range(3)]
            for pp in parts:
                if all(ok_on(row, F.domain_split(z0, p)) for p in pp): g = f"{dn} split {'abc'[pp[0][0]]}"; break
            if g: break
        if not g: got = None; break
        got = (got or ()) + (g,)
    res[k] = got
    if not got: left.append(k); print("  open:", k[:200])
S.D = F.domain(2 * M.kap * (a + 1))
print(f"{len(rows)} rows: {len(rows) - len(left)} proved, {len(left)} open")
pickle.dump({"res": res, "open": left}, open("ksp_rise2_kp.pkl", "wb"))
