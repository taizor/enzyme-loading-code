"""Fast flint version of the kind-d symbolic tails (ksp_core_symd.py): generators and rise matrices as fmpz_mpoly in
(a, c, W, m, G, V1, V2, T1, R1); the distinct rows needed by the tests are stored as exponent dicts in ksp_core_symd_fl.pkl:
  'K': distinct t[3:6] of tails with a K row, 'P': distinct t[6:9] with a P row,
  'EK': distinct t[0:6] with a K row, 'EP': distinct t[0:3]+t[6:9] with a P row, 'U': distinct t[0:3] of tails lacking a K or a P row.
Each entry: (label, rise index, list of dicts).  Usage: ksp_core_symd_fl.py build"""
import sys, pickle, os
import flint
CTX = flint.fmpz_mpoly_ctx.get(("a", "c", "W", "m", "G", "V1", "V2", "T1", "R1"), "lex")
TOP = bool(os.environ.get("TOPD"))   # TOPD=1: kind d on the top tier L-1 (ksp_core_symt.py); symbols (a, c, W, m, G, V1, V2, T1, R1) with R1 absent
FN = "ksp_core_symt_fl.pkl" if TOP else ("ksp_core_symd4_fl.pkl" if os.environ.get("D4") else "ksp_core_symd_fl.pkl")
def build():
    _a = sys.argv[:]
    import sympy as sp, ksp_core_symd as CD
    if TOP: import ksp_core_symt as CT
    sys.argv = _a
    SY = (CD.a, CD.c, CD.W, CD.m, CD.G, CD.V1, CD.V2, CD.T1, CD.R1)
    if TOP: SY = (CT.a, CT.c, CT.W, CT.m, CT.G, CT.V1, CT.V2, CT.T1, sp.Symbol('R1_unused'))
    def tofl(e):
        e = sp.expand(sp.sympify(e))
        if e == 0: return CTX.from_dict({})
        return CTX.from_dict({tuple(int(v) for v in mo): int(k) for mo, k in sp.Poly(e, *SY).terms()})
    Gs = [(lab, [tofl(x) for x in g]) for lab, g in (CT.gens() if TOP else CD.gens())]
    Rs = [[[tofl(M[i, k]) for k in range(9)] for i in range(9)] for M in CD.CS.rise()]
    Z = CTX.from_dict({}); out = {k: {} for k in ("K", "P", "EK", "EP", "U", "UA")}; cnt = 0
    for lab, g in Gs:
        nz = [k for k in range(9) if not g[k].is_zero()]
        for ri, M in enumerate(Rs):
            t = [sum((M[i][k] * g[k] for k in nz if not M[i][k].is_zero()), Z) for i in range(9)]
            if all(x.is_zero() for x in t): continue
            cnt += 1; hk = any(not x.is_zero() for x in t[3:6]); hp = any(not x.is_zero() for x in t[6:9])
            def put(key, rows):
                s = tuple(str(x) for x in rows)
                if s not in out[key]: out[key][s] = (lab, ri, [{tuple(int(q) for q in e): int(v) for e, v in x.to_dict().items()} for x in rows])
            if hk: put("K", t[3:6]); put("EK", t[0:6])
            if hp: put("P", t[6:9]); put("EP", t[0:3] + t[6:9])
            if not (hk and hp): put("U", t[0:3])
            put("UA", t[0:3])
    res = {k: list(v.values()) for k, v in out.items()}; res["count"] = cnt
    pickle.dump(res, open(FN, "wb")); return res
def rows():
    if os.path.exists(FN): return pickle.load(open(FN, "rb"))
    return build()
if __name__ == "__main__":
    import time; t0 = time.time(); R = build(); print(R["count"], "tails;", {k: len(v) for k, v in R.items() if k != "count"}, "built in %.0f s" % (time.time() - t0))
