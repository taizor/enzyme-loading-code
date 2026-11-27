"""Tier-block catalogue for general placements: '2Dk' (kinases T_{t-1}, K; top form at kappa) and 'last1D' (tier L with
one kinase T_{L-1}).  Every block with parallel coordinates (F always covered; for last1D also U_L) must have
nonnegative hull vertex values for W >= n - 1."""
import itertools, collections, sympy as sp
from ks_letters2 import vec2, multisets as ms2
W, n, a, s = sp.symbols("W n a s")
def vec1last(kind, y):
    form = {"Q": 1, "Pp": y - 1, "f": -y}
    if kind == "X": return [({"U": 1}, form, 0)]
    if kind == "C": r = dict(form); r["Pp"] += 1; return [({"U": 1, "Up": 1}, r, 0), ({"Up": 1}, {"Pp": 1}, 1)]
    if kind == "FC": r = dict(form); r["f"] += 1; return [({"U": 1, "F": 1}, r, 0), ({"F": 1}, {"f": 1}, 1)]
    if kind == "uF": return [({"F": 1}, {"f": 1}, 0)]
def minor(opts, vb, lc, rc):
    tot = 0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        ids = [(vb[i], j) if j == 0 else ("car", tuple(sorted(opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < len(ids): continue
        sk = tuple(sorted(map(str, zip(ids, vb))))
        if sk in seen: continue
        seen.add(sk); cols = [opts[i][j] for i, j in enumerate(ch)]
        A = sp.Matrix([[c[0].get(x, 0) for x in lc] for c in cols]); R = sp.Matrix([[c[1].get(x, 0) for x in rc] for c in cols])
        tot += A.det() * R.det() * W ** sum(c[2] for c in cols)
    return sp.expand(tot)
def ms1(size):
    for m in itertools.combinations_with_replacement(["X", "C", "FC", "uF"], size):
        cnt = collections.Counter(m); lab_opts = []; ok = True
        for k, c in cnt.items():
            if k in ("X", "uF") and c > 1: ok = False; break
            lab_opts.append([[(k, l) for l in labs] for labs in ([tuple(range(c))] + ([(0, 0) + tuple(range(1, c - 1))] if c >= 2 else []))])
        if not ok: continue
        for ch in itertools.product(*lab_opts):
            vb = [v for part in ch for v in part]
            if all(x <= 2 for x in collections.Counter(vb).values()): yield vb
def nonneg_vals(e, twoD):
    fs = sorted(e.free_symbols - {W}, key=str); vals = set()
    if twoD:
        grp = collections.defaultdict(dict)
        for f in fs: grp[str(f)[3:]][str(f)[:2]] = f
        keys = sorted(grp)
        for corners in itertools.product(((0, 0), (n, 0), (0, n)), repeat=len(keys)):
            sub = {}
            for k, (c0, c1) in zip(keys, corners):
                if "y0" in grp[k]: sub[grp[k]["y0"]] = c0
                if "y1" in grp[k]: sub[grp[k]["y1"]] = c1
            vals.add(sp.expand(e.subs(sub)))
    else:
        for vv in itertools.product((0, n), repeat=len(fs)): vals.add(sp.expand(e.subs(dict(zip(fs, vv)))))
    def ok(v):
        p = sp.expand(v.subs({n: 1 + a, W: a + s}))
        return p == 0 or all(c >= 0 for c in sp.Poly(p, a, s).coeffs())
    return all(ok(v) for v in vals)
PAR2 = {"U": "P", "F": "f", "Up": "Pp", "K": "zK"}; PAR1 = {"U": "Q", "F": "f", "Up": "Pp"}
res = collections.Counter(); bad = []
for size in range(1, 5):
    for vb in ms2(size):
        for lc in itertools.combinations(["U", "F", "Up", "K"], size):
            if "F" not in lc: continue
            opts = [vec2(k, (sp.Symbol(f"y0_{k}{l}"), sp.Symbol(f"y1_{k}{l}")) if k != "uF" else (0, 0), (sp.Symbol("y0_kap"), sp.Symbol("y1_kap"))) for k, l in vb]
            e = minor(opts, vb, list(lc), [PAR2[c] for c in lc])
            if e == 0: res[("2Dk", "zero")] += 1; continue
            if nonneg_vals(e, True): res[("2Dk", "ok")] += 1
            else: res[("2Dk", "BAD")] += 1; bad.append(("2Dk", vb, lc, e))
for size in range(1, 4):
    for vb in ms1(size):
        for lc in itertools.combinations(["U", "F", "Up"], size):
            if "F" not in lc or "U" not in lc: continue
            opts = [vec1last(k, sp.Symbol(f"p_{k}{l}") if k != "uF" else 0) for k, l in vb]
            e = minor(opts, vb, list(lc), [PAR1[c] for c in lc])
            if e == 0: res[("last1D", "zero")] += 1; continue
            if nonneg_vals(e, False): res[("last1D", "ok")] += 1
            else: res[("last1D", "BAD")] += 1; bad.append(("last1D", vb, lc, e))
for k in sorted(res): print(k, res[k])
for b_ in bad[:10]: print(b_)
