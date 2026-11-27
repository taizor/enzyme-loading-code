"""Letters (sector 4-vectors at hull vertices) for the ring end tiers of a general placement S = {a, b}:
 'A0'/'A1': tier a > 0 (kinases T_{a-1}, K; 2D with kappa) as the FIRST ring tier, without/with the outside interface
            (U_{a-1}, P_{a-1});  'B0'/'B1': tier b < L (same local structure) as the LAST ring tier, without/with the
            outside interface (U_b, P_b).  Sector coordinates (law U/K x row p/m) as in ks_letters, plus the interface.
Generic tier: rows P (own top form), Pp (upstream top form), zK, f; laws U, Up (= U_{t-1}), K, F.
Output ks_letters2.pkl {type: set of 4-tuples}.  Usage: ks_letters2.py"""
import itertools, collections, pickle, sympy as sp
W, n = sp.symbols("W n")
def vec2(kind, pos, kap):
    """2D tier with kinases (T_{t-1} -> row Pp, law Up) and (K -> row zK, law K), top form P at kap = (k0, k1)."""
    x0, x1 = pos[0] - kap[0], pos[1] - kap[1]
    base = {"P": 1, "Pp": x0, "zK": x1, "f": -(x0 + x1)}
    if kind == "X": return [({"U": 1}, base, 0)]
    if kind == "C0": r = dict(base); r["Pp"] += 1; return [({"U": 1, "Up": 1}, r, 0), ({"Up": 1}, {"Pp": 1}, 1)]
    if kind == "C1": r = dict(base); r["zK"] += 1; return [({"U": 1, "K": 1}, r, 0), ({"K": 1}, {"zK": 1}, 1)]
    if kind == "FC": r = dict(base); r["f"] += 1; return [({"U": 1, "F": 1}, r, 0), ({"F": 1}, {"f": 1}, 1)]
    if kind == "uF": return [({"F": 1}, {"f": 1}, 0)]
def minor(vb, lc, rc):
    opts = []
    for kind, lab in vb:
        pos = (sp.Symbol(f"y0_{kind}{lab}"), sp.Symbol(f"y1_{kind}{lab}")) if kind != "uF" else (0, 0)
        opts.append(vec2(kind, pos, (sp.Symbol("y0_kap"), sp.Symbol("y1_kap"))))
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
KINDS = ["X", "C0", "C1", "FC", "uF"]
def multisets(size):
    for ms in itertools.combinations_with_replacement(KINDS, size):
        cnt = collections.Counter(ms); lab_opts = []; ok = True
        for k, c in cnt.items():
            if k in ("X", "uF") and c > 1: ok = False; break
            lab_opts.append([[(k, l) for l in labs] for labs in ([tuple(range(c))] + ([(0, 0) + tuple(range(1, c - 1))] if c >= 2 else []))])
        if not ok: continue
        for choice in itertools.product(*lab_opts):
            vb = [v for part in choice for v in part]
            if all(x <= 2 for x in collections.Counter(vb).values()): yield vb
def vertices(exprs):
    fs = sorted(set().union(*[e.free_symbols for e in exprs]) - {W}, key=str)
    grp = collections.defaultdict(dict)
    for f in fs: grp[str(f)[3:]][str(f)[:2]] = f
    keys = sorted(grp)
    for corners in itertools.product(((0, 0), (n, 0), (0, n)), repeat=len(keys)):
        sub = {}
        for k, (c0, c1) in zip(keys, corners):
            if "y0" in grp[k]: sub[grp[k]["y0"]] = c0
            if "y1" in grp[k]: sub[grp[k]["y1"]] = c1
        yield sub
# sector coordinates (law-U, law-K, row-p, row-m) for the four types
SEC = {
 "A0": {"U": ["U", "F"], "K": ["K", "F"], "p": ["P", "f"], "m": ["zK", "f"]},
 "A1": {"U": ["Up", "U", "F"], "K": ["Up", "K", "F"], "p": ["Pp", "P", "f"], "m": ["Pp", "zK", "f"]},
 "B0": {"U": ["K", "F"], "K": ["Up", "F"], "p": ["zK", "f"], "m": ["Pp", "f"]},
 "B1": {"U": ["K", "U", "F"], "K": ["Up", "U", "F"], "p": ["zK", "P", "f"], "m": ["Pp", "P", "f"]},
}
out = {}
for typ, S in SEC.items():
    size = len(S["U"]); letters = set(); nms = 0
    for vb in multisets(size):
        Ms = [minor(vb, S[s], S[r]) for s, r in (("U", "p"), ("U", "m"), ("K", "p"), ("K", "m"))]
        if all(m == 0 for m in Ms): continue
        nms += 1
        for sub in vertices(Ms): letters.add(tuple(sp.expand(m.subs(sub)) for m in Ms))
    letters.discard((0, 0, 0, 0)); out[typ] = letters
    print(typ, "multisets:", nms, "letters:", len(letters), flush=True)
pickle.dump(out, open("ks_letters2.pkl", "wb"))
