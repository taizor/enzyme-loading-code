"""6x6 transfer letters for a kinase on EVERY tier (tier 0: K only, 1D; middle: routes T_{t-1}, K, 2D with top form;
last: routes T_{L-1}, K, 2D).  Letter = (variable multiset, hull vertex) -> matrix M[si][so] = sign * minor.
Generic tier coordinates: laws F, U (own), Up (upstream U_{t-1}), K; rows f, P (or Q), Pp, zK.
Output pickle {type: list of (multiset, sympy Matrix with symbols)} and vertex letter sets.  Usage: ks_tletters.py"""
import itertools, collections, pickle, sympy as sp
W, n = sp.symbols("W n")
STATES = [(0, 0, 0, 0), (1, 1, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1)]
LO = ["F", "U", "K"]; RO = ["f", "P", "zK"]           # in-tier sorted orders (global: Up < F < U < K)
LO = ["Up", "F", "U", "K"]; RO = ["Pp", "f", "P", "zK"]
def vec(typ, kind, pos, kap):
    """typ: 'first' (K only, top form at kap), 'mid' (routes Up/Pp and K, top form at kap), 'last' (routes, no kap)."""
    if typ == "first":
        xi = pos[0] - kap[0]; base = {"P": 1, "zK": xi, "f": -xi}
        routes = [("K", "zK")]
    elif typ == "mid":
        x0, x1 = pos[0] - kap[0], pos[1] - kap[1]; base = {"P": 1, "Pp": x0, "zK": x1, "f": -(x0 + x1)}
        routes = [("Up", "Pp"), ("K", "zK")]
    else:
        y0, y1 = pos; base = {"P": 1, "Pp": y0 - 1, "zK": y1, "f": -(y0 + y1)}
        routes = [("Up", "Pp"), ("K", "zK")]
    if kind == "uF": return [({"F": 1}, {"f": 1}, 0)]
    if kind == "uT": return [({"U": 1}, {"P": 1}, 0)]
    if kind == "uK": return [({"K": 1}, {"zK": 1}, 0)]
    if kind == "X": return [({"U": 1}, base, 0)]
    if kind == "FC": r = dict(base); r["f"] = r.get("f", 0) + 1; return [({"U": 1, "F": 1}, r, 0), ({"F": 1}, {"f": 1}, 1)]
    r_ = int(kind[1]); lk, zk = routes[r_]; r = dict(base); r[zk] = r.get(zk, 0) + 1
    return [({"U": 1, lk: 1}, r, 0), ({lk: 1}, {zk: 1}, 1)]
def coords(typ, si, so):
    lw, rw = ["F"], ["f"]
    if so[1]: lw.append("U"); rw.append("P")
    if typ != "first":
        if not si[1]: lw.append("Up")
        if not si[3]: rw.append("Pp")
    if so[0] and not si[0]: lw.append("K")
    if so[2] and not si[2]: rw.append("zK")
    if so[1] != so[3]:            # law/row choice differ: fix rows separately
        rw = ["f"] + (["P"] if so[3] else []) + ([] if typ == "first" or si[3] else ["Pp"]) + (["zK"] if so[2] and not si[2] else [])
    return sorted(lw, key=LO.index), sorted(rw, key=RO.index)
def minor(typ, vb, lc, rc):
    opts = []
    for kind, lab in vb:
        if typ == "first": pos = (sp.Symbol(f"p0_{kind}{lab}"),); kap = (sp.Symbol("p0_kap"),)
        else: pos = (sp.Symbol(f"y0_{kind}{lab}"), sp.Symbol(f"y1_{kind}{lab}")); kap = (sp.Symbol("y0_kap"), sp.Symbol("y1_kap"))
        opts.append(vec(typ, kind, pos, kap))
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
KINDS = {"first": ["X", "C0", "FC", "uF", "uT", "uK"], "mid": ["X", "C0", "C1", "FC", "uF", "uT"], "last": ["X", "C0", "C1", "FC", "uF"]}
UNIQ = {"X", "uF", "uT", "uK"}
def multisets(typ, size):
    for ms in itertools.combinations_with_replacement(KINDS[typ], size):
        cnt = collections.Counter(ms); lab_opts = []; ok = True
        for k, c in cnt.items():
            if k in UNIQ and c > 1: ok = False; break
            lab_opts.append([[(k, l) for l in labs] for labs in ([tuple(range(c))] + ([(0, 0) + tuple(range(1, c - 1))] if c >= 2 else []))])
        if not ok: continue
        for ch in itertools.product(*lab_opts):
            vb = [v for part in ch for v in part]
            if all(x <= 2 for x in collections.Counter(vb).values()): yield vb
def trans(typ):
    ins = [(0, 1, 0, 1)] if typ == "first" else STATES
    outs = [(1, 1, 1, 1)] if typ == "last" else STATES
    for si in ins:
        for so in outs:
            if si[0] and not so[0] or si[2] and not so[2]: continue
            yield si, so
def letter_matrix(typ, vb):
    M = {}
    for si, so in trans(typ):
        lc, rc = coords(typ, si, so)
        if len(lc) != len(vb) or len(rc) != len(vb): continue
        m = minor(typ, vb, lc, rc)
        if m == 0: continue
        sg = (-1) ** (si[0] * (len(lc) - ("K" in lc)) + si[2] * (len(rc) - ("zK" in rc)))
        M[(si, so)] = sg * m
    return M
if __name__ == "__main__":
    out = {}
    for typ in ("first", "mid", "last"):
        res = []
        for size in range(1, 5):
            for vb in multisets(typ, size):
                M = letter_matrix(typ, vb)
                if M: res.append((vb, M))
        out[typ] = res; print(typ, "multisets with a nonzero entry:", len(res), flush=True)
    pickle.dump(out, open("ks_tletters_sym.pkl", "wb"))
