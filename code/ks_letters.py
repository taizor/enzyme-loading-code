"""Tier letters for TIGHT ring patterns (kinase on the two ends): for each tier type and each variable multiset of the
tight size (first, mid: 2; last: 3), the four sector minors M(Up), M(Um), M(Kp), M(Km) at every hull vertex of the tier.
Output: pickle {typ: set of 4-tuples of sympy expressions in (n, W)}.  Usage: ks_letters.py out.pkl"""
import sys, itertools, collections, pickle, sympy as sp
from ks_catalogue import rowvec, W, n
SEC = {"first": {"U": ["U", "F"], "K": ["B", "F"], "p": ["P", "f"], "m": ["Pp", "f"]},
       "mid":   {"U": ["U", "F"], "K": ["B", "F"], "p": ["P", "f"], "m": ["Pp", "f"]},
       "last":  {"U": ["K", "U", "F"], "K": ["B", "U", "F"], "p": ["Pm", "Q", "f"], "m": ["Pp", "Q", "f"]}}
KINDS = {"first": ["X", "C", "FC", "uF"], "mid": ["X", "C", "FC", "uF"], "last": ["X", "C0", "C1", "FC", "uF"]}
SIZE = {"first": 2, "mid": 2, "last": 3}
def minor(vb, typ, lc, rc):
    opts = []
    for kind, lab in vb:
        if typ == "last": pos = (sp.Symbol(f"y0_{kind}{lab}"), sp.Symbol(f"y1_{kind}{lab}")) if kind != "uF" else (0, 0)
        else: pos = sp.Symbol(f"p_{kind}{lab}") if kind != "uF" else 0
        opts.append(rowvec(kind, typ, pos, sp.Symbol("kap")))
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
def multisets(typ):
    for ms in itertools.combinations_with_replacement(KINDS[typ], SIZE[typ]):
        cnt = collections.Counter(ms); lab_opts = []; ok = True
        for k, c in cnt.items():
            if k in ("X", "uF") and c > 1: ok = False; break
            lab_opts.append([[(k, l) for l in labs] for labs in ([tuple(range(c))] + ([(0, 0) + tuple(range(1, c - 1))] if c >= 2 else []))])
        if not ok: continue
        for choice in itertools.product(*lab_opts):
            vb = [v for part in choice for v in part]
            if all(x <= 2 for x in collections.Counter(vb).values()): yield vb
def vertices(exprs, typ):
    fs = sorted(set().union(*[e.free_symbols for e in exprs]) - {W}, key=str)
    if typ != "last":
        for vals in itertools.product((0, n), repeat=len(fs)): yield dict(zip(fs, vals))
    else:
        grp = collections.defaultdict(dict)
        for f in fs: grp[str(f)[3:]][str(f)[:2]] = f
        keys = sorted(grp)
        for corners in itertools.product(((0, 0), (n, 0), (0, n)), repeat=len(keys)):
            sub = {}
            for k, (c0, c1) in zip(keys, corners):
                if "y0" in grp[k]: sub[grp[k]["y0"]] = c0
                if "y1" in grp[k]: sub[grp[k]["y1"]] = c1
            yield sub
if __name__ == "__main__":
    out = {}
    for typ in ("first", "mid", "last"):
        S = SEC[typ]; letters = set(); nms = 0
        for vb in multisets(typ):
            Ms = [minor(vb, typ, S[s], S[r]) for s, r in (("U", "p"), ("U", "m"), ("K", "p"), ("K", "m"))]
            if all(m == 0 for m in Ms): continue
            nms += 1
            for sub in vertices(Ms, typ):
                letters.add(tuple(sp.expand(m.subs(sub)) for m in Ms))
        letters.discard((0, 0, 0, 0)); out[typ] = letters
        print(typ, "multisets with a nonzero sector:", nms, " distinct vertex letters:", len(letters), flush=True)
    pickle.dump(out, open(sys.argv[1], "wb"))
