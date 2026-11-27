"""Catalogue of tier blocks M_b for kinase-ends sharing (ring coordinates, parallel coordinate sets).
Tier types: 'first' (tier 0, kinase K), 'mid' (kinase T_{t-1}), 'last' (kinases T_{L-1} and K, 2D positions).
For every multiset of tier variables (labels distinct or repeated) and every parallel coordinate subset of the right
size, compute M symbolically (sympy), then all hull vertex values (1D: each position and kappa in {0, n}; 2D: triangle
corners) and test nonnegativity for W >= n - 1 (substitute n = 1 + a, W = a + s: nonnegative coefficients), or report.
Usage: ks_catalogue.py"""
import itertools, sympy as sp, collections
W, n, a, s = sp.symbols("W n a s")
def rowvec(kind, typ, pos, kap):
    """ring rows/laws for a tier at index t (generic): coordinates 'U','F','B' (U_t, F_t, upstream law U_{t-1} or K) and
    rows 'P','f','Pp' (P_t, f_t, P_{t-1} or Pm); for 'last': laws 'U','F','B','K', rows 'Q','f','Pp','Pm'."""
    if typ != "last":
        xi = pos - kap
        base = {"P": 1, "Pp": xi, "f": -xi}
        if kind == "X": return [({"U": 1}, base, 0)]
        if kind == "C": r = dict(base); r["Pp"] += 1; return [({"U": 1, "B": 1}, r, 0), ({"B": 1}, {"Pp": 1}, 1)]
        if kind == "FC": r = dict(base); r["f"] += 1; return [({"U": 1, "F": 1}, r, 0), ({"F": 1}, {"f": 1}, 1)]
        if kind == "uF": return [({"F": 1}, {"f": 1}, 0)]
    y0, y1 = pos
    form = {"Q": 1, "Pp": y0 - 1, "Pm": y1, "f": -(y0 + y1)}
    if kind == "X": return [({"U": 1}, form, 0)]
    if kind == "C0": r = dict(form); r["Pp"] += 1; return [({"U": 1, "B": 1}, r, 0), ({"B": 1}, {"Pp": 1}, 1)]
    if kind == "C1": r = dict(form); r["Pm"] += 1; return [({"U": 1, "K": 1}, r, 0), ({"K": 1}, {"Pm": 1}, 1)]
    if kind == "FC": r = dict(form); r["f"] += 1; return [({"U": 1, "F": 1}, r, 0), ({"F": 1}, {"f": 1}, 1)]
    if kind == "uF": return [({"F": 1}, {"f": 1}, 0)]
PARR = {"U": "P", "F": "f", "B": "Pp"}
PARL = {"U": "Q", "F": "f", "B": "Pp", "K": "Pm"}
def M(vars_b, typ, lc):
    par = PARL if typ == "last" else PARR; rc = [par[c] for c in lc]
    opts = []
    syms = {}
    for i, (kind, lab) in enumerate(vars_b):
        if typ == "last": pos = (sp.Symbol(f"y0_{kind}{lab}"), sp.Symbol(f"y1_{kind}{lab}")) if kind != "uF" else (0, 0)
        else: pos = sp.Symbol(f"p_{kind}{lab}") if kind != "uF" else 0
        opts.append(rowvec(kind, typ, pos, sp.Symbol("kap")))
    tot = 0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        ids = [(vars_b[i], j) if j == 0 else ("car", tuple(sorted(opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < len(ids): continue
        sk = tuple(sorted(map(str, zip(ids, vars_b))))
        if sk in seen: continue
        seen.add(sk); cols = [opts[i][j] for i, j in enumerate(ch)]
        A = sp.Matrix([[c[0].get(x, 0) for x in lc] for c in cols]); R = sp.Matrix([[c[1].get(x, 0) for x in rc] for c in cols])
        tot += A.det() * R.det() * W ** sum(c[2] for c in cols)
    return sp.expand(tot)
def vertex_values(expr, typ):
    fs = sorted(expr.free_symbols - {W}, key=str); out = set()
    if typ != "last":
        for vals in itertools.product((0, n), repeat=len(fs)): out.add(sp.expand(expr.subs(dict(zip(fs, vals)))))
    else:
        grp = collections.defaultdict(dict)
        for f in fs: grp[str(f)[3:]][str(f)[:2]] = f
        keys = sorted(grp)
        for corners in itertools.product(((0, 0), (n, 0), (0, n)), repeat=len(keys)):
            sub = {}
            for k, (c0, c1) in zip(keys, corners):
                if "y0" in grp[k]: sub[grp[k]["y0"]] = c0
                if "y1" in grp[k]: sub[grp[k]["y1"]] = c1
            out.add(sp.expand(expr.subs(sub)))
    return out
def nonneg(v, shift):
    e = sp.expand(v.subs({n: 1 + a, W: shift + s}))
    if e == 0: return True
    return all(c >= 0 for c in sp.Poly(e, a, s).coeffs())
if __name__ == "__main__":
    KINDS = {"first": ["X", "C", "FC", "uF"], "mid": ["X", "C", "FC", "uF"], "last": ["X", "C0", "C1", "FC", "uF"]}
    LCOORDS = {"first": ["U", "F", "B"], "mid": ["U", "F", "B"], "last": ["U", "F", "B", "K"]}
    res = collections.Counter(); bad = []
    for typ in ("first", "mid", "last"):
        kinds = KINDS[typ]
        for size in range(1, len(LCOORDS[typ]) + 1):
            for ms in itertools.combinations_with_replacement(kinds, size):
                # labels: repeated kinds may be the same variable (squared complex) or distinct labels
                cnt = collections.Counter(ms); lab_opts = []
                for k, c in cnt.items():
                    if k in ("X", "uF") and c > 1: lab_opts = None; break
                    lab_opts.append([[(k, l) for l in labs] for labs in ([tuple(range(c))] + ([(0, 0) + tuple(range(1, c - 1))] if c >= 2 and k not in ("X", "uF") else []))])
                if lab_opts is None: continue
                for choice in itertools.product(*lab_opts):
                    vb = [v for part in choice for v in part]
                    if any(c > 2 for c in collections.Counter(vb).values()): continue
                    for lc in itertools.combinations(LCOORDS[typ], size):
                        e = M(vb, typ, list(lc))
                        if e == 0: res[(typ, "zero")] += 1; continue
                        vv = vertex_values(e, typ)
                        sh = n - 1
                        ok = all(nonneg(v, sh) for v in vv)
                        okneg = all(nonneg(-v, sh) for v in vv)
                        res[(typ, "nonneg" if ok else ("nonpos" if okneg else "MIXED"))] += 1
                        if not ok: bad.append((typ, vb, lc, e, "nonpos" if okneg else "MIXED"))
    for k in sorted(res): print(k, res[k])
    for b in bad[:40]: print(b)
