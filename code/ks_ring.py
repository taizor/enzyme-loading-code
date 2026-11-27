"""Kinase K on the two ends of a T-tier path (S = {0, L}).  Ring coordinates and the 4-sector formula for tight patterns.
Laws: K, U_0..U_L, F_0..F_L.  Rows: Pm (= z_K), P_0..P_{L-1} (top forms), Q (= e_{U_L}), f_0..f_L.
  tier t < L (kinase B_t = K for t = 0, T_{t-1} otherwise; P_{t-1} = Pm for t = 0; xi = position - kappa_t):
    X : law U_t           row P_t + xi (P_{t-1} - f_t)
    C : law U_t + B_t     row P_t + P_{t-1} + xi (P_{t-1} - f_t);   carrier: law B_t, row P_{t-1}, factor W
    FC: law U_t + F_t     row f_t + P_t + xi (P_{t-1} - f_t);       carrier: law F_t, row f_t, factor W
  tier L (positions y = (y0, y1) along T_{L-1} and K):  form = Q + (y0 - 1) P_{L-1} + y1 Pm - (y0 + y1) f_L
    X : law U_L, row form;  C0 (T_{L-1}): law U_L + U_{L-1}, row P_{L-1} + form, carrier (U_{L-1}, P_{L-1});
    C1 (K): law U_L + K, row Pm + form, carrier (K, Pm);  FC: law U_L + F_L, row f_L + form, carrier (F_L, f_L)
  u_K: (K, Pm);  u_F_t: (F_t, f_t);  u_T_t: (U_t, P_t).
TIGHT pattern: no u_K, no u_T, two variables on every tier t < L, three on tier L.  Then
  coefficient = sum over law sectors s in {U, K} and row sectors r in {p, m} of sign * prod_t M_t(s, r),
  M_t = sum over the tier's carrier choices of (law minor)(row minor) W^k on the tier's sector coordinates.
Usage: ks_ring.py ksu_T3_02.pkl   (verifies the CB sum in ring coordinates and the sector formula on every pattern)"""
import sys, pickle, re, itertools, random
import numpy as np
def coords(T):
    L = T - 1
    laws = ["K"] + [f"U{t}" for t in range(T)] + [f"F{t}" for t in range(T)]
    rows = ["Pm"] + [f"P{t}" for t in range(L)] + ["Q"] + [f"f{t}" for t in range(T)]
    return laws, rows
def vecs(v, T, val, kin):
    """list of (law dict, row dict, W power) column options of variable v; val(sym) gives numeric symbol values."""
    L = T - 1
    if v[0] == "u":
        e = v[1]
        if e == "K": return [({"K": 1}, {"Pm": 1}, 0)]
        if e[0] == "F": return [({e: 1}, {"f" + e[1:]: 1}, 0)]
        t = int(e[1:]); return [({f"U{t}": 1}, {f"P{t}": 1}, 0)]
    kind, t = v[0], v[1]; lab = v[-1]
    Pprev = "Pm" if t == 0 else f"P{t-1}"
    if t < L:
        if kind == "X": pos = val(f"x{t}_{lab}_0")
        elif kind == "C": pos = val(f"c0{t}_{lab}_0")
        else: pos = val(f"f{t}_{lab}_0")
        xi = pos - val(f"k{t}_0")
        base = {f"P{t}": 1.0}; base[Pprev] = base.get(Pprev, 0) + xi; base[f"f{t}"] = base.get(f"f{t}", 0) - xi
        if kind == "X": return [({f"U{t}": 1}, base, 0)]
        if kind == "C":
            B = "K" if t == 0 else f"U{t-1}"; r = dict(base); r[Pprev] = r.get(Pprev, 0) + 1
            return [({f"U{t}": 1, B: 1}, r, 0), ({B: 1}, {Pprev: 1}, 1)]
        r = dict(base); r[f"f{t}"] = r.get(f"f{t}", 0) + 1
        return [({f"U{t}": 1, f"F{t}": 1}, r, 0), ({f"F{t}": 1}, {f"f{t}": 1}, 1)]
    # tier L
    if kind == "X": y = (val(f"x{L}_{lab}_0"), val(f"x{L}_{lab}_1"))
    elif kind == "C": y = (val(f"c{v[2]}{L}_{lab}_0"), val(f"c{v[2]}{L}_{lab}_1"))
    else: y = (val(f"f{L}_{lab}_0"), val(f"f{L}_{lab}_1"))
    form = {"Q": 1.0, f"P{L-1}": y[0] - 1, "Pm": y[1], f"f{L}": -(y[0] + y[1])}
    if kind == "X": return [({f"U{L}": 1}, form, 0)]
    if kind == "C":
        if v[2] == 0: B, R = f"U{L-1}", f"P{L-1}"
        else: B, R = "K", "Pm"
        r = dict(form); r[R] = r.get(R, 0) + 1
        return [({f"U{L}": 1, B: 1}, r, 0), ({B: 1}, {R: 1}, 1)]
    r = dict(form); r[f"f{L}"] = r.get(f"f{L}", 0) + 1
    return [({f"U{L}": 1, f"F{L}": 1}, r, 0), ({f"F{L}": 1}, {f"f{L}": 1}, 1)]
def key(c): return (tuple(sorted(c[0].items())), tuple(sorted((k, round(x, 12)) for k, x in c[1].items())), c[2])
def cb(pat, T, val, Wv):
    laws, rows = coords(T); li = {n: i for i, n in enumerate(laws)}; ri = {n: i for i, n in enumerate(rows)}
    opts = [vecs(v, T, val, None) for v in pat]; tot = 0.0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        cols = [opts[i][j] for i, j in enumerate(ch)]
        # distinct columns: carrier columns of the same enzyme coincide; identical own columns of one variable too
        ids = [(pat[i] if j == 0 else ("carrier", tuple(sorted(opts[i][1][0].items())))) for i, j in enumerate(ch)]
        ids2 = [(pat[i], j) if j == 0 else ids[i] for i, j in enumerate(ch)]
        if len(set(ids2)) < len(ids2): continue
        sk = tuple(sorted(map(str, zip(ids2, pat))))
        if sk in seen: continue
        seen.add(sk)
        A = np.zeros((len(cols), len(laws))); R = np.zeros((len(cols), len(rows)))
        for k, (lw, rw, _) in enumerate(cols):
            for n, x in lw.items(): A[k, li[n]] = x
            for n, x in rw.items(): R[k, ri[n]] = x
        tot += np.linalg.det(A) * np.linalg.det(R) * Wv ** sum(c[2] for c in cols)
    return tot
def vtier(v, T):
    if v[0] == "u": return None if v[1] == "K" else int(v[1][1:])
    return v[1]
def is_tight(pat, T):
    L = T - 1
    if ("u", "K") in pat or any(v[0] == "u" and v[1][0] == "T" for v in pat): return False
    cnt = [sum(1 for v in pat if vtier(v, T) == t) for t in range(T)]
    return all(c == 2 for c in cnt[:L]) and cnt[L] == 3
def sector_coords(T, s, r):
    L = T - 1; lc = []; rc = []
    for t in range(T):
        if s == "U": lc.append([f"U{t}", f"F{t}"] if t < L else ["K", f"U{L}", f"F{L}"])
        else: lc.append(["K", "F0"] if t == 0 else ([f"U{t-1}", f"F{t}"] if t < L else [f"U{L-1}", f"U{L}", f"F{L}"]))
        if r == "p": rc.append([f"P{t}", f"f{t}"] if t < L else ["Pm", "Q", f"f{L}"])
        else: rc.append(["Pm", "f0"] if t == 0 else ([f"P{t-1}", f"f{t}"] if t < L else [f"P{L-1}", "Q", f"f{L}"]))
    return lc, rc
def perm_sign(seq, order):
    idx = [order.index(x) for x in seq]; s = 1
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if idx[i] > idx[j]: s = -s
    return s
def tier_M(vars_t, T, val, Wv, lcoords, rcoords):
    """sum over carrier choices of det(law minor) det(row minor) W^k for the variables of one tier."""
    opts = [vecs(v, T, val, None) for v in vars_t]; tot = 0.0; seen = set()
    for ch in itertools.product(*[range(len(o)) for o in opts]):
        ids = [(vars_t[i], j) if j == 0 else ("carrier", tuple(sorted(opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < len(ids): continue
        sk = tuple(sorted(map(str, zip(ids, vars_t))))
        if sk in seen: continue
        seen.add(sk)
        # a doubled complex: own + carrier counted once (its two copies are interchangeable)
        cols = [opts[i][j] for i, j in enumerate(ch)]
        A = np.array([[c[0].get(n, 0) for n in lcoords] for c in cols], float)
        R = np.array([[c[1].get(n, 0) for n in rcoords] for c in cols], float)
        tot += np.linalg.det(A) * np.linalg.det(R) * Wv ** sum(c[2] for c in cols)
    # de-duplicate the symmetric choices of a doubled variable (own/carrier vs carrier/own)
    return tot
def sector_sum(pat, T, val, Wv):
    laws, rows = coords(T); tiers = [[v for v in pat if vtier(v, T) == t] for t in range(T)]
    tot = 0.0; parts = {}
    for s in "UK":
        for r in "pm":
            lc, rc = sector_coords(T, s, r)
            sg = perm_sign([c for b in lc for c in b], laws) * perm_sign([c for b in rc for c in b], rows)
            # the rows of the big matrices are the variables in tier order: same order on both sides, sign cancels
            prod = 1.0
            for t in range(T): prod *= tier_M(tiers[t], T, val, Wv, lc[t], rc[t])
            parts[s + r] = sg * prod; tot += sg * prod
    return tot, parts
if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb")); T = d["T"]; F = d["formulas"]; random.seed(3)
    nt = 0; bad_cb = 0; bad_sec = 0; ratio = set()
    for pat, f in F:
        syms = set(re.findall(r"[A-Za-z]\w*", f)) | {f"k{t}_0" for t in range(T - 1)}
        vals = {}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        Wv = 1.731; vals["W"] = Wv
        for s in syms: val(s)
        fv = eval(f.replace("^", "**"), {}, dict(vals))
        c = cb(pat, T, val, Wv)
        if abs(c - fv) > 1e-7 * max(1, abs(fv)):
            bad_cb += 1
            if abs(fv) > 1e-9: ratio.add(round(c / fv, 6))
        if is_tight(pat, T):
            nt += 1; s, _ = sector_sum(pat, T, val, Wv)
            if abs(s - fv) > 1e-7 * max(1, abs(fv)): bad_sec += 1
    print(f"T = {T}: {len(F)} formulas, CB in ring coordinates mismatches {bad_cb} (ratios {sorted(ratio)[:6]}); tight {nt}, sector-formula mismatches {bad_sec}")
