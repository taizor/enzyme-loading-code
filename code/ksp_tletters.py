"""Tier letters of the 20-state transfer (Lemma 67) for K and P on every tier.
Local coordinates of tier t: laws K < P < Up (= U_{t-1}) < U (= U_t); rows zK < zP < Pp (= P_{t-1}) < Pt (= P_t, or Q on
the last tier).  Tier types: 'first' (kin [K], m = 1), 'mid' (kin [T_{t-1}, K]), 'last' (kin [T_{L-1}, K], no kappa).
LETTER SIGN (t-free): (-1)^(eL + eR + so_U + so_Pt), eL = si_U * #{K,P new} + si_P * [K new], eR likewise on rows.
The true sign of Lemma 67 differs by (-1)^((t-1)(a(so) - a(si)) - a(so)), a(s) = s_U + s_Pt, whose product along any
word is 1 (summation by parts; a(init) = a(final) = 0), so words of letters give the vertex formulas exactly.
Usage: ksp_tletters.py check formulas.pkl [stride]     (numeric check of letter words against the universal formulas)"""
import sys, itertools, collections, random, re, pickle
import sympy as sp
STATES = [s for s in itertools.product((0, 1), repeat=6) if s[0] + s[1] + s[2] == s[3] + s[4] + s[5]]
INIT, FINAL = (0, 0, 1, 0, 0, 1), (1, 1, 1, 1, 1, 1)
LO, RO = ["K", "P", "Up", "U"], ["zK", "zP", "Pp", "Pt"]
def routes(typ): return [("K", "zK")] if typ == "first" else [("Up", "Pp"), ("K", "zK")]
def vecs(typ, kind, pos=None, kap=None, W=sp.Symbol("W")):
    """Columns (law dict, row dict, W power) of one variable.  kind: X, C0, C1, FC, uK, uP, uT."""
    if kind == "uK": return [({"K": 1}, {"zK": 1}, 0)]
    if kind == "uP": return [({"P": 1}, {"zP": 1}, 0)]
    if kind == "uT": return [({"U": 1}, {"Pt": 1}, 0)]
    R = routes(typ); row = collections.defaultdict(lambda: 0); row["Pt"] += 1
    if typ == "last":
        row[R[0][1]] -= 1
        for r, (_, z) in enumerate(R): row[z] += pos[r]; row["zP"] -= pos[r]
    else:
        for r, (_, z) in enumerate(R): row[z] += pos[r] - kap[r]; row["zP"] -= pos[r] - kap[r]
    row = dict(row)
    if kind == "X": return [({"U": 1}, row, 0)]
    if kind == "FC":
        r2 = dict(row); r2["zP"] = r2.get("zP", 0) + 1
        return [({"U": 1, "P": 1}, r2, 0), ({"P": 1}, {"zP": 1}, 1)]
    lk, zk = R[int(kind[1])]; r2 = dict(row); r2[zk] = r2.get(zk, 0) + 1
    return [({"U": 1, lk: 1}, r2, 0), ({lk: 1}, {zk: 1}, 1)]
def coords(typ, si, so):
    lw, rw = [], []
    if so[2]: lw.append("U")
    if so[5]: rw.append("Pt")
    if typ != "first" and not si[2]: lw.append("Up")
    if typ != "first" and not si[5]: rw.append("Pp")
    if so[0] and not si[0]: lw.append("K")
    if so[1] and not si[1]: lw.append("P")
    if so[3] and not si[3]: rw.append("zK")
    if so[4] and not si[4]: rw.append("zP")
    return sorted(lw, key=LO.index), sorted(rw, key=RO.index)
def det(M, num):
    if num:
        import numpy as np
        return float(np.linalg.det(np.array(M, float))) if M else 1.0
    return sp.Matrix(M).det() if M else sp.Integer(1)
def minor(cols_opts, lc, rc, W, num, keys=None):
    tot = 0; seen = set(); n = len(cols_opts); keys = keys or list(range(n))
    for ch in itertools.product(*[range(len(o)) for o in cols_opts]):
        ids = [(keys[i], 0) if j == 0 else ("car", tuple(sorted(cols_opts[i][1][0].items()))) for i, j in enumerate(ch)]
        if len(set(ids)) < n: continue
        sk = tuple(sorted(map(str, zip(ids, keys))))
        if sk in seen: continue
        seen.add(sk)
        cols = [cols_opts[i][j] for i, j in enumerate(ch)]
        A = [[c[0].get(x, 0) for x in lc] for c in cols]; R = [[c[1].get(x, 0) for x in rc] for c in cols]
        tot += det(A, num) * det(R, num) * W ** sum(c[2] for c in cols)
    return tot
def letter(typ, cols_opts, W=sp.Symbol("W"), num=False, keys=None):
    """cols_opts: list of vecs(...) for the tier's variables (a repeated variable = list it twice is NOT allowed: a variable
    used both as complex and carrier is the single entry with both options; duplicates are handled by the pattern code)."""
    ins = [INIT] if typ == "first" else STATES
    outs = [FINAL] if typ == "last" else STATES
    M = {}
    for si in ins:
        for so in outs:
            if any(si[a] and not so[a] for a in (0, 1, 3, 4)): continue
            lc, rc = coords(typ, si, so)
            if len(lc) != len(cols_opts) or len(rc) != len(cols_opts): continue
            m = minor(cols_opts, lc, rc, W, num, keys) if cols_opts else 1
            if m == 0: continue
            eL = si[2] * sum(c in ("K", "P") for c in lc) + si[1] * ("K" in lc)
            eR = si[5] * sum(c in ("zK", "zP") for c in rc) + si[4] * ("zK" in rc)
            M[(si, so)] = (-1) ** (eL + eR + so[2] + so[5]) * m
    return M
def word_value(letters):
    vec = {INIT: 1}
    for M in letters:
        nxt = collections.defaultdict(lambda: 0)
        for (si, so), m in M.items():
            if si in vec: nxt[so] += vec[si] * m
        vec = nxt
    return vec.get(FINAL, 0)
def tier_type(t, L): return "first" if t == 0 else ("last" if t == L else "mid")
def pattern_letters(d, pat, val, Wv):
    """Numeric letters of a universal-formula pattern (ksp_ring conventions).  A variable listed twice in pat has the two
    options complex/carrier; ksp_ring's colsum enumerates both copies -- here a repeated variable contributes its vecs twice
    and minor() keeps the choices with distinct ids, exactly as colsum does."""
    T = d["T"]; L = T - 1; tv = collections.defaultdict(list)
    for v in pat:
        t = (0 if v[1] in ("K", "P") else int(v[1][1:])) if v[0] == "u" else v[1]
        tv[t].append(v)
    out = []
    for t in range(T):
        typ = tier_type(t, L); m = 1 if t == 0 else 2; opts = []; keys = [str(v) for v in tv[t]]
        for v in tv[t]:
            if v[0] == "u": kind = {"K": "uK", "P": "uP"}.get(v[1], "uT"); opts.append(vecs(typ, kind, W=Wv)); continue
            kind, lab = v[0], v[-1]
            base = {"X": f"x{t}_{lab}", "C": f"c{v[2] if kind == 'C' else ''}{t}_{lab}", "FC": f"f{t}_{lab}"}[kind]
            pos = [val(f"{base}_{j}") for j in range(m)]
            kap = None if typ == "last" else [val(f"k{t}_{r}") for r in range(m)]
            opts.append(vecs(typ, {"X": "X", "FC": "FC"}.get(kind, f"C{v[2] if kind == 'C' else ''}"), pos, kap, Wv))
        out.append(letter(typ, opts, Wv, num=True, keys=keys))
    return out
if __name__ == "__main__" and sys.argv[1] == "check":
    d = pickle.load(open(sys.argv[2], "rb")); F = d["formulas"]; stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    random.seed(2); bad = n = 0
    for i, (pat, f) in enumerate(F):
        if i % stride: continue
        vals = {"W": 1.517}
        def val(s):
            if s not in vals: vals[s] = random.uniform(-2, 2)
            return vals[s]
        for s in set(re.findall(r"[A-Za-z]\w*", f)): val(s)
        fv = eval(f, {}, dict(vals)); n += 1
        wv = word_value(pattern_letters(d, pat, val, 1.517))
        if abs(wv - fv) > 1e-7 * max(1, abs(fv)):
            bad += 1
            if bad <= 3: print("MISMATCH", pat, wv, fv)
    print(f"{sys.argv[2]}: {n} formulas; letter-word mismatches {bad}")
