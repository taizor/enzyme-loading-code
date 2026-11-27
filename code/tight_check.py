"""Exact safe-side test of ALL tight-chain hull vertex values on T tiers (one phosphatase), built from the 4-state transfer
matrices (chain_transfer4.py) instead of universal formulas.

Tight chain: tier-0 part of size 2 counting u_E1, one species in every middle tier, two species in the last tier, no u_P and
no internal u_K (the only universal formulas that do not factor at a cut; see cut2_check.py / reduction_check.py).
Hull: middle tiers xi = +-n (X, KX) or +-n - 1 (PX) [formula affine in xi]; tier 0: corners of (positions, kappa_0) in the
box (q in [-1, n-1], others in [0, n]); last tier: corners of the positions (translation invariant, kappa_L = 0).
Test: g(W = K_w + t, n = 1 + m) has only nonnegative coefficients for some grammar word w (casc_grammar2.words); values that
fail every word are written to tight_T{T}_rest.pkl (for even T they are tested against Q_T separately).
Usage: python3 tight_check.py T [nproc]"""
import sys, os, itertools, pickle, time, sympy as sp, flint
from multiprocessing import Pool
from casc_grammar2 import words, ev
T = int(sys.argv[1]); NP = int(sys.argv[2]) if len(sys.argv) > 2 else 2; L = T - 2
Ws = sp.Symbol("W"); nS = sp.symbols(f"n0:{T}")
ST = [("F", "Y"), ("F", "V"), ("E", "Y"), ("E", "V")]
# ---------------- boundary blocks (sympy) ----------------
def obj(kind, t, xi):
    Fm = ("F", t - 1)
    if kind == "u": return [(0, {Fm: 1}, {("y", t): 1})]
    law = {("F", t): 1}
    if kind == "KX": law[Fm] = 1
    if kind == "PX": law["e1"] = 1
    row = {("y", t): xi + (0 if kind == "X" else 1), "w": -xi, ("y", t + 1): 1}
    out = [(0, law, row)]
    if kind == "KX": out.append((1, {Fm: 1}, {("y", t): 1}))
    if kind == "PX": out.append((1, {"e1": 1}, {"w": 1}))
    return out
def block(vars_, t, lrows, ccols):
    """vars_: list of (kind, label, xi); a repeated (kind, label) is ONE squared variable (unordered choices)."""
    opts = [obj(k, t, x) for k, _, x in vars_]; tot = 0
    for ci in itertools.product(*[range(len(o)) for o in opts]):
        if any(vars_[i][:2] == vars_[j][:2] and ci[i] > ci[j] for i in range(len(ci)) for j in range(i + 1, len(ci))): continue
        ch = [opts[i][k] for i, k in enumerate(ci)]
        Lm = sp.Matrix(len(lrows), len(ch), lambda i, j: ch[j][1].get(lrows[i], 0))
        Rm = sp.Matrix(len(ccols), len(ch), lambda i, j: ch[j][2].get(ccols[i], 0))
        tot += Ws ** sum(o[0] for o in ch) * Lm.det() * Rm.det()
    return sp.expand(tot)
def left_vec(vars_):
    out = []
    for a, b in ST:
        lr = [("F", -1), ("F", 0) if a == "F" else "e1"]; cc = [("y", 0), ("y", 1) if b == "Y" else "w"]
        out.append(block(vars_, 0, lr, cc))
    return out
def right_vec(vars_):
    t = T - 1; out = []
    for a, b in ST:
        lr = [("F", t), "e1"] if a == "F" else [("F", t - 1), ("F", t)]
        cc = [("y", t + 1), "w"] if b == "Y" else [("y", t), ("y", t + 1)]
        out.append(block(vars_, t, lr, cc))
    return out
def box(kind, n): return (-1, n - 1) if kind == "PX" else (0, n)
# tier-0 end sets (u = u_E1) and last-tier end sets; ('KX',1),('KX',1) = squared variable
E0 = [[("u", 0), ("X", 1)], [("u", 0), ("KX", 1)], [("u", 0), ("PX", 1)], [("X", 1), ("KX", 1)], [("X", 1), ("PX", 1)],
      [("KX", 1), ("PX", 1)], [("KX", 1), ("KX", 2)], [("KX", 1), ("KX", 1)], [("PX", 1), ("PX", 2)], [("PX", 1), ("PX", 1)]]
EL = [[("X", 1), ("KX", 1)], [("X", 1), ("PX", 1)], [("KX", 1), ("PX", 1)], [("KX", 1), ("KX", 2)], [("KX", 1), ("KX", 1)],
      [("PX", 1), ("PX", 2)], [("PX", 1), ("PX", 1)]]
def corners_left(E):
    n = nS[0]; spec = [(k, l) for k, l in E if k != "u"]; uniq = list(dict.fromkeys(spec))
    out = set()
    for kap in (0, n):
        for pos in itertools.product(*[box(k, n) for k, l in uniq]):
            xi = dict(zip(uniq, [p - kap for p in pos]))
            vars_ = [(k, l, 0 if k == "u" else xi[(k, l)]) for k, l in E]
            out.add(tuple(left_vec(vars_)))
    return out
def corners_right(E):
    n = nS[T - 1]; uniq = list(dict.fromkeys(E)); out = set()
    for pos in itertools.product(*[box(k, n) for k, l in uniq]):
        xi = dict(zip(uniq, pos)); out.add(tuple(right_vec([(k, l, xi[(k, l)]) for k, l in E])))
    return out
# ---------------- flint ----------------
names = tuple(f"m{i}" for i in range(T)) + ("W",)
ctx = flint.fmpz_mpoly_ctx.get(names, "lex"); G = ctx.gens(); Wf = G[T]
NSUB = {f"n{i}": 1 + G[i] for i in range(T)}; NSUB["W"] = Wf
def fl(e): v = eval(str(e).replace("^", "**"), {}, dict(NSUB)); return v + 0 * Wf
def mid(kind, sgn, t):
    n = 1 + G[t]; xi = (sgn * n) if kind != "PX" else (sgn * n - 1)
    Z = 0 * Wf
    if kind == "X": return [[1 + Z, -xi, Z, Z], [Z, -xi, Z, Z], [Z] * 4, [Z] * 4]
    if kind == "KX": return [[1 + Z, -xi, Z, Z], [Z, -(xi + 1), Z, Z], [Z, Z, Z - 1, xi], [Z, Z, Z, Wf + xi + 1]]
    return [[1 + Z, -xi, 1 + Z, Wf - xi], [Z, -(xi + 1), Z, -(xi + 1)], [Z] * 4, [Z] * 4]
LET = [(k, s) for k in ("X", "KX", "PX") for s in (1, -1)]
# ---------------- word test ----------------
WORDS = words(T)
ctxt = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); GT = ctxt.gens(); tt = GT[T]
NT = {f"n{i}": 1 + GT[i] for i in range(T)}
KS = [eval(str(sp.expand(ev(w, list(nS)))).replace("^", "**"), {}, dict(NT)) + 0 * tt for w in WORDS]
POW = [[1 + 0 * tt] for _ in WORDS]; order = list(range(len(WORDS)))
def powk(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * (KS[j] + tt))
    return POW[j][d]
def test(dct):
    byd = {}
    for e, c in dct.items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    C = {d: ctxt.from_dict(v) for d, v in byd.items()}
    for pos, j in enumerate(order):
        p = 0 * tt
        for d, cd in C.items(): p += cd * powk(j, d)
        if all(c >= 0 for c in p.coeffs()):
            order.insert(0, order.pop(pos)); return j
    return None
# ---------------- driver ----------------
LV = RV = None
def init():
    global LV, RV
    LV, RV = pickle.load(open(f"tight_T{T}_bnd.pkl", "rb"))
    LV = [[fl(x) for x in v] for v in LV]; RV = [[fl(x) for x in v] for v in RV]
def work(li):
    """all middle sequences for left vector li; returns (#values, #zero, {word: count}, failures)."""
    if LV is None: init()
    v0 = LV[li]; seen = set(); cnt = {}; fails = []; nz = 0; nv = 0
    def rec(v, t):
        nonlocal nz, nv
        if t == L + 1:
            for r in RV:
                g = sum((a * b for a, b in zip(v, r)), 0 * Wf)
                if g == 0: nz += 1; continue
                key = hash(tuple(sorted(g.to_dict().items())))
                if key in seen: continue
                seen.add(key); nv += 1
                j = test(g.to_dict())
                if j is None: fails.append(str(g))
                else: cnt[j] = cnt.get(j, 0) + 1
            return
        for k, s in LET:
            M = mid(k, s, t)
            w = [sum((v[i] * M[i][j] for i in range(4)), 0 * Wf) for j in range(4)]
            if all(x == 0 for x in w): continue
            rec(w, t + 1)
    rec(v0, 1)
    return li, nv, nz, cnt, fails
if __name__ == "__main__":
    t0 = time.time(); BP = f"tight_T{T}_bnd.pkl"
    if not os.path.exists(BP):
        lv = set(); rv = set()
        for E in E0: lv |= corners_left(E)
        for E in EL: rv |= corners_right(E)
        lv = [v for v in lv if any(x != 0 for x in v)]; rv = [v for v in rv if any(x != 0 for x in v)]
        pickle.dump((sorted(lv, key=str), sorted(rv, key=str)), open(BP, "wb"))
    lv, rv = pickle.load(open(BP, "rb"))
    print(f"T = {T}: {len(lv)} left vectors, {len(rv)} right vectors, {6 ** L} middle sequences, {len(WORDS)} words ({time.time()-t0:.0f}s)", flush=True)
    tot = {}; NV = NZ = 0; FAIL = []
    SKIP = set(int(x) for x in os.environ.get("TIGHT_SKIP", "").split(",") if x)   # left vectors already done (resume)
    todo = [i for i in range(len(lv)) if i not in SKIP]
    with Pool(NP, maxtasksperchild=4) as pool:                                   # fresh worker per left vector (memory)
        for li, nv, nz, cnt, fails in pool.imap_unordered(work, todo):
            NV += nv; NZ += nz; FAIL += fails
            for j, c in cnt.items(): tot[WORDS[j]] = tot.get(WORDS[j], 0) + c
            print(f"  left {li}: {nv} distinct nonzero values, {len(fails)} open ({time.time()-t0:.0f}s) words {sorted(cnt.items())}", flush=True)
    print(f"T = {T}: {NV} values (distinct per left vector), zero {NZ}; settled by one word: {NV - len(FAIL)}; open {len(FAIL)}")
    for w, c in sorted(tot.items(), key=lambda kv: -kv[1]): print("   ", " ".join(w), c)
    pickle.dump(FAIL, open(f"tight_T{T}_rest.pkl", "wb"))
    print(f"done {time.time()-t0:.0f}s")
