"""Factor-wise certificate for leftover vertex values (<pkl>_open.pkl) of a kinase-sharing placement.
Each value g is factored over Z[m, W] (n = 1 + m).  An irreducible factor f gets sign +1 (resp. -1) if f(K_j + t)
(resp. -f(K_j + t)) has only nonnegative coefficients in (m, t) for some candidate form K_j; then f has that sign for
all W >= max_j K_j.  g is certified >= 0 if every factor gets a sign and the signed product is +1 (factors with even
exponent need no sign).  Values not certified are written to <pkl>_open2.pkl.
Usage: kshare_factor.py formulas.pkl "K1;K2;..." """
import sys, pickle, time, sympy as sp, flint
path = sys.argv[1]; T = pickle.load(open(path, "rb"))["T"]
import os, itertools
IN = os.environ.get("IN", "_open.pkl"); OUTS = os.environ.get("OUT", "_open2.pkl"); QC = int(os.environ.get("QC", "0"))
open_ = pickle.load(open(path.replace(".pkl", IN), "rb"))
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
Ks = [sp.sympify(k, locals=loc) for k in sys.argv[2].split(";")]
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("t",), "lex"); G = ctx.gens(); tt = G[T]
KF = [eval(str(sp.expand(k)).replace("^", "**"), {}, {f"n{t}": 1 + G[t] for t in range(T)}) for k in Ks]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("w",), "lex"); GW = ctxw.gens()
NSW = {f"n{t}": 1 + GW[t] for t in range(T)}; NSW["W"] = GW[T]
def subst(f, j):
    out = 0 * tt; Kt = KF[j] + tt; pw = {0: 1 + 0 * tt}
    for e, c in f.to_dict().items():
        d = e[T]
        if d not in pw: pw[d] = Kt ** d
        out += c * ctx.from_dict({tuple(e[:T]) + (0,): 1}) * pw[d]
    return out
def nonneg(p): return all(c >= 0 for c in p.coeffs())
CC = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("s",), "lex"); GC = CC.gens()
KC = [eval(str(sp.expand(k)).replace("^", "**"), {}, {f"n{t}": 1 + GC[t] for t in range(T)}) + 0 * GC[T] for k in Ks]
COMBOS = sorted([a for a in itertools.product(range(QC + 1), repeat=len(Ks)) if sum(a) == QC], key=lambda a: -max(a)) if QC else []
def subst_convex(f, a):
    """Q^deg f(W = (sum a_j K_j + s)/Q), n = 1 + m; nonnegative coefficients in (m, s) give f >= 0 for W >= sum a_j K_j / Q."""
    base = sum((ai * k for ai, k in zip(a, KC)), 0 * GC[T]) + GC[T]; dmax = f.degrees()[T]; out = 0 * GC[T]; pw = {}
    for e, c in f.to_dict().items():
        dd = e[T]
        if dd not in pw: pw[dd] = base ** dd * QC ** (dmax - dd)
        out += c * CC.from_dict({tuple(e[:T]) + (0,): 1}) * pw[dd]
    return out
def sign(f):
    for j in range(len(Ks)):
        p = subst(f, j)
        if nonneg(p): return 1
        if nonneg(-p): return -1
    for a in COMBOS:
        p = subst_convex(f, a)
        if nonneg(p): return 1
        if nonneg(-p): return -1
    return 0
t0 = time.time(); ok = 0; left = []
for v in open_:
    P = eval(v.replace("^", "**"), {}, dict(NSW))
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * GW[0]
    c, facs = P.factor(); s = 1 if c > 0 else -1; good = True
    for f, e in facs:
        if e % 2 == 0: continue
        sf = sign(f)
        if sf == 0: good = False; break
        s *= sf
    if good and s == 1: ok += 1
    else: left.append(v)
print(f"{path}: {len(open_)} leftover values; certified factor-wise: {ok}; still open {len(left)} ({time.time()-t0:.0f}s)")
for v in left[:8]: print("   open:", sp.factor(sp.sympify(v, locals=loc)))
pickle.dump(left, open(path.replace(".pkl", OUTS), "wb"))
