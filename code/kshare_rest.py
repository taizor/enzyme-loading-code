"""Leftover vertex values of kshare_safe.py (<pkl>_open.pkl): show g >= 0 for W >= max_i K_i via a convex combination
L = sum_i (a_i / Q) K_i (integers a_i >= 0, sum a_i = Q): since max >= L it suffices that Q^deg * g((A + s)/Q),
A = sum a_i K_i, has only nonnegative coefficients in (m = n - 1, s = Q (W - L)).  flint, exact.
Usage: kshare_rest.py formulas.pkl "K1;K2;..." [Q]"""
import sys, pickle, itertools, sympy as sp, flint
path = sys.argv[1]; T = pickle.load(open(path, "rb"))["T"]; open_ = pickle.load(open(path.replace(".pkl", "_open.pkl"), "rb"))
Q = int(sys.argv[3]) if len(sys.argv) > 3 else 12
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{i}": ns[i] for i in range(T)}; loc["W"] = W
Ks = [sp.expand(sp.sympify(k, locals=loc)) for k in sys.argv[2].split(";")]; r = len(Ks)
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("s",), "lex"); G = ctx.gens(); s = G[T]
NS = {f"n{i}": 1 + G[i] for i in range(T)}
KF = [eval(str(k).replace("^", "**"), {}, dict(NS)) + 0 * s for k in Ks]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("w",), "lex"); GW = ctxw.gens()
NSW = {f"n{i}": 1 + GW[i] for i in range(T)}; NSW["W"] = GW[T]
combos = sorted([a for a in itertools.product(range(Q + 1), repeat=r) if sum(a) == Q], key=lambda a: -max(a))
ok = 0; bad = []
for v in open_:
    P = eval(v.replace("^", "**"), {}, dict(NSW)) + 0 * GW[0]
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    dmax = max(byd); C = {dd: ctx.from_dict(x) for dd, x in byd.items()}; found = None
    for a in combos:
        A = sum((ai * k for ai, k in zip(a, KF)), 0 * s); base = A + s; pw = 1 + 0 * s; h = 0 * s
        for dd in range(dmax + 1):
            if dd in C: h += C[dd] * pw * (Q ** (dmax - dd))
            pw = pw * base
        if all(c >= 0 for c in h.coeffs()): found = a; break
    if found: ok += 1
    else: bad.append(v)
print(f"{path}: {len(open_)} leftover values, settled by a convex combination (Q = {Q}): {ok}; still open {len(bad)}")
for v in bad[:5]: print("   ", sp.factor(sp.sympify(v, locals=loc)))
pickle.dump(bad, open(path.replace(".pkl", "_open2.pkl"), "wb"))
