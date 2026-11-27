"""Exact all-size safe side for a kinase-sharing placement: every vertex value g (<pkl>_V.pkl) must be >= 0 for
W >= W* = max of the candidate forms K_1..K_r (linear, given as strings in n0..).
Test 1: g(K_i + t, n = 1 + m) has only nonnegative coefficients for some i.
Test 2 (leftovers): g >= 0 on every region where K_i is the maximum, by checking g(K_i + t) on that region with the
substitution n_a = n_b + j for the pairwise orderings that decide the maximum (only for the simple orderings found here).
Usage: kshare_safe.py formulas.pkl "K1;K2;..." """
import sys, pickle, time, sympy as sp, flint
path = sys.argv[1]; T = pickle.load(open(path, "rb"))["T"]
V = pickle.load(open(path.replace(".pkl", "_V.pkl"), "rb"))
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
Ks = [sp.sympify(k, locals=loc) for k in sys.argv[2].split(";")]
names = tuple(f"m{t}" for t in range(T)) + ("t",)
ctx = flint.fmpz_mpoly_ctx.get(names, "lex"); G = ctx.gens(); tt = G[T]
NS = {f"n{t}": 1 + G[t] for t in range(T)}
KF = [eval(str(sp.expand(k)).replace("^", "**"), {}, dict(NS)) for k in Ks]
POW = [[1 + 0 * tt] for _ in Ks]
def powk(j, dd):
    while len(POW[j]) <= dd: POW[j].append(POW[j][-1] * (KF[j] + tt))
    return POW[j][dd]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("w",), "lex"); GW = ctxw.gens()
NSW = {f"n{t}": 1 + GW[t] for t in range(T)}; NSW["W"] = GW[T]
t0 = time.time(); cnt = [0] * len(Ks); wfree = 0; open_ = []
for v in V:
    P = eval(v.replace("^", "**"), {}, dict(NSW))
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * GW[0]
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    if set(byd) == {0}:
        if all(c >= 0 for c in P.coeffs()): wfree += 1
        else: open_.append(v)
        continue
    C = {dd: ctx.from_dict(x) for dd, x in byd.items()}; done = False
    for j in range(len(Ks)):
        p = 0 * tt
        for dd, cd in C.items(): p += cd * powk(j, dd)
        if all(c >= 0 for c in p.coeffs()): cnt[j] += 1; done = True; break
    if not done: open_.append(v)
print(f"{path}: {len(V)} vertex values; settled by one form: {cnt}; W-free nonnegative {wfree}; open {len(open_)} ({time.time()-t0:.0f}s)")
for v in open_[:8]: print("   open:", sp.factor(sp.sympify(v, locals=loc)))
pickle.dump(open_, open(path.replace(".pkl", "_open.pkl"), "wb"))
