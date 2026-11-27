"""Exact safe-side test for an assignment, candidates taken from a hull scan (casc_hull_scan4 *_scan4_N.pkl):
critical values W - K (linear) and W^2 - B W - C (quadratic, largest root R; R >= B when C >= 0 coefficientwise).
Stage 1: every vertex value g with all coefficients of g(L + t, 1 + m) >= 0 for some lower bound L in {K_i, B_j}.
Stage 2 (leftovers): monic quadratic g with g - Q_j linear and >= 0 at W = B_j + t; else factor by factor (each factor,
up to sign, settled by stage 1 or by the quadratic test, or by alpha^2 Q_j(beta/alpha) <= 0 for a linear factor).
Usage: casc_assign_safe.py T formulas.pkl hullV.pkl scan.pkl [nproc]"""
import sys, pickle, time, flint, sympy as sp
from multiprocessing import Pool
T = int(sys.argv[1]); VP = sys.argv[3]; SP = sys.argv[4]; NP = int(sys.argv[5]) if len(sys.argv) > 5 else 2
N = sp.symbols(f"n0:{T}"); Ws = sp.Symbol("W"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = Ws
crit = pickle.load(open(SP, "rb"))["crit"]
LIN, QUAD = [], []
for k in crit:
    _, fl_ = sp.factor_list(sp.expand(sp.sympify(k, locals=loc)))
    for f_, e_ in fl_:
        if not f_.has(Ws): continue
        P = sp.Poly(f_, Ws); c = P.all_coeffs()
        if c[0].could_extract_minus_sign(): P = -P; c = P.all_coeffs()
        if all(sp.Poly(sp.expand(x), *N).coeffs() and all(y > 0 for y in sp.Poly(sp.expand(x), *N).coeffs()) for x in c if x != 0): continue   # no positive root
        if P.degree() == 1 and c[0] == 1: LIN.append(sp.expand(-c[1]))
        elif P.degree() == 2 and c[0] == 1: QUAD.append((sp.expand(-c[1]), sp.expand(-c[2])))
        else: print("unhandled critical factor:", sp.factor(P.as_expr()))
LIN = list(dict.fromkeys(LIN)); QUAD = list(dict.fromkeys(QUAD))
for K in LIN: print("  linear candidate  K =", sp.factor(K))
for B, C in QUAD: print("  quadratic candidate B =", sp.factor(B), "; C =", sp.factor(C))
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); G = ctx.gens(); t = G[T]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("w",), "lex"); GW = ctxw.gens(); w = GW[T]
def nn(q): return all(c >= 0 for c in q.coeffs())
NSF = {f"n{i}": 1 + G[i] for i in range(T)}; NSW = {f"n{i}": 1 + GW[i] for i in range(T)}; NSW["W"] = w
def fl(e, env): r = eval(str(e).replace("^", "**"), {}, dict(env)); return r if isinstance(r, flint.fmpz_mpoly) else r + 0 * list(env.values())[0]
def nn(q): return all(c >= 0 for c in q.coeffs())
QOK = [nn(fl(C, NSF) + 0 * t) for B, C in QUAD]   # B <= R only when C >= 0
LB = [fl(K, NSF) + 0 * t for K in LIN] + [fl(B, NSF) + 0 * t for (B, C), ok in zip(QUAD, QOK) if ok]
QW = [(fl(B, NSW), fl(C, NSW), fl(B, NSF)) for B, C in QUAD]
for j, (B, C, Bt) in enumerate(QW): print(f"quadratic {j}: C >= 0 coefficientwise: {nn(C)}")
POW = [[1 + 0 * t] for _ in LB]
def pw(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * (LB[j] + t))
    return POW[j][d]
order = list(range(len(LB)))
def stage1(P):          # P in ctxw
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    C = {d: ctx.from_dict(v) for d, v in byd.items()}
    for pos, j in enumerate(order):
        q = 0 * t
        for d, cd in C.items(): q += cd * pw(j, d)
        if nn(q): order.insert(0, order.pop(pos)); return True
    return False
def quad_ok(P):
    cw = {}
    for e, c in P.to_dict().items(): cw.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    cw = {d: ctxw.from_dict(v) for d, v in cw.items()}; dg = max(cw)
    for B, C, Bt in QW:
        if not nn(C): continue
        if dg == 1:
            al, be = cw[1], -cw.get(0, 0 * w)
            if nn(al) and nn(-(be * be - B * al * be - C * al * al)): return True
        if dg == 2 and cw[2].is_constant() and int(cw[2].coeffs()[0]) > 0:
            c2 = int(cw[2].coeffs()[0]); r = P - c2 * (w * w - B * w - C)
            if nn(r.compose(*(list(GW[:T]) + [B + w])) ): return True
    return False
def work(k):
    P = fl(k, NSW)
    if stage1(P) or quad_ok(P): return k, "single"
    ctxn = flint.fmpz_mpoly_ctx.get(tuple(f"n{i}" for i in range(T)) + ("W",), "lex"); GN = ctxn.gens()
    pn = eval(k, {}, {**{f"n{i}": GN[i] for i in range(T)}, "W": GN[T]})
    if not isinstance(pn, flint.fmpz_mpoly): return k, ("single" if pn > 0 else None)
    c, fac = pn.factor(); sign = 1 if c > 0 else -1
    for f, e in fac:
        ok = False
        for s in (1, -1):
            q = fl(s * f, NSW)
            if (f.degrees()[T] == 0 and nn(q) and q != 0) or (f.degrees()[T] > 0 and (stage1(q) or quad_ok(q))): sign *= s ** e; ok = True; break
        if not ok: return k, None
    return k, ("factorwise" if sign > 0 else None)
if __name__ == "__main__":
    V = sorted(pickle.load(open(VP, "rb"))); t0 = time.time(); cnt = {}; rest = []
    print(f"T = {T}: {len(V)} values; candidates: {len(LIN)} linear, {len(QUAD)} quadratic", flush=True)
    with Pool(NP) as pool:
        for k, r in pool.imap_unordered(work, V, chunksize=100):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
    print(cnt, f"({time.time()-t0:.0f}s)")
    for k in rest[:10]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:250])
    pickle.dump(dict(LIN=[str(x) for x in LIN], QUAD=[(str(b), str(c)) for b, c in QUAD], rest=rest), open(VP.replace("_hullV.pkl", "_assignsafe.pkl"), "wb"))
