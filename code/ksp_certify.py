"""Exact safe side for thresholds that are maxima of LINEAR forms K_j and largest roots of QUADRATICS Q_k = W^2 - b_k W - c_k.
Claim: every hull vertex value (<pkl>_V.pkl) is >= 0 for W >= M = max(K_j, root Q_k).
 * c_k must have nonnegative coefficients in m = n - 1 (then root Q_k >= b_k, so b_k is a valid linear lower bound of M);
 * a value is settled if, for some linear form L in {K_j} u {b_k}, its coefficients in (m, t = W - L) are nonnegative;
 * otherwise it is factored: every odd-multiplicity factor must be sign-certified by such an L (f or -f nonnegative) or be
   +-Q_k up to a positive constant (sign +, since W >= root Q_k and W >= b_k > smaller root, as Q_k(b_k) = -c_k <= 0),
   and the signs must multiply to +.
Usage: ksp_certify.py formulas.pkl "K1;K2;.." "Q1;Q2;.."   (Q in n0.., W)"""
import sys, pickle, time, flint, sympy as sp
path = sys.argv[1]; T = pickle.load(open(path, "rb"))["T"]; V = pickle.load(open(path.replace(".pkl", "_V.pkl"), "rb"))
ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W"); loc = {f"n{t}": ns[t] for t in range(T)}; loc["W"] = W
Ks = [sp.expand(sp.sympify(k, locals=loc)) for k in sys.argv[2].split(";") if k.strip()]
Qs = [sp.expand(sp.sympify(q, locals=loc)) for q in sys.argv[3].split(";") if q.strip()] if len(sys.argv) > 3 else []
Ls = list(Ks)
for q in Qs:
    P = sp.Poly(q, W); assert P.degree() == 2 and P.LC() == 1
    b = -P.coeff_monomial(W); c = -P.coeff_monomial(1)
    cm = sp.Poly(sp.expand(c.subs({ns[t]: ns[t] + 1 for t in range(T)})), *ns)
    assert all(x >= 0 for x in cm.coeffs()), f"c of {q} not nonnegative in n - 1"
    Ls.append(sp.expand(b))
CW = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("w",), "lex"); GW = CW.gens()
CT = flint.fmpz_mpoly_ctx.get(tuple(f"m{t}" for t in range(T)) + ("t",), "lex"); GT = CT.gens()
ENVW = {f"n{t}": 1 + GW[t] for t in range(T)}; ENVW["W"] = GW[T]
LT = [eval(str(L).replace("^", "**"), {}, {f"n{t}": 1 + GT[t] for t in range(T)}) + GT[T] for L in Ls]
QW = [eval(str(q).replace("^", "**"), {}, dict(ENVW)) for q in Qs]
POW = [[1 + 0 * GT[T]] for _ in LT]
def powk(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * LT[j])
    return POW[j][d]
def subst(P, j):
    byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    out = 0 * GT[T]
    for d, cd in byd.items(): out += CT.from_dict(cd) * powk(j, d)
    return out
def nonneg(P): return all(c >= 0 for c in P.coeffs())
def sign(f):
    for q in QW:
        for s_ in (1, -1):
            r = f * s_
            if r == q or (q != 0 and (r % q) == 0 and (r // q).degrees() == (0,) * (T + 1) and all(c > 0 for c in (r // q).coeffs())): return s_
    for j in range(len(LT)):
        p = subst(f, j)
        if nonneg(p): return 1
        if nonneg(-p): return -1
    return 0
t0 = time.time(); one = 0; fac = 0; cmp_ = 0; left = []
for v in V:
    P = eval(v.replace("^", "**"), {}, dict(ENVW))
    if not isinstance(P, flint.fmpz_mpoly): P = P + 0 * GW[0]
    if any(nonneg(subst(P, j)) for j in range(len(LT))): one += 1; continue
    c0, facs = P.factor(); sg = 1 if c0 > 0 else -1
    for f, e in facs:
        if e % 2 == 0: continue
        s_ = sign(f)
        if s_ == 0: sg = 0; break
        sg *= s_
    if sg == 1: fac += 1; continue
    # comparison: g - c Q_k (c > 0 the ratio of leading coefficients in W) nonnegative above a linear bound -> g >= c Q_k >= 0
    done = False
    dW = P.degrees()[T]
    if dW == 2:
        lc = sum(c for e, c in P.to_dict().items() if e[T] == 2 and not any(e[:T]))
        if lc > 0 and all(not any(e[:T]) for e, c in P.to_dict().items() if e[T] == 2):
            for q in QW:
                r = P - lc * q
                if any(nonneg(subst(r, j)) for j in range(len(LT))): done = True; break
    if done: cmp_ += 1
    else: left.append(v)
print(f"{path}: {len(V)} vertex values; by one linear form {one}; factor-wise (incl. quadratic factors) {fac}; by comparison with a Q {cmp_}; open {len(left)} ({time.time()-t0:.0f}s)")
for v in left[:6]: print("   open:", sp.factor(sp.sympify(v.replace("^", "**"), locals=loc)))
pickle.dump(left, open(path.replace(".pkl", "_cert_open.pkl"), "wb"))
