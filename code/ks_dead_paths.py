"""ALL-SIZES proof of the DEAD part of Conjecture 51 for a fixed T, via backward paths of the Lemma 54 recursion.
A path is a chain of candidates from a final condition back to a start value; along it the condition reads
c * x0 + d <= W (c, d rational in W and the sizes).  Every path must hold for all W >= max_i K_i; it is certified by ONE
linear form K_j (W = K_j + s, n_t = 1 + m_t, numerator nonnegative coefficients; denominators are products of
W - n_t + 1 > 0), or, for an even-T even-i quadratic form, by Q_j(W) >= 0 via division (G = q Q_j + r with q, r
nonnegative in W = Kp_j - 1 + s).  Usage: ks_dead_paths.py T"""
import sys, itertools, time, sympy as sp
T = int(sys.argv[1]); L = T - 1
N = sp.symbols(f"n0:{T}", positive=True); M = sp.symbols(f"m0:{T}", nonnegative=True); W, s = sp.symbols("W s", nonnegative=True)
rho = [(W + 1) / (W - N[t] + 1) for t in range(T)]
# candidates: end -> list of (name, coefficient a, constant b, source end) with end_t >= a * src_{t-1} + b
def cands(t):
    n, r = N[t], rho[t]
    return {"h": [("G", n + 1, 0, "l"), ("26", n, n + 1, "h"), ("17", r * n, r, "h")],
            "l": [("H", n + 1, n, "h"), ("P1", n * r, 0, "l"), ("8", r, r * n, "h")],
            "dh": [("Gd", n + 1, 0, "dl"), ("Q1", n * r, 0, "h"), ("K3", n, 0, "l"), ("K6", n, n, "h")],
            "dl": [("Hd", n + 1, n, "dh"), ("P1", n * r, 0, "l"), ("K4", n, n, "h"), ("8d", r, r * n, "dh")]}
start = {"h": N[0] + 1, "l": N[0] * rho[0], "dh": N[0], "dl": N[0] * rho[0]}
# forms
def forms_sym():
    P = lambda k: sp.Mul(*[N[q] + 1 for q in range(k, T)]); B = {-1: 0}
    for t in range(T): B[t] = (N[t] + 1) * B[t - 1] + (2 if t % 2 else 1) * N[t] if t > 0 else N[0]
    out = []
    for i in range(T):
        A = sum((N[j] * P(j + 1) for j in range(i + 1, T) if (j - (L - 1)) % 2 == 0), sp.Integer(0))
        if T % 2 == 1: out.append(("lin", sp.expand(N[i] * (B[i - 1] + 1 + i % 2) * P(i + 1) + A - 1)))
        elif i % 2 == 1: out.append(("lin", sp.expand(N[i] * (B[i - 1] + 2) * P(i + 1) + A - 1)))
        else:
            Kp = sp.expand(N[i] * ((B[i - 1] + 1) * P(i + 1) + 1) + A - 1)
            out.append(("quad", sp.expand(W ** 2 - (Kp - 1) * W - (Kp - N[i] * A)), Kp))
    return out
FORMS = forms_sym()
SUBM = {N[t]: 1 + M[t] for t in range(T)}
def nonneg_poly(p, vars_):
    p = sp.expand(p)
    if p == 0: return True
    if p.is_number: return p >= 0
    return all(c >= 0 for c in sp.Poly(p, *vars_).coeffs())
import random
from ks_rule import forms as forms_num
random.seed(1)
SAMPLES = [[random.randint(1, 6) for _ in range(T)] for _ in range(12)] + [[1] * T]
def rank_forms(E):
    """forms ordered by how often K_j >= the path's numeric threshold (largest W with E < 0) at sample sizes."""
    f = sp.lambdify([W] + list(N), E, "math"); score = [0] * T
    for ns in SAMPLES:
        Kv = forms_num(ns); lo = 0.0
        hi = max(Kv) * 4 + 10
        # threshold: smallest W0 such that E >= 0 on [W0, hi] (bisection on the last sign change, coarse)
        g = lambda w: f(w, *ns)
        if g(max(Kv)) < -1e-9: return list(range(T))     # should not happen
        a, b = 2 * max(ns), max(Kv)
        for _ in range(60):
            mid = (a + b) / 2
            if g(mid) >= 0: b = mid
            else: a = mid
        thr = b
        for j in range(T): score[j] += Kv[j] >= thr * (1 - 1e-9)
    return sorted(range(T), key=lambda j: -score[j])
def certify(E):
    """E(W, n) >= 0 for all W >= max K.  E is a rational function; denominators positive."""
    num, den = sp.fraction(sp.together(E))
    # den must be a product of factors that are positive for W >= 2 n_t - 1: W - n_t + 1, n_t, n_t + 1, W + 1, constants
    const, facs = sp.factor_list(den); sign = 1 if const > 0 else -1
    POS = [W + 1] + [W - x + 1 for x in N] + list(N) + [x + 1 for x in N]
    for f, k in facs:
        if any(sp.expand(f - g) == 0 for g in POS): continue
        if any(sp.expand(f + g) == 0 for g in POS): sign *= (-1) ** k; continue
        return None
    if sign < 0: num = -num
    order = rank_forms(E)
    for j in order:
        F = FORMS[j]
        if F[0] == "lin":
            if nonneg_poly(num.subs(W, F[1] + s).subs(SUBM), list(M) + [s]): return ("lin", j)
    for j in order:
        F = FORMS[j]
        if F[0] == "quad":
            q, r = sp.div(sp.Poly(sp.expand(num), W), sp.Poly(F[1], W))
            sub = {W: F[2] - 1 + s}
            if nonneg_poly(q.as_expr().subs(sub).subs(SUBM), list(M) + [s]) and nonneg_poly(r.as_expr().subs(sub).subs(SUBM), list(M) + [s]):
                return ("quad", j)
    return None
# backward enumeration
t0 = time.time(); paths = [(L - 1, "dl", N[L] + 1, sp.Integer(-1), ("L7",)), (L - 1, "dh", N[L], N[L] - 1, ("L4",))]
done = []; open_ = []
while paths:
    t, end, c, d, lab = paths.pop()
    if t == 0:
        E = W - (c * start[end] + d); _t = time.time(); res = certify(E)
        if time.time() - _t > 5 or res is None: print(f"  path {' '.join(lab + (f'start:{end}',))}: {res} ({time.time() - _t:.1f} s)", flush=True)
        (done if res else open_).append((lab + (f"start:{end}",), res)); continue
    for nm, a, b, src in cands(t)[end]:
        paths.append((t - 1, src, sp.cancel(c * a), sp.cancel(c * b + d), lab + (f"{t}:{nm}",)))
print(f"T = {T}: {len(done) + len(open_)} paths, certified {len(done)}, open {len(open_)}  ({time.time() - t0:.0f} s)")
import collections
print("certifying forms used:", collections.Counter(r for _, r in done))
for lab, _ in open_[:15]: print("  OPEN", " ".join(lab))
