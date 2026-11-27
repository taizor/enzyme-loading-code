"""BOX LEMMA (T-free, symbolic): the alive words that end in a column with c_b > 0 are safe for every W >= max_i K_i,
GIVEN that the dead words are safe (which bounds the f/e ratio y through the killers).
 B1  every column (last letters and middle b-/f-columns) with c_b > 0:  |db|/cb, |eb|/cb <= (n+1)/(W-n+1),  |fb|/cb <= (W+1)/(W-n+1)
 B2  every carrier: |dd|/cc, ff/cc <= 1/(W-n+1);  |dc|/cc, |fe|/cc <= n/(W-n+1);  |ee|/cc <= (n+1)/(W-n+1)
     => with W >= 2 n_t at every tier: S, Q <= 1, P <= 2 everywhere, and after one carrier step at a tier with m sites:
        S <= (1+m)/(W-m+1),  Q <= (m+1)/(W-m+1),  P <= (2+m)/(W-m+1).
 Y-BOUND from the dead part: the D-requirements satisfy alpha_t, beta_t <= W+1 and alpha_i, beta_i <= (W+1)/(m+1)
     (m = n_{i+1}); killers 6/4 and 3 at tier i give n_i (1+h) <= min(alpha_i, beta_i), n_i l <= alpha_i, so
     n_i |y| <= (W+1)/(m+1) for the y-ends of tier i-1.
 B4  entry at tier 1 <= i <= L-2 (n = n_i, m = n_{i+1}; W >= 2 n (m+1) - 1 since W >= K_i), every entering letter 17-26:
        1 - |ec|/fc Y - |fd|/fc (1+m)/(W-m+1) - ff/fc (2+m)/(W-m+1) - (|fe|/fc + |ee|/fc Y)(m+1)/(W-m+1) >= 0,
        Y = (W+1)/(n (m+1));   entry at tier 0 (rows, no y) likewise with Y = 0.
 B5  zero-length tail (entry at tier L-1, n = n_{L-1}, p = n_L, W >= 2 n (p+1) - 1): for every entering letter and every
     column with c_b > 0, the exact pairing ff fb + (fe + ee y) eb + fd db + (fc + ec y) cb >= 0 at y = beta/n - 1 and
     y = -alpha/n  (alpha = (W-p+1)/p, beta = (W+1)/(p+1)), or with the other choice of the bounds.
"""
import sympy as sp, itertools
from ks_safe_seg import FIRST_ROWS, MID_ROWS, LAST_COLS, MID_COLS, W, n, MID_SYM
m, p, s_, a_, b_ = sp.symbols("m p s a b", positive=True)
def nn(expr, sub):
    """expr >= 0: numerator and denominator have coefficients of one sign after the substitution sub (all new vars >= 0)."""
    e = sp.together(sp.sympify(expr)); num, den = sp.fraction(e)
    num = sp.expand(num.subs(sub)); den = sp.expand(den.subs(sub))
    vs = sorted((num * den).free_symbols, key=str)
    def sgn(q):
        if q == 0: return 0
        if q.is_number: return 1 if q > 0 else -1
        cs = sp.Poly(q, *vs).coeffs()
        return 1 if all(c >= 0 for c in cs) else (-1 if all(c <= 0 for c in cs) else None)
    sn, sd = sgn(num), sgn(den)
    return sn == 0 or (sn is not None and sd is not None and sn * sd > 0)
def absx(e, sub):
    e = sp.sympify(e)
    if e == 0: return e
    if nn(e, sub): return e
    if nn(-e, sub): return -e
    return None
X = sp.symbols("x0:3", nonnegative=True)
R1 = {W: 2 * n - 1 + s_, n: 1 + X[0]}             # region W >= 2n - 1
out = []
# B1
for c in LAST_COLS + MID_COLS:
    cb = sp.sympify(c.get('c', 0))
    if cb == 0: continue
    for k, bound in (('d', (n + 1) / (W - n + 1)), ('e', (n + 1) / (W - n + 1)), ('f', (W + 1) / (W - n + 1))):
        v = absx(c.get(k, 0), R1)
        if v is None:   # sign changes: bound |v| by both signs
            v1, v2 = sp.sympify(c.get(k, 0)), -sp.sympify(c.get(k, 0))
            if not (nn(bound - v1 / cb, R1) and nn(bound - v2 / cb, R1)): out.append(("B1", k, c))
        elif not nn(bound - v / cb, R1): out.append(("B1", k, c))
# B2
for k in range(7, 17):
    d = MID_SYM[k]; cc = d['cc']; g = lambda key: sp.sympify(d.get(key, 0))
    for key, bound in (("dd", 1 / (W - n + 1)), ("ff", 1 / (W - n + 1)), ("dc", n / (W - n + 1)), ("fe", n / (W - n + 1)), ("ee", (n + 1) / (W - n + 1))):
        v = absx(g(key), R1)
        if v is None or not nn(bound - v / cc, R1): out.append(("B2", k, key))
print("B1, B2 open:", out)
# B4: entering letters at tier i with n, next tier m.  W >= K_{i+1} >= 4 m (n+1) - 1 (B_i >= 2n+1, P_{i+2} >= 2);
# y-bound: n |y| <= alpha_i <= (W+1) / (2 (m+1))   (beta_{i+1} <= (W+1)/(n_{i+2}+1) <= (W+1)/2).
R4 = {W: 4 * m * (n + 1) - 1 + s_, n: 1 + X[0], m: 1 + X[1]}
Y = (W + 1) / (2 * n * (m + 1)); Sb, Qb, Pb = (1 + m) / (W - m + 1), (m + 1) / (W - m + 1), (2 + m) / (W - m + 1)
def signed_options(e, sub):
    e = sp.sympify(e)
    if e == 0: return [e]
    if nn(e, sub): return [e]
    if nn(-e, sub): return [-e]
    return [e, -e]          # sign changes on the region: check both (|e| is one of them pointwise)
o4 = []
for k in range(17, 27):
    d = MID_SYM[k]; fc = sp.sympify(d['fc'])
    opts = [signed_options(d.get(x, 0), R4) for x in ('ec', 'fd', 'ff', 'fe', 'ee')]
    for ec, fd, ff, fe, ee in itertools.product(*opts):
        val = 1 - ec / fc * Y - fd / fc * Sb - ff / fc * Pb - (fe / fc + ee / fc * Y) * Qb
        if not nn(val, R4): o4.append((k, (ec, fd, ff, fe, ee))); break
R0 = {W: 2 * n + 2 * m - 1 + s_, n: 1 + X[0], m: 1 + X[1]}
for r in FIRST_ROWS + MID_ROWS:
    fc = sp.sympify(r.get('c', 0))
    if fc == 0: continue
    opts = [signed_options(r.get(x, 0), R0) for x in ('d', 'f', 'e')]
    for fd, ff, fe in itertools.product(*opts):
        val = 1 - fd / fc * Sb - ff / fc * Pb - fe / fc * Qb
        if not nn(val, R0): o4.append(("row", r)); break
print("B4 open:", o4)
# B5: zero-length tail.  Entering letter at tier L-1 (n sites), column at tier L (p sites), y in [-l, h] with
#   n (1 + h) <= min(alpha, beta),  n l <= alpha,  n rho_n l <= beta,  alpha = (W-p+1)/p, beta = (W+1)/(p+1);
#   W >= max(K_{L-1}, K_L) >= max(2 n (p+1), 2 p (n+1)) - 1   (two cases n >= p, p >= n).
x = sp.symbols("xx", nonnegative=True)
alpha = (W - p + 1) / p; beta = (W + 1) / (p + 1); rho_n = (W + 1) / (W - n + 1)
Hs = [beta / n - 1, alpha / n - 1]; Ls = [alpha / n, beta / (n * rho_n)]
REG = [{W: 2 * n * (p + 1) - 1 + s_, n: p + x, p: 1 + X[1]}, {W: 2 * p * (n + 1) - 1 + s_, p: n + x, n: 1 + X[0]}]
def nn2(e, reg):
    # region substitutions are chained (n = p + x then p = 1 + ...): apply twice
    e2 = sp.sympify(e).subs(W, reg[W]); keys = [k for k in reg if k != W]
    for _ in range(2): e2 = e2.subs({k: reg[k] for k in keys})
    return nn(e2, {})
o5 = []
cols = [c for c in LAST_COLS + MID_COLS if sp.sympify(c.get('c', 0)) != 0]
for k in range(17, 27):
    d = {a: sp.sympify(v) for a, v in MID_SYM[k].items()}; G = lambda key: d.get(key, sp.Integer(0))
    for c in cols:
        cs = {a: sp.sympify(c.get(a, 0)).subs(n, p) for a in "fedc"}
        f = lambda y: G('ff') * cs['f'] + (G('fe') + G('ee') * y) * cs['e'] + G('fd') * cs['d'] + (G('fc') + G('ec') * y) * cs['c']
        for reg in REG:
            okH = any(nn2(f(H), reg) for H in Hs); okL = any(nn2(f(-Lb), reg) for Lb in Ls)
            if not (okH and okL): o5.append((k, c, "H" if not okH else "L")); break
print("B5 open:", len(o5)); [print("   ", o) for o in o5[:10]]
# B6: segments of length one (row at tier u, column at tier u+1, no letters between): row . column >= 0 for every start row
#   (first and middle rows) and every column with c_b > 0, for W >= max K of the 2-tier path (q = n_u, p = n_{u+1}):
#   W >= max(p (q+2), q (p+2)) - 1  (two cases q >= p, p >= q).
q = sp.symbols("q", positive=True)
REG6 = [{W: q * (p + 2) - 1 + s_, q: p + x, p: 1 + X[1]}, {W: p * (q + 2) - 1 + s_, p: q + x, q: 1 + X[0]}]   # q >= p: the larger bound is q (p+2) - 1
o6 = []
rows = [r for r in FIRST_ROWS + MID_ROWS if sp.sympify(r.get('c', 0)) != 0 or sp.sympify(r.get('d', 0)) != 0]
for r in rows:
    rs = {a: sp.sympify(r.get(a, 0)).subs(n, q) for a in "fedc"}
    for c in cols:
        cs = {a: sp.sympify(c.get(a, 0)).subs(n, p) for a in "fedc"}
        val = sum(rs[a] * cs[a] for a in "fedc")
        for reg in REG6:
            if not nn2(val, reg): o6.append((r, c)); break
print("B6 open:", len(o6)); [print("   ", o) for o in o6[:6]]
