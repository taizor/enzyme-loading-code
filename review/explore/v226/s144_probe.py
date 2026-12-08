"""exploration v2.27: Proposition S144 (final step) on the paper's parametrization, lambda search."""
import sys, json, time
sys.path.insert(0, 'lib')
import flint, sympy as sp, core_d as K, lev2 as L2
db = K.load_db(); gc = json.load(open('certificates/generator_cones.json'))
CO = L2.lastcols(db, gc)
rows = set()
for g, col in CO.items():
    for (gt, gp, gk) in ((col[0], col[1], col[2]), (col[4], col[3], col[5])):
        if any(sp.expand(x) != 0 for x in (gt, gp, gk)):
            rows.add((sp.expand(gt), sp.expand(gp), sp.expand(gk)))
print(len(rows), 'lead rows')
ctx = flint.fmpq_mpoly_ctx.get(('a', 'b', 'p', 'q', 's', 'r', 'w'), 'lex')
a, b, p, q, s, r, w = ctx.gens(); one = ctx.from_dict({(0,) * 7: 1})
def nonneg(P): return all(c >= 0 for c in P.coeffs())
def tofl(e, cv, Wv):
    P = sp.Poly(sp.expand(e), U_c, K.W); out = 0 * one
    for (i, j), co in P.terms(): out = out + flint.fmpq(int(sp.numer(co)), int(sp.denom(co))) * cv ** i * Wv ** j
    return out
U_c = sp.Symbol('c', positive=True)
import uparts as U
rows = {tuple(sp.expand(x.subs(U.c, U_c)) for x in rr) for rr in rows}
LAMS = [sp.Rational(3, 4), sp.Rational(1, 2), 1, 0, sp.Rational(1, 4), sp.Rational(7, 8), sp.Rational(15, 16)]
results = {}
t0 = time.time()
for jodd in (True, False):
  for Lodd in (True, False):            # parity of L - 1 (with M = 1 it is that of j)
    for slice_ in ('M=1', 'M>=2', 'S=M-1'):
        if slice_ == 'M=1' and Lodd != jodd: continue
        tight = jodd and slice_ == 'M=1'          # j = L - 1 odd >= 3: j - 1 >= 2 even, g >= 4, pr(1, j - 1) >= 4
        z0 = (3 if tight else 1) + a / 2 + b + 0 * one; x = z0 + 1 + a; g = 3 * z0 - x - 1
        n = 1 + p; c = 1 + q
        if slice_ == 'M=1': M, S = one, 0 * one
        elif slice_ == 'M>=2': M, S = s + r + 2, s
        else: M, S = 2 + s, 1 + s
        Xj = (n + 1) * x + (n if jodd else 0); Zj = (n + 1) * z0 + (0 if jodd else n)
        XL, ZL = Xj * M + S, Zj * M + (M - 1 - S)
        B2 = c * (XL + 2 * ZL + 1) + 1
        Pij = (x + z0 + 1) / 2
        PiL = (XL + ZL + 1) / 2
        Y = XL if Lodd else (XL + 3 * ZL + 1) / 2
        B1 = c * Y + 3 * PiL - 3                      # beta'_0 - 2 (fit; to be proved)
        for row in rows:
            ok = None
            for lam in LAMS:
                lamf = flint.fmpq(int(sp.numer(lam)), int(sp.denom(lam)))
                Wv = lamf * B1 + (1 - lamf) * B2 + w
                gt = tofl(row[0], c, Wv)
                gp_ = tofl(row[1], c, Wv); gk_ = tofl(row[2], c, Wv)
                # absolute values: the sign of g_p, g_k is fixed in (c, W) (checked); use +-
                gp = gp_ if nonneg(gp_) else (-gp_ if nonneg(-gp_) else None)
                gk = gk_ if nonneg(gk_) else (-gk_ if nonneg(-gk_) else None)
                if gp is None or gk is None: break
                den = Wv - z0 + 1                             # e = num / den, the worst case
                num = (b * b / 4 + 2 * b + z0) if tight else ((g / 2) ** 2 + g + z0)
                Xh = (n + 1) * (x * den + num) + n * den     # den * hat X'
                Dh = (Wv + 1) * den - Xh                     # den * D'
                cond = [Dh - Xh, gt - gk * (M - 1), Dh * (gt - gk * (M - 1)) - Xh * (gp + gk * M * (Wv + 1)), den - 1]
                if all(nonneg(cc) for cc in cond):
                    ok = lam; break
            results[(jodd, Lodd, slice_, row)] = ok
from collections import Counter
fails = [k for k, v in results.items() if v is None]
print(len(results), 'cases', len(fails), 'fail', f'{time.time()-t0:.0f}s')
print(Counter((f[0], f[1], f[2]) for f in fails))
for f in fails[:6]: print(f)
print(Counter(str(v) for v in results.values()))
