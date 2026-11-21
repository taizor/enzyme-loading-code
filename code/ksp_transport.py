"""Transport lemma (T1): the transported ratio r2' = G r2 + V2 - V1 r1 of a level-2 left vector through dead letters stays in a sided
interval.  Invariant at tier t (X = X_t, D = 1 + delta >= 1, kappa >= 0):
   t even:  r in [-(D(X-1) + kappa), D X + kappa]        t odd:  r in [-(D X + kappa), D(X-1) + kappa]
r1 in [-rho, rho] (|r1| <= rho, rho >= 0).  One letter (g, v1, v2) on tier t+1 (size n): r' = g r + v2 - v1 r1, X' = (n+1)X + [t+1 odd] n,
kappa' = (n+1) kappa + n rho + EXTRA.  Check: for every letter, both parities of t, image inside the invariant at t+1.
Exact coefficient test in (n-1, X-2, D-1, kappa, rho) (all >= 0), with X >= 2 + LAM*(n-1)? (option)."""
import sys, os
_a = sys.argv[:]; sys.argv = ["x", "1,1", "1"]
import sympy as sp
import ksp_risej_dec2 as D_
N, Y, E, K, R = sp.symbols("N Y E K R", nonnegative=True)
n = (int(os.environ["NFIX"]) + 0 * N) if os.environ.get("NFIX") else int(os.environ.get("NMIN", "1")) + N; X = 2 + Y; Dd = 1 + E; kap = K; rho = R
EXTRA = sp.sympify(os.environ.get("EXTRA", "0"), locals={"R": R, "K": K})
nn = sp.Symbol("n")
LETS = [(nm, sp.sympify(g(nn)), sp.sympify(a(nn)), sp.sympify(b(nn))) for nm, g, a, b in D_.SH.LETS]
def pos(e):
    e = sp.expand(e)
    return e == 0 or all(c >= 0 for c in sp.Poly(e, N, Y, E, K, R).coeffs())
bad = []; cnt = 0
BASE = bool(os.environ.get('BASE'))   # j even: the Lemma 140 box [-D X_j, D X_j] (kappa = 0) as the source at t = j
if BASE: kap = 0
for todd in ((False,) if BASE else (False, True)):
    if todd: A, B = Dd * X + kap, Dd * (X - 1) + kap
    else: A, B = Dd * (X - 1) + kap, Dd * X + kap
    if BASE: A, B = Dd * X, Dd * X
    t1odd = not todd
    X1 = (n + 1) * X + (n if t1odd else 0); k1 = (n + 1) * kap + n * rho + EXTRA
    if t1odd: A1, B1 = Dd * X1 + k1, Dd * (X1 - 1) + k1
    else: A1, B1 = Dd * (X1 - 1) + k1, Dd * X1 + k1
    for nm, g, a, b in LETS:
        if os.environ.get('DEFECT') and nm in ('C0:10/00', 'C0:10/01'): continue
        if os.environ.get('C0ONLY') and nm[:2] != 'C0': continue
        if os.environ.get('XC1') and nm[:2] not in ('X:', 'C1'): continue   # non-exit letters of the U block
        if os.environ.get('DEFECT'):     # first non-carrier letter: target shrunk by D (X - 1) on both sides
            sh = int(os.environ.get("SHF", "1")) * Dd * (X - 1) - int(os.environ.get("SHM", "0")) + sp.sympify(os.environ.get("SHX", "0"), locals={"R": R, "K": K, "E": E, "N": N})
            if t1odd: A1, B1 = Dd * X1 + k1 - sh, Dd * (X1 - 1) + k1 - sh
            else: A1, B1 = Dd * (X1 - 1) + k1 - sh, Dd * X1 + k1 - sh
            _xl = sp.sympify(os.environ.get("SHXLO", "0"), locals={"R": R, "K": K, "E": E, "N": N, "Y": Y})
            _xh = sp.sympify(os.environ.get("SHXHI", "0"), locals={"R": R, "K": K, "E": E, "N": N, "Y": Y})
            A1, B1 = A1 - _xl, B1 - _xh
        g, v1, v2 = g.subs(nn, n), a.subs(nn, n), b.subs(nn, n)
        # sign of g on n >= 1 decides which endpoint; v1 r1 term: |v1| rho worst case
        sg = 1 if pos(g) else (-1 if pos(-g) else None)
        assert sg is not None, nm
        hi = (g * B if sg > 0 else -g * A) + v2 + sp.Abs(1) * 0
        lo = (-g * A if sg > 0 else g * B) + v2
        absv1 = v1 if pos(v1) else (-v1 if pos(-v1) else None)
        if absv1 is None: absv1 = sp.Abs(v1)
        cnt += 2
        e_hi = B1 - (hi + absv1 * rho); e_lo = (lo - absv1 * rho) + A1
        for side, e in (("hi", e_hi), ("lo", e_lo)):
            try: ok = pos(e)
            except Exception: ok = False
            if not ok: bad.append(("t odd" if todd else "t even", nm, side, sp.expand(e)))
print(f"transport lemma: {cnt} (parity, letter, side) cases, failures {len(bad)}")
for b_ in bad[:12]: print("  ", b_[0], b_[1], b_[2], str(b_[3])[:150])
