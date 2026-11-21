"""Lemma 117 (boxes for the level-2 rows after a rise), mechanical bound from the symbolic letter matrices.
Hypotheses on the level-1 row as in Lemma 115 (f, d1, q2 >= 0, |e_i| <= X f, |c| <= GAM d1, |d2| <= TH d1, |p| <= GAM q2, |q1| <= TH q2).
For each two-variable middle letter, each level-2 row (KU: lead kt, PU: lead pt, KP: lead kp) and each other coordinate x of the row:
   |x| <= sum_g alpha_g lead_g,   lead >= sum_g lambda_g lead_g   (g = U, K, P groups with leads f, d1, q2),
so |x| / lead <= max_g alpha_g / lambda_g  (requires lambda_g > 0 whenever alpha_g > 0).
Usage: ksp_lemma117.py n W X GAM TH      (prints the box implied at these values, and structural failures if any)
       ksp_lemma117.py cmp n0,..,nL j    (the implied box at W* against the exact box of the enumerated left vectors)"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp, numpy as np
import ksp_l1class as A, ksp_l12class as B
n, W = A.n, A.W; L1, L2 = A.L1, B.L2
GROUP = {0: ("U", 0), 1: ("U", 1), 2: ("U", 1), 3: ("K", 2), 4: ("K", 0), 5: ("K", 3), 6: ("P", 2), 7: ("P", 3), 8: ("P", 0)}
LETS = [{(L1.index(si), L2.index(so)): sp.lambdify((n, W), sp.sympify(e), "math") for (si, so), e in Lt.items() if si in L1 and so in L2}
        for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
def box(nv, Wv, Xv, GAM, TH):
    bnd = {0: 1.0, 1: Xv, 2: GAM, 3: TH}; out = {}; fail = 0
    for M in LETS:
        for off, lead in ((0, 0), (3, 4), (6, 8)):
            lam = {"U": 0.0, "K": 0.0, "P": 0.0}
            for (si, so), f in M.items():
                if so != lead: continue
                g, kind = GROUP[si]; v = f(nv, Wv); lam[g] += v if kind == 0 else -abs(v) * bnd[kind]
            for x in range(off, off + 3):
                if x == lead: continue
                al = {"U": 0.0, "K": 0.0, "P": 0.0}
                for (si, so), f in M.items():
                    if so != x: continue
                    g, kind = GROUP[si]; al[g] += abs(f(nv, Wv)) * bnd[kind]
                for g in al:
                    if al[g] > 0:
                        if lam[g] <= 0: fail += 1
                        else: out[(x, lead)] = max(out.get((x, lead), 0.0), al[g] / lam[g])
    return out, fail
if __name__ == "__main__":
    if _a[1] == "closed": pass
    elif _a[1] != "cmp":
        o, f = box(*[float(v) for v in _a[1:6]]); print({k: round(v, 5) for k, v in sorted(o.items())}, "structural failures:", f)
    else:
        ns = [int(v) for v in _a[2].split(",")]; j = int(_a[3]); Ws = A.wstar(ns)
        Xv = ns[0] + 1
        for t in range(1, j): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
        Pi = int(np.prod([v + 1 for v in ns[:j]])); GAM = 1 / (Ws - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Ws - 2 * Pi + 2)) * np.exp(6 * Pi / Ws ** 2) - 1
        o, f = box(ns[j], Ws, Xv, GAM, TH)
        FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
        MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
        ALL12 = [A.lam(Lt, A.L1, B.L2) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 2]
        V = np.array([A.mat(e, ns[0], Ws, 1, 9)[0] for e in FIRST])
        for t in range(1, j):
            V = np.vstack([V @ A.mat(e, ns[t], Ws) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
        Lft = np.vstack([V @ A.mat(e, ns[j], Ws) for e in ALL12]); ex = {}
        for off, lead in ((0, 0), (3, 4), (6, 8)):
            rows = Lft[np.abs(Lft[:, off:off + 3]).max(1) > 0]
            for x in range(off, off + 3):
                if x != lead: ex[(x, lead)] = float(np.abs(rows[:, x] / rows[:, lead]).max())
        print(f"n = {ns}, j = {j}, W* = {Ws:.2f}, X = {Xv}, GAM = {GAM:.4f}, TH = {TH:.4f}; structural failures {f}")
        for k in sorted(o): print(f"   |coord {k[0]}| / lead {k[1]}: bound {o[k]:.4f}   exact max {ex[k]:.4f}   ratio {o[k] / max(ex[k], 1e-300):.2f}")

def closed():
    """Closed-form box:  eta <= (3/2)((n+1)X + n),  eps <= (3/2)(TH + ((n+1)X + n)/(W+1)),  zeta <= (3/2)/(W+1)
    for n >= 1, X >= 2, W + 1 >= 8 n X, 0 <= GAM <= 1/13, 0 <= TH <= 41/100.  Exact: for every (letter, row, coordinate, group)
    B lambda_g - alpha_g is concave in TH and affine in GAM, so the four corners suffice; at each corner the polynomial in
    n = 1 + N, X = 2 + Y, W = 8 n X - 1 + w must have all coefficients >= 0 (after clearing W + 1)."""
    X, GAM, TH = sp.symbols("X GAM TH"); N, Y, w = sp.symbols("N Y w", nonnegative=True)
    dom = {n: 1 + N, X: 2 + Y}; Wd = 8 * (1 + N) * (2 + Y) - 1 + w
    def allpos(e):
        e = sp.expand(e.subs(dom).subs(W, Wd))
        return e == 0 or all(c >= 0 for c in sp.Poly(e, N, Y, w).coeffs())
    def sgn(e):
        e = sp.sympify(e)
        if e == 0: return 0
        if allpos(e): return 1
        if allpos(-e): return -1
        raise ValueError(f"sign of {e} not constant by the coefficient test")
    def absb(e):
        """an upper bound of |e| on the domain: +-e if the sign is constant, else +-e + 2k when +-e + k >= 0"""
        e = sp.sympify(e)
        if e == 0 or allpos(e): return e
        if allpos(-e): return -e
        for k in (1, 2, 4):
            if allpos(e + k): return e + 2 * k
            if allpos(-e + k): return -e + 2 * k
        return sum(abs(c) * sp.prod([v ** k for v, k in zip((n, W), m)]) for m, c in sp.Poly(sp.expand(e), n, W).terms())   # triangle inequality
    bnd = {0: 1, 1: X, 2: GAM, 3: TH}; S = (n + 1) * X + n
    B = {"eta": sp.Rational(3, 2) * S, "eps": sp.Rational(3, 2) * (TH * (W + 1) + S), "zeta": sp.Rational(3, 2)}  # eps, zeta times (W+1)
    which = {(1, 0): "eps", (3, 4): "eps", (2, 0): "eta", (5, 4): "eta", (6, 8): "zeta", (7, 8): "zeta"}
    pairs = set()
    for Lt, (vb, ch) in A.LET["mid"]:
        if len(vb) != 2: continue
        M = {(L1.index(si), L2.index(so)): sp.sympify(e) for (si, so), e in Lt.items() if si in L1 and so in L2}
        for off, lead in ((0, 0), (3, 4), (6, 8)):
            lam = {"U": 0, "K": 0, "P": 0}
            for (si, so), e in M.items():
                if so != lead: continue
                g, kind = GROUP[si]; lam[g] += e if kind == 0 else -absb(e) * bnd[kind]
            for x in range(off, off + 3):
                if x == lead: continue
                al = {"U": 0, "K": 0, "P": 0}
                for (si, so), e in M.items():
                    if so != x: continue
                    g, kind = GROUP[si]; al[g] += absb(e) * bnd[kind]
                for g in al:
                    if al[g] != 0: pairs.add((which[(x, lead)], sp.expand(al[g]), sp.expand(lam[g])))
    bad = 0
    for nm, al, lm in pairs:
        e = B[nm] * lm - al * ((W + 1) if nm in ("eps", "zeta") else 1)
        for gv in (0, sp.Rational(1, 13)):
            for tv in (0, sp.Rational(41, 100)):
                if not allpos(e.subs({GAM: gv, TH: tv})): bad += 1; print("FAIL", nm, al, "|", lm, gv, tv)
    print(f"{len(pairs)} distinct (bound, alpha_g, lambda_g) triples x 4 corners of (GAM, TH): failures {bad}")
if __name__ == "__main__" and _a[1] == "closed": closed()
