"""Signed (sided) version of Lemma 117.  Level-1 row hypotheses (Lemma 115 + sided prefix support, t = j - 1):
   U row (f, e1, e2): f > 0, e_i / f in [YLO, YHI] = [-(X-1), X] (t even) or [-X, X-1] (t odd), X = X_{j-1};
   K row (c, d1, d2): d1 > 0, c/d1 in [-GAM, GAM], d2/d1 in [-TH, TH];   P row (p, q1, q2): q2 > 0, p/q2 in [-GAM, GAM], q1/q2 in [-TH, TH].
For each two-variable letter, level-2 row, coordinate x:  x <= sum_g A+_g lead_g,  -x <= sum_g A-_g lead_g,  lead >= sum_g lam_g lead_g,
so x/lead in [-max_g A-_g/lam_g, max_g A+_g/lam_g].
Usage: ksp_lemma117s.py cmp n0,..,nL j    (signed bound vs exact sided box vs conjectured box)"""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import numpy as np
import ksp_lemma117 as L7
A = L7.A
def sbox(nv, Wv, Xv, GAM, TH, todd):
    YLO, YHI = (-Xv, Xv - 1) if todd else (-(Xv - 1), Xv)
    IV = {0: (1, 1), 1: (YLO, YHI), 2: (YLO, YHI), 3: (-GAM, GAM), 4: (1, 1), 5: (-TH, TH), 6: (-GAM, GAM), 7: (-TH, TH), 8: (1, 1)}
    GRP = {0: "U", 1: "U", 2: "U", 3: "K", 4: "K", 5: "K", 6: "P", 7: "P", 8: "P"}
    out = {}; fail = 0
    for M in L7.LETS:
        for off, lead in ((0, 0), (3, 4), (6, 8)):
            lam = {"U": 0.0, "K": 0.0, "P": 0.0}
            for (si, so), f in M.items():
                if so != lead: continue
                v = f(nv, Wv); lo, hi = IV[si]; lam[GRP[si]] += min(v * lo, v * hi)
            for x in range(off, off + 3):
                if x == lead: continue
                ap = {"U": 0.0, "K": 0.0, "P": 0.0}; am = {"U": 0.0, "K": 0.0, "P": 0.0}
                for (si, so), f in M.items():
                    if so != x: continue
                    v = f(nv, Wv); lo, hi = IV[si]; ap[GRP[si]] += max(v * lo, v * hi); am[GRP[si]] += max(-v * lo, -v * hi)
                lo_, hi_ = out.get(x, (0.0, 0.0))
                for g in ap:
                    for a_, sgn in ((ap[g], 1), (am[g], -1)):
                        if a_ > 1e-300:
                            if lam[g] <= 0: fail += 1; continue
                            if sgn > 0: hi_ = max(hi_, a_ / lam[g])
                            else: lo_ = min(lo_, -a_ / lam[g])
                out[x] = (lo_, hi_)
    return out, fail
if __name__ == "__main__" and _a[1] == "cmp":
    ns = [int(v) for v in _a[2].split(",")]; j = int(_a[3]); Ws = A.wstar(ns)
    Xv = ns[0] + 1
    for t in range(1, j): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
    Xj = (ns[j] + 1) * Xv + (ns[j] if j % 2 else 0)
    Pi = int(np.prod([v + 1 for v in ns[:j]])); GAM = 1 / (Ws - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Ws - 2 * Pi + 2)) * np.exp(6 * Pi / Ws ** 2) - 1
    o, f = sbox(ns[j], Ws, Xv, GAM, TH, (j - 1) % 2 == 1)
    sys.argv = ["x", "1,1", "1"]; import ksp_risej_dec2 as D; B = D.B
    V = np.array([A.mat(e, ns[0], Ws, 1, 9)[0] for e in D.FIRST])
    for t in range(1, j):
        V = np.vstack([V @ A.mat(e, ns[t], Ws) for e in D.MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
    Lft = np.vstack([V @ A.mat(e, ns[j], Ws) for e in B.MID12])
    Pj = Pi * (ns[j] + 1); dl = 2 * Pj / (Ws + 1); big, sml = Xj * (1 + dl), (Xj - (1 if j % 2 == 1 else 0)) * (1 + dl)
    CJ = {2: (-big, sml), 1: (-sml / (Ws + 1), big / (Ws + 1)), 3: (-sml / (Ws + 1), big / (Ws + 1)), 5: (-sml, big), 6: (-dl / (Ws + 1), (1 + dl) / (Ws + 1)), 7: (-(1 + dl) / (Ws + 1), dl / (Ws + 1))}
    LEAD = {1: 0, 2: 0, 3: 4, 5: 4, 6: 8, 7: 8}; sc = {1: Ws + 1, 2: 1, 3: Ws + 1, 5: 1, 6: Ws + 1, 7: Ws + 1}
    print(f"n = {ns}, j = {j}, W* = {Ws:.1f}, X_(j-1) = {Xv}, X_j = {Xj}; structural failures {f}   (all scaled: coords 1,3,6,7 times W+1)")
    for x in (1, 2, 3, 5, 6, 7):
        rows = Lft[np.abs(Lft[:, (x // 3) * 3:(x // 3) * 3 + 3]).max(1) > 0]; q = rows[:, x] / rows[:, LEAD[x]]
        s = sc[x]; print(f"   coord {x}: signed bound [{o[x][0]*s:.4f}, {o[x][1]*s:.4f}]  exact [{q.min()*s:.4f}, {q.max()*s:.4f}]  conjectured [{CJ[x][0]*s:.4f}, {CJ[x][1]*s:.4f}]")

def closed(c_delta, verbose=False, c_p=None):
    """Closed-form SIDED box (Lemma 117 signed).  X = X_{j-1}, n = n_j, t = j - 1, X_j = (n+1)X + [t even] n, s_j = X_j - [t even],
    delta = c_delta (n+1) X / (W+1)  (>= c_delta Pi_{0..j}/(W+1) since Pi_{0..j-1} <= X):
      t even:  l2/l0 in [-X_j(1+d), s_j(1+d)], l5/l4 mirrored, (W+1) l1/l0, (W+1) l3/l4 in [-s_j(1+d), X_j(1+d)];
      t odd:   the same with s_j = X_j;     (W+1) l6/l8 in [-d, 1+d], (W+1) l7/l8 in [-(1+d), d].
    Domain: n >= 1, X >= 2, W + 1 >= 8 n X, 0 <= GAM <= 1/(W+1-2X), 0 <= TH <= 2X/(W+1-2X) (Lemma 115, Pi_{0..j-1} <= X); level-1 U ratios in [-(X-1), X] (t even) or
    [-X, X-1] (t odd).  For every letter, row, coordinate, side and group g: T lam_g - A_g >= 0 coefficientwise at the 4 corners."""
    import sympy as sp
    import ksp_lemma117 as L7
    n, W = L7.n, L7.W
    X, GAM, TH = sp.symbols("X GAM TH"); N, Y, w = sp.symbols("N Y w", nonnegative=True)
    dom = {n: 1 + N, X: 2 + Y}; Wd = 8 * (1 + N) * (2 + Y) - 1 + w
    def allpos(e):
        e = sp.expand(sp.sympify(e).subs(dom).subs(W, Wd))
        return e == 0 or all(cc >= 0 for cc in sp.Poly(e, N, Y, w, GAM, TH).coeffs())
    def sgn(e):
        e = sp.sympify(e)
        if e == 0: return 0
        if allpos(e): return 1
        if allpos(-e): return -1
        return None
    def absb(e):
        e = sp.sympify(e); s = sgn(e)
        if s is not None: return s * e
        for k in (1, 2, 4):
            if allpos(e + k): return e + 2 * k
            if allpos(-e + k): return -e + 2 * k
        return sum(abs(cc) * sp.prod([v ** k for v, k in zip((n, W), m)]) for m, cc in sp.Poly(sp.expand(e), n, W).terms())
    GRP = {0: "U", 1: "U", 2: "U", 3: "K", 4: "K", 5: "K", 6: "P", 7: "P", 8: "P"}
    bad = 0; cnt = 0
    for todd in (False, True):
        YLO, YHI = (-X, X - 1) if todd else (-(X - 1), X)
        IV = {0: (1, 1), 1: (YLO, YHI), 2: (YLO, YHI), 3: (-GAM, GAM), 4: (1, 1), 5: (-TH, TH), 6: (-GAM, GAM), 7: (-TH, TH), 8: (1, 1)}
        Xj = (n + 1) * X + (0 if todd else n); sj = Xj - (0 if todd else 1); d = c_delta * (n + 1) * X / (W + 1); dP = (c_p if c_p is not None else c_delta) * (n + 1) * X / (W + 1)
        TG = {2: (Xj * (1 + d), sj * (1 + d)), 5: (sj * (1 + d), Xj * (1 + d)), 1: (sj * (1 + d) / (W + 1), Xj * (1 + d) / (W + 1)),
              3: (sj * (1 + d) / (W + 1), Xj * (1 + d) / (W + 1)), 6: (dP / (W + 1), (1 + dP) / (W + 1)), 7: ((1 + dP) / (W + 1), dP / (W + 1))}  # (lower magnitude, upper)
        for Lt, (vb, ch) in L7.A.LET["mid"]:
            if len(vb) != 2: continue
            M = {(L7.L1.index(si), L7.L2.index(so)): sp.sympify(e) for (si, so), e in Lt.items() if si in L7.L1 and so in L7.L2}
            for off, lead in ((0, 0), (3, 4), (6, 8)):
                lam = {"U": 0, "K": 0, "P": 0}
                for (si, so), e in M.items():
                    if so != lead: continue
                    lo, hi = IV[si]
                    if lo == hi: lam[GRP[si]] += e * lo; continue
                    s = sgn(e)
                    lam[GRP[si]] += (e * lo if s == 1 else e * hi) if s is not None else -absb(e) * sp.Max(-lo, hi).doit() if False else (e * lo if s == 1 else (e * hi if s == -1 else -absb(e) * (X if si in (1, 2) else (GAM if si in (3, 6) else TH))))
                for g_ in lam:      # every lam_g must be >= 0 on the domain (else the lead bound fails)
                    if lam[g_] == 0: continue
                    DEN = W + 1 - 2 * X; cnt += 1
                    for gv in (0, 1):
                        for tv in (0, 1):
                            e3 = sp.together(sp.sympify(lam[g_]).subs({GAM: gv / DEN, TH: tv * 2 * X / DEN})); nu, de = sp.fraction(e3); sd = sgn(de)
                            if sd is None or not allpos(nu * sd): bad += 1; print('LAM<0', 't odd' if todd else 't even', lead, g_) if verbose else None
                for x in range(off, off + 3):
                    if x == lead: continue
                    for side in (1, -1):     # side 1: upper bound of x; side -1: upper bound of -x
                        al = {"U": 0, "K": 0, "P": 0}
                        for (si, so), e in M.items():
                            if so != x: continue
                            lo, hi = IV[si]; e2 = side * e
                            if lo == hi: al[GRP[si]] += e2 * lo; continue
                            s = sgn(e2)
                            al[GRP[si]] += e2 * hi if s == 1 else (e2 * lo if s == -1 else absb(e2) * (X if si in (1, 2) else (GAM if si in (3, 6) else TH)))
                        T = TG[x][1] if side == 1 else TG[x][0]
                        for g in al:
                            if al[g] == 0: continue
                            cnt += 1
                            ex = sp.together(T * lam[g] - al[g]); num, den = sp.fraction(ex)
                            if sgn(den) != 1: num = -num if sgn(den) == -1 else num
                            DEN = W + 1 - 2 * X
                            okc = True
                            for gv in (0, 1):
                                for tv in (0, 1):
                                    e3 = sp.together(ex.subs({GAM: gv / DEN, TH: tv * 2 * X / DEN})); nu, de = sp.fraction(e3)
                                    sd = sgn(de)
                                    if sd is None or not allpos(nu * sd): okc = False; break
                                if not okc: break
                            if not okc:
                                bad += 1
                                if verbose: print("FAIL t odd" if todd else "FAIL t even", "coord", x, "side", side, "group", g)
    print(f"signed closed form, c_delta = {c_delta}, c_p = {c_p}: {cnt} (letter, row, coord, side, group) cases, failures {bad}")
    return bad
if __name__ == "__main__" and _a[1] == "closed":
    import sympy as _sp; closed(_sp.Rational(_a[2]) if len(_a) > 2 else 2, verbose=True, c_p=_sp.Rational(_a[3]) if len(_a) > 3 else None)
