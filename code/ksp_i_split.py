"""Lemma 160(a) and Proposition 161 for the three-row starts 42, 43, 44 and 45, with one ratio per lead row.

The value of a word is linear in the start vector, so a start v may be split into its KU row, its PU row and its KP row,
each a level-2 vector of its own; by Lemma 115 the KU part carries kp = kappa_U^perp . Y^K and the PU part
kp = kappa_P^perp . Y^P, where Y^K and Y^P are any two ratios on the lines kappa_U^perp . Y = kp_U and
kappa_P^perp . Y = kp_P.  For these four starts the common ratio of the two lines lies outside conv(H_0 + two extra
points) when n0 >= 2 (ksp_i_y0_exact.py), so we take one ratio per line.
(1) Each of the eight lines meets conv(H_0 + the two extra points) for n0 >= 1, W >= 4 n0 + 1, exactly: an LP at sample
    points fixes two hull points, and the intersection parameter is checked exactly (as in ksp_i_y0_exact.py).
(2) Proposition 161 with t_U split into t_U^K = G_KU,kp kappa_U^perp and t_U^P = G_PU,kp kappa_P^perp:
    Step 1:  t_f >= b(-t_U^K) + b(-t_U^P), with b the bound of Lemma 160(b) at the cut L - 1 (the coefficient test of
             ksp_i_fullproof.py);
    Step 3:  t_f - b(-t_U^K) - b(-t_U^P) + ||lead||_inf (q_k - ||q_l||_1) >= 0 for every alive KP state;
    Step 2:  the abstract dead certificate of ksp_i_deadabs.py with one Bellman chain per part, each with its own
             chain symbols A, K, S', D obeying the same constraints.  The sign pattern of each part and the order of
             its two entries, read at a sample point, are then checked exactly on the domain.
Usage: ksp_i_split.py"""
from prefix_loader import prefix_src
import sys, itertools, sympy as sp, numpy as np
from scipy.optimize import linprog
sys.argv = ["x", "4", "1"]
from ksp_i_sym import upart, STARTS, LETTERS, GENS, n0, nL, z
import ksp_i_y0_exact as EX
a0, a, xi, ze, w, s = sp.symbols("a0 a xi zeta w s", nonnegative=True)
X, Z = sp.symbols("X Z")
BAD = [LETTERS.index(k) for k in (42, 43, 44, 45)]
fails = []
# ---- (1) each lead line meets conv(H_0 + EXTRA)
HULL = [(sp.sympify(h[0]).subs(EX.n, EX.n), sp.sympify(h[1])) for h in EX.H0 + EX.EXTRA]
lines_ok = 0
for si in BAD:
    v = [sp.sympify(x).subs({n0: EX.n, z: EX.W + 1}) for x in STARTS[si]]
    for k, kp in ((v[0:2], v[2]), (v[3:5], v[5])):
        c = (-k[1], k[0])
        val = [sp.expand(c[0] * h[0] + c[1] * h[1]) for h in HULL]          # c . h_j ; need kp in [min, max] over the hull
        ok = False
        for i, j in itertools.combinations(range(len(HULL)), 2):            # kp between c.h_i and c.h_j for all (n0, W)
            lo, hi = sp.cancel(kp - val[i]), sp.cancel(val[j] - kp)
            o1, s1 = EX.onesign(lo) if lo != 0 else (True, 1)
            o2, s2 = EX.onesign(hi) if hi != 0 else (True, 1)
            if o1 and o2 and s1 >= 0 and s2 >= 0: ok = True; break
            lo, hi = sp.cancel(val[i] - kp), sp.cancel(kp - val[j])
            o1, s1 = EX.onesign(lo) if lo != 0 else (True, 1)
            o2, s2 = EX.onesign(hi) if hi != 0 else (True, 1)
            if o1 and o2 and s1 >= 0 and s2 >= 0: ok = True; break
        lines_ok += ok
        if not ok: fails.append(("line", LETTERS[si]))
print(f"lead lines of letters 42-45 meeting conv(H_0 + two extra points) exactly: {lines_ok}/8")
# ---- (2) Proposition 161 with one ratio per row
exec(prefix_src("ksp_i_fullproof.py", "def bound(", start="def sub_for("))
exec(prefix_src("ksp_i_fullproof.py", "fails=[]; cnt=0", start="def bound("))
exec(prefix_src("ksp_i_fullproof.py", "bad=[]; nchk=0", start="def absmax("))
fails_ = fails
def parts(si, gi):
    v, g = STARTS[si], GENS[gi]
    kU, kP = v[0:2], v[3:5]; pU = (-kU[1], kU[0]); pP = (-kP[1], kP[0])
    return (sp.expand(g[2] * pU[0]), sp.expand(g[2] * pU[1])), (sp.expand(g[5] * pP[0]), sp.expand(g[5] * pP[1]))
def split_bound(si, gi, Teven, subs):
    tot = 0
    for p in parts(si, gi):
        if p == (0, 0): continue
        b = bound((-p[0], -p[1]), Teven, subs)
        if b is None: return None
        tot += b
    return tot
c1 = c3 = 0
for si in BAD:
    for gi in range(len(GENS)):
        tf, tU = upart(si, gi)
        if all(p == (0, 0) for p in parts(si, gi)): continue
        for Teven in (True, False):
            subs = sub_for(Teven); b = split_bound(si, gi, Teven, subs)
            if b is None: fails_.append(("sign", LETTERS[si], gi, Teven)); continue
            if gi not in (20, 21, 24, 25):
                c1 += 1
                if sign_on(tf - b, subs) not in (0, 1): fails_.append(("step1", LETTERS[si], gi, Teven))
            else:
                g = GENS[gi]; l1 = sum((x if sign_on(x, subs) in (0, 1) else -x) for x in g[6:8])
                v = STARTS[si]; states = []
                if any(x != 0 for x in v[6:9]): states.append(("start", v[6:8]))
                if any(x != 0 for x in v[0:2]): states.append(("FC", v[0:2]))
                if any(x != 0 for x in v[3:5]): states.append(("C1", v[3:5]))
                for name, lead in states:
                    c3 += 1; A_ = absmax(lead, subs)
                    if A_ is None: fails_.append(("lead", LETTERS[si], gi, name)); continue
                    if sign_on(tf - b + A_ * (g[8] - l1), subs) not in (0, 1): fails_.append(("step3", LETTERS[si], gi, Teven, name))
print(f"Prop 161, Steps 1 and 3 for letters 42-45 with one ratio per row: {c1} + {c3} cases")
# ---- Step 2, abstract dead certificates with one chain per part
al1, ka1, d1, s1, al2, ka2, d2, s2 = sp.symbols("al1 ka1 d1 s1 al2 ka2 d2 s2", nonnegative=True)
A1, K1, D1, S1, A2, K2, D2, S2 = sp.symbols("A1 K1 D1 S1 A2 K2 D2 S2")
sub = {n0: 1 + a0, nL: 1 + a}; Xv = 2 * (1 + a0) + 2 + xi
def nonneg(e, vs):
    e = sp.expand(e); return e == 0 or all(c >= 0 for c in sp.Poly(e, *vs).coeffs())
def chain_of(p, Asym, K, S):
    p = [sp.expand(x.subs(sub)) for x in p]
    smp = {a0: 1, a: 2, z: 1000}
    i = 0 if abs(p[0].subs(smp)) >= abs(p[1].subs(smp)) else 1
    Mx, mx = p[i], p[1 - i]
    sgnM = 1 if Mx.subs(smp) > 0 else -1; Mx, mx = sgnM * Mx, sgnM * mx
    if sgnM < 0: return None
    mixed = mx.subs(smp) < 0
    if not orient_ok(Mx, mx, mixed): return None      # the sample-point choice, checked exactly on the domain
    global norient; norient += 1
    return Asym * Mx + ((K + S) * (-mx) if mixed else -S * mx)
w_ = sp.Symbol("w_", nonnegative=True); norient = 0
def orient_ok(Mx, mx, mixed):
    """Mx >= 0, and mx <= 0 <= Mx + mx (mixed) or 0 <= mx <= Mx (same sign), coefficientwise after n0 = 1 + a0,
    n = 1 + a, X = 2 n0 + 2 + xi, z = n X + 2 n0 + w (this covers both parities)"""
    zsub = {z: (1 + a) * Xv + 2 * (1 + a0) + w_}
    def nn(e):
        e = sp.expand(sp.sympify(e).subs(zsub)); return e == 0 or all(c >= 0 for c in sp.Poly(e, a0, a, xi, w_).coeffs())
    return nn(Mx) and ((nn(-mx) and nn(Mx + mx)) if mixed else (nn(mx) and nn(Mx - mx)))
c2 = 0
for si in BAD:
    for gi in (20, 21, 24, 25):
        tf, tU = upart(si, gi)
        if tU == (0, 0): continue
        tf = sp.expand(tf.subs(sub)); lam = 1 if sp.degree(tf, z) == 2 else z
        pK, pP = parts(si, gi)
        chK = chain_of(pK, A1, K1, S1) if pK != (0, 0) else 0
        chP = chain_of(pP, A2, K2, S2) if pP != (0, 0) else 0
        if chK is None or chP is None: fails_.append(("dead orientation", LETTERS[si], gi)); continue
        c2 += 1; okk = False
        for (Aq, Kq, Sq, Dq) in ((A1, K1, S1, D1), (A2, K2, S2, D2)):
            beta = (2 + a) * Aq + Kq + Sq
            P = sp.expand(lam * tf - lam * (chK + chP) - (z**2 - beta * (z + 1) + beta - Dq))
            k1 = P.coeff(z, 1); k0 = P.coeff(z, 0)
            if sp.expand(P - k1 * z - k0) != 0: continue
            vs = [al1, ka1, d1, s1, al2, ka2, d2, s2, xi, a0, a]
            for Ar1 in (Xv - 1 - al1, al1):
                for Ar2 in (Xv - 1 - al2, al2):
                    rep = {A1: Ar1, K1: 2 * (1 + a0) + ka1, D1: a * (2 * (1 + a0) + ka1) + 1 + d1, S1: s1,
                           A2: Ar2, K2: 2 * (1 + a0) + ka2, D2: a * (2 * (1 + a0) + ka2) + 1 + d2, S2: s2, X: Xv}
                    k1r = sp.expand(k1.subs(rep)); k0r = sp.expand(k0.subs(rep))
                    if nonneg(k1r, vs) and nonneg(k1r * ((1 + a) * Xv + 2 * (1 + a0)) + k0r, vs): okk = True; break
                if okk: break
            if okk: break
        if not okk: fails_.append(("step2", LETTERS[si], gi))
print(f"Prop 161, Step 2 for letters 42-45 with one chain per part: {c2} dead pairs; "
      f"sign pattern and order of the parts checked exactly: {norient} parts")
from collections import Counter
print("failures:", len(fails_), Counter((f[0], f[1]) for f in fails_))
