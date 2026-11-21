"""Class (ii) of Conjecture 64's safe side: closed connected words with NO rise = single-variable level-1 prefix on tiers
0..L-1 followed by a last generator into level 1 (GENF, 42 rows).  Checks for Proposition 158 (manuscript rev 561+).

 sec 1  U-only rows (12..17):  h_t(+-e1): the larger side is X_t (e1 for even t, -e1 for odd t), the smaller <= X_t - 1;
        diagonal sides <= 2 pr(1,t) - 1;  even T: beta_main = n_L (X_{L-1}+1) + G and beta_main >= delta_main;
        odd T: beta_L - n_L X_{L-1} >= n0 pr(1,L-1)  (Lemma 127).          [exact integers / sympy coefficients]
 sec 2  dead slice of the vertex rows 26, 27, 29 (and mirrors 30, 32, 28, 31, 33 by proportionality / Lemma 87):
        z^2-type t_f - (crude Bellman chain of Prop 109 at cut L-1) - Q_tau(W) = k1 z + k0 with k1, k0 >= 0,
        symbolic in n_i = 1 + a_i for T = 4..TMAX, every tau <= L-1.  Also: the crude chain dominates the exact
        Bellman chain and h^D (numerical, ksp_hdead).
 sec 3  cone certificates: every other mixed U part = sum of nonneg multiples of U-only rows / vertex rows + e_f
        (exact sympy, domain pieces c = 1; c >= 2, z >= c^2; c >= 2, 2c+2 <= z <= c^2).
 sec 4  alive slices: K/P box (e = D1 - |D2| >= 1 at cut L-1, numerically at random sizes) and the coupled bound
        t_f - X M + lead - |t_c| >= 0 for the rows that only have a dead certificate; lead >= |other|, |t_c| for all rows.
 sec 5  end to end: the exact level-1 class minimum (ksp_l1class.min_value) >= 0 at W* on random sizes.
Usage: ksp_norise_proof.py [sec ...] (default all)  env TMAX (default 8), NS (default 300)"""
import sys, os, random, itertools
_ARGV = sys.argv[:]
import numpy as np, sympy as sp
sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_rule as KR, ksp_hdead as HD, ksp_mitm as Mm
sys.argv = _ARGV
SECS = (set(_ARGV[1:]) or {"1", "2", "3", "4", "5"}) if __name__ == "__main__" else set()
TMAX = int(os.environ.get("TMAX", "8")); NS = int(os.environ.get("NS", "300"))
nn, WW = sp.symbols("n W"); c, z = sp.symbols("c z")

def Xchain(ns, t):
    X = ns[0] + 1
    for s in range(1, t + 1): X = (ns[s] + 1) * X + (ns[s] if s % 2 else 0)
    return X
def pr(ns, a, b):
    p = 1
    for u in range(a, b + 1): p *= ns[u] + 1
    return p
def row(k):
    d = {A.L1.index(A.ST1[j]): sp.sympify(e) for j, e in A.GEN[k].items()}
    return [sp.expand(sp.sympify(d.get(i, 0)).subs({nn: c, WW: z - 1})) for i in range(9)]
def coeff_nonneg(p, vs):
    p = sp.expand(p)
    if p == 0: return True
    return all(v >= 0 for v in sp.Poly(p, *vs).coeffs())

# ---------------------------------------------------------------- sec 1
if "1" in SECS:
    random.seed(11); bad = 0
    for it in range(20000):
        T = random.randint(1, 12); ns = [random.choice([1, 1, 2, 3, 5, 10, 40]) for _ in range(T)]
        p, q = ns[0] + 1, ns[0]; a, b = 1, 0; X = ns[0] + 1
        for t in range(T):
            if t > 0:
                n = ns[t]
                p, q = max(n * p + n + 1, (n + 1) * q), max(n * q, (n + 1) * p + n)       # Lemma 77, u = e1
                a, b = max(n * a + n + 1, (n + 1) * b - n), max(n * b - n, (n + 1) * a + n)  # u = (1,1)
                X = (n + 1) * X + (n if t % 2 else 0)
            big, small = (p, q) if t % 2 == 0 else (q, p)
            if big != X or small > X - 1 or max(a, b) > 2 * pr(ns, 1, t) - 1: bad += 1
    print(f"sec 1: h_t(+-e1) parity sides and diagonal bound at 20000 random prefixes: {bad} violations")
    for T in range(4, TMAX + 1):
        av = sp.symbols(f"a0:{T}"); ns = [1 + x for x in av]; L = T - 1
        X = 1 + 0 * av[0]
        X = ns[0] + 1
        for s in range(1, L): X = (ns[s] + 1) * X + (ns[s] if s % 2 else 0)
        if T % 2 == 0:
            beta, delta = KR.last_even(ns)[0]
            G = sum((ns[j] * sp.Mul(*[ns[u] + 1 for u in range(j + 1, L - 1)]) for j in range(0, L - 2) if j % 2 == 0), 0)
            ok1 = sp.expand(beta - ns[L] * (X + 1) - G) == 0; ok2 = coeff_nonneg(beta - delta, av)
            print(f"  T = {T} (even): beta_main = n_L(X+1) + G: {ok1};  beta_main - delta_main >= 0 coefficientwise: {ok2}")
        else:
            beta, delta = KR.last_odd(ns)
            ok = coeff_nonneg(beta - ns[L] * X - ns[0] * sp.Mul(*[ns[u] + 1 for u in range(1, L)]), av)
            print(f"  T = {T} (odd): beta_L - n_L X - n0 pr(1,L-1) >= 0 coefficientwise: {ok};  beta_L - delta_L >= 0: {coeff_nonneg(beta - delta, av)}")

# ---------------------------------------------------------------- sec 2
def chainAB(ns, tau):
    """crude Bellman chain of Prop 109 at cut L-1 (stop's m-part dropped): chain <= A*M - B*m; returns (A, Seq, Sne)"""
    L = len(ns) - 1; t = L - 1
    if tau == 0: A0 = ns[0]
    else: A0 = ns[tau] * (Xchain(ns, tau - 1) + (1 if tau % 2 else 0))
    Mt = lambda s: sp.Mul(*[ns[u] + 1 for u in range(s + 1, L)])
    Seq = sum((ns[s] * Mt(s) for s in range(tau + 1, L) if (t - s) % 2 == 0), 0)
    Sne = sum((ns[s] * Mt(s) for s in range(tau + 1, L) if (t - s) % 2 == 1), 0)
    return A0 * Mt(tau) + Seq, Seq, Sne
if "2" in SECS:
    for T in range(4, TMAX + 1):
        av = sp.symbols(f"a0:{T}"); ns = [1 + x for x in av]; L = T - 1; cc = ns[L]
        fo = KR.rule_forms(ns); allok = True
        for tau in range(L):
            Aa, Seq, Sne = chainAB(ns, tau); b, d = fo[tau]
            Mt = sp.Mul(*[ns[u] + 1 for u in range(tau + 1, L)])
            Pi = sp.Mul(*[ns[u] + 1 for u in range(0, tau)])
            dd = 0
            for i in range(tau): dd = (ns[i] + 1) * dd + (-1) ** i
            ct = Pi - dd
            # identity beta - A(c+1) = n_tau c_tau M_tau + Sne
            idok = sp.expand(b - Aa * (cc + 1) - ns[tau] * ct * Mt - Sne) == 0
            ks = {27: (b - Aa * (cc + 1) + Sne, b - d + cc * Aa),          # M = (c+1)z - c, m = z, t_f = z^2
                  29: (b + cc - Aa * (cc + 1) + Sne, b - d + cc * Sne),     # M = (c+1)z, m = z + c, t_f = z^2 + c z
                  26: (b + cc - (cc + 1) * (Aa - Sne), b - d)}              # M = m = (c+1)z, t_f = z^2 + c z
            for r, (k1, k0) in ks.items():
                ok = idok and coeff_nonneg(k1, av) and coeff_nonneg(k0 + 0 * av[0], av)
                allok &= ok
                if not ok: print("   FAIL", T, tau, r)
        print(f"sec 2: T = {T}: identity and k1, k0 >= 0 for rows 26, 27, 29 at every tau: {allok}", flush=True)
    # crude chain >= exact Bellman chain = h^D (numerical)
    random.seed(5); viol = 0; mism = 0
    for it in range(NS):
        T = random.randint(4, 9); ns = [random.choice([1, 1, 1, 2, 3, 5, 10, 30]) for _ in range(T)]
        L = len(ns) - 1; cc = ns[L]; Wv = Mm.wclosed(ns)
        for w in (((cc + 1) * Wv + 1, Wv + 1), (Wv + cc + 1, (cc + 1) * (Wv + 1)), ((cc + 1) * (Wv + 1), (cc + 1) * (Wv + 1))):
            M_, m_ = max(w), min(w)
            hd = HD.hD(L - 1, ns, -np.array([w], float))[0][0]
            ub = max(float(chainAB(ns, tau)[0]) * M_ - float(chainAB(ns, tau)[2]) * m_ for tau in range(L))
            if hd > ub * (1 + 1e-12) + 1e-9: viol += 1
    print(f"sec 2: crude chain >= h^D_(L-1)(-w) for rows 26, 27, 29 at {NS} random sizes: {viol} violations")

# ---------------------------------------------------------------- sec 3
UO = list(range(12, 18)); DV = [26, 27, 29, 30, 32]
a_, w_ = sp.symbols("a w", nonnegative=True)
def nonneg_rat(expr, sub):
    e = sp.together(sp.expand(sp.sympify(expr).subs(sub))); num, den = sp.fraction(e)
    def sg(p):
        p = sp.expand(p)
        if p == 0: return 0
        P = sp.Poly(p, a_, w_); cs = P.coeffs()
        return 1 if all(x >= 0 for x in cs) else (-1 if all(x <= 0 for x in cs) else None)
    s1, s2 = sg(num), sg(den)
    return s1 == 0 or (s1 is not None and s2 is not None and s1 * s2 == 1)
def certify(k, gens, sub):
    U = row(k)[:3]
    for g1, g2 in itertools.combinations(gens, 2):
        U1, U2 = row(g1)[:3], row(g2)[:3]
        det = sp.simplify(U1[1] * U2[2] - U1[2] * U2[1])
        if det == 0: continue
        l1 = sp.simplify((U[1] * U2[2] - U[2] * U2[1]) / det); l2 = sp.simplify((U1[1] * U[2] - U1[2] * U[1]) / det)
        nu = sp.simplify(U[0] - l1 * U1[0] - l2 * U2[0])
        if all(nonneg_rat(x, sub) for x in (l1, l2, nu)): return (g1, g2, sp.factor(l1), sp.factor(l2), sp.factor(nu))
    return None
if "3" in SECS:
    pieces = {"c=1": {c: 1, z: 4 + w_}, "c>=2,z>=c^2": {c: 2 + a_, z: (2 + a_) ** 2 + w_},
              "c>=2,2c+2<=z<=c^2": {c: 2 + a_, z: 2 * (2 + a_) + 2 + w_}}
    # the last piece is a box in (a, w): use z = 2c+2 + w with w <= c^2 - 2c - 2; certificates checked for all w >= 0 first,
    # then (if needed) with the substitution z = c^2 - v.
    allok = True; FAILED3 = set()
    for k in range(18, 42):
        if k in DV: continue
        res = []
        for pn, sub in pieces.items():
            r = certify(k, UO, sub); kind = "full"
            if r is None: r = certify(k, UO + DV, sub); kind = "dead"
            if r is None and pn == "c>=2,2c+2<=z<=c^2":
                sub2 = {c: 2 + a_, z: (2 + a_) ** 2 - w_}
                r = certify(k, UO, sub2); kind = "full(z=c^2-v)"
                if r is None: r = certify(k, UO + DV, sub2); kind = "dead(z=c^2-v)"
            if r is None: allok = False; FAILED3.add((k, pn))
            res.append((pn, kind if r else "NONE", r[:2] if r else None))
        print(f"sec 3: row {k}: {res}", flush=True)
    print("sec 3: all mixed U parts certified by the coefficient test:", allok, "(open pieces:", sorted(FAILED3), "; see the explicit certificates below)")

# ---------------------------------------------------------------- sec 4
if "4" in SECS:
    x_ = sp.symbols("x", nonnegative=True); Xs = sp.Symbol("X")
    doms = {"c=1": {c: 1, Xs: 2 + x_, z: 4 + x_ + w_}, "c>=2": {c: 2 + a_, Xs: 2 + x_, z: (2 + a_) * (2 + x_) + w_}}
    DEADONLY = {26, 27, 28, 29, 30, 31, 32, 33}; C1DEAD = {19, 20, 22, 23, 25, 34, 35, 36, 40, 41}
    allok = True
    for k in list(range(0, 12)) + list(range(18, 42)):
        t = row(k)
        for dn, sub in doms.items():
            P = lambda e: coeff_nonneg(sp.expand(sp.sympify(e).subs(sub)), [a_, x_, w_])
            for part, (lead, oth, tc) in (("K", (t[4], t[5], t[3])), ("P", (t[8], t[7], t[6]))):
                if lead == 0 and oth == 0 and tc == 0: continue
                ok = P(lead - oth) and P(lead + oth) and P(lead - tc) and P(lead + tc)
                if k in DEADONLY or (k in C1DEAD and dn == "c=1"):
                    U0, U1, U2 = t[0], t[1], t[2]
                    same = P(U1) and P(U2) or (P(-U1) and P(-U2))
                    Mx = U1 if (P(U1 - U2) and P(U1 + U2)) or (P(-U1 + U2) and P(-U1 - U2)) else U2
                    if not P(Mx): Mx = -Mx
                    dom = P(Mx - U1) and P(Mx + U1) and P(Mx - U2) and P(Mx + U2)
                    ok = ok and same and dom and P(U0 - Xs * Mx + lead - tc) and P(U0 - Xs * Mx + lead + tc)
                allok &= ok
                if not ok: print("   FAIL", k, dn, part)
    print("sec 4: lead >= |other|, |t_c| for all rows with K/P parts; coupled bound for the dead-certificate rows:", allok)
    # box: e = D1 - |D2| >= 1 for every alive level-1 prefix vector at cut L-1 (numerical, full forward enumeration)
    random.seed(3); worst = np.inf
    for it in range(int(os.environ.get("NBOX", "12"))):
        T = random.randint(4, 5); ns = [random.choice([1, 1, 2, 3, 10, 30]) for _ in range(T)]; L = T - 1
        Wv = Mm.wclosed(ns)
        V = Mm.stack([A.mat(e, ns[0], Wv, 1, 9) for e in Mm.START["closed"][0]])
        for tt in range(1, L): V = Mm.stack(Mm.fw(Mm.MID11, ns[tt], Wv, V))
        V = V[np.abs(V[:, 0]) > 0]; V = V / V[:, 0:1]
        K = V[np.abs(V[:, 3]) > 1e-9]; Pp = V[np.abs(V[:, 6]) > 1e-9]
        e1 = (K[:, 4] - np.abs(K[:, 5])).min() if len(K) else np.inf; e2 = (Pp[:, 8] - np.abs(Pp[:, 7])).min() if len(Pp) else np.inf
        worst = min(worst, e1, e2)
    print(f"sec 4: smallest e = D1 - |D2| (and mirror) over alive prefixes at cut L-1, random T = 4, 5 sizes: {worst:.3f}")

# ---------------------------------------------------------------- sec 5
if "5" in SECS:
    random.seed(17); worst = np.inf; worstn = None
    for it in range(int(os.environ.get("N5", "40"))):
        T = random.randint(4, 7); ns = [random.choice([1, 1, 1, 2, 3, 5, 10, 30, 100]) for _ in range(T)]
        A.L = T - 1
        Wv = Mm.wclosed(ns); mv = A.min_value(ns, Wv)
        if mv / Wv ** 3 < worst: worst, worstn = mv / Wv ** 3, ns
    print(f"sec 5: exact level-1 class minimum at W* (normalized by W*^3), worst over random sizes: {worst:.3e} at {worstn}")
if "3" in SECS:
    # rows 24 and 37 on the piece 2c+2 <= z <= c^2: explicit certificates (coefficients are nonneg there by inspection)
    for k, g1, g2 in ((24, 15, 13), (37, 15, 17)):
        U, U1, U2 = row(k)[:3], row(g1)[:3], row(g2)[:3]
        l1 = (c ** 2 - z) / (c * z); l2 = (z - 1) / z
        nu = sp.factor(sp.simplify(U[0] - l1 * U1[0] - l2 * U2[0]))
        ok = all(sp.simplify(U[i] - l1 * U1[i] - l2 * U2[i]) == 0 for i in (1, 2))
        print(f"sec 3: row {k} for z <= c^2: U = (c^2-z)/(cz) U{g1} + (z-1)/z U{g2} + nu e_f, identity {ok}, nu = {nu}")
        EXPL = globals().setdefault("EXPL", {}); EXPL[k] = ok and sp.simplify(nu - (z - c) * (z + c) / c) == 0
    # verdict (added for the public release; no change to the tests above): the only pieces without a coefficient certificate
    # must be those of rows 24 and 37 on 2c+2 <= z <= c^2, and there U = l1 U15 + l2 U_g + nu e_f with l1, l2 >= 0 for 1 <= z <= c^2
    # and nu = (z - c)(z + c)/c >= 0 for z >= c.
    rest = {kp for kp in FAILED3 if not (kp[0] in (24, 37) and kp[1] == "c>=2,2c+2<=z<=c^2")}
    print("sec 3: VERDICT all mixed U parts certified:", not rest and all(EXPL.get(k) for k in (24, 37)))
