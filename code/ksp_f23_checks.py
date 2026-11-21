"""Checks for the families F3 and F2 against all single-variable prefixes (Theorems 87-89).
Notation: z = W+1, x = A_L = (c+1)(W+2)-1 (F3), x' = c(W+2) (F2), b = n_{L-1}, c = n_L,
  beta_0 = (n_0+1) X + n_0 z,  beta_t = (n_t+1) beta_{t-1} + n_t (X if t odd else z)   (X = x or x').
 sym            identities, T = 4..Tmax:  Q_{L-1} = s_f - b beta_{L-2}(x, z)        (F3; s_f = z(z-b) even T, z^2 - b x odd T)
                                         Q_L     = z^2 - b x' - (b+1) beta_{L-2}(x', z)   (F2, odd T)
                                         Q_{L+1} = z^2 - b x' - (b+1) C'_1                 (F2, even T; chain stopped at tier 1)
 brute TAIL T k  brute-force threshold (all carriers, ksp_p1g.py) against the prediction, k random sizes
 bell N          F2: Bellman recursion with all options = max over stop words (even T) or beta (odd T);
                 the domination inequalities of Theorem 89; threshold <= W*
 rows N          F2: random carrier words at W >= the hypothesis: carried rows, bounds, entering letters, first letters
Usage: ksp_f23_checks.py sym Tmax | brute TAIL T k [nmax] | bell N | rows N"""
import sys, random, numpy as np, sympy as sp
from ksp_rule import all_forms
mode = sys.argv[1]
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
def betas(ns, x, z):
    L = len(ns) - 1; out = [(ns[0] + 1) * x + ns[0] * z]
    for t in range(1, L - 1): out.append((ns[t] + 1) * out[-1] + ns[t] * (x if t % 2 else z))
    return out
def stop_costs(ns, x, z):
    """F2, even T (mirror coordinates): tau -> cost of 'alternating carriers above tau, stop on tau' (X for even tau, the
    entering letter of the empty enzyme, ratio +n and offset (n+1) x, for odd tau)."""
    L = len(ns) - 1; be = betas(ns, x, z); out = {}
    for tau in range(L - 1):
        n = ns[tau]; v = n * (x + z) if tau == 0 else n * be[tau - 1] + (n + 1) * x if tau % 2 else n * (be[tau - 1] + z)
        for t in range(tau + 1, L - 1): v = (ns[t] + 1) * v + ns[t] * (z if t % 2 else x)
        out[tau] = v
    return out
def bisect(f, hi):
    lo = 0.0
    for _ in range(100):
        m = (lo + hi) / 2
        if f(m) >= 0: hi = m
        else: lo = m
    return hi
def pred(tail, ns):
    L = len(ns) - 1; b, c = ns[L - 1], ns[L]; r = roots(ns)
    if tail in ("Io", "Ie"): return r[L - 1]
    if tail == "IV": return r[L]
    return bisect(lambda W: (W + 1) ** 2 - b * c * (W + 2) - (b + 1) * max(stop_costs(ns, c * (W + 2), W + 1).values()), 4 * max(r))
if mode == "sym":
    W = sp.Symbol("W")
    for T in range(4, int(sys.argv[2]) + 1):
        ns = sp.symbols(f"n0:{T}"); L = T - 1; b, c = ns[L - 1], ns[L]; F = all_forms(list(ns)); z = W + 1; x = (c + 1) * (W + 2) - 1; xp = c * (W + 2)
        Q = lambda i: (W + 1) ** 2 - F[i][0] * (W + 2) + F[i][1]
        sf = z * (z - b) if T % 2 == 0 else z * z - b * x
        res = [f"F3: Q_(L-1) == s_f - b beta_(L-2): {sp.expand(sf - b * betas(ns, x, z)[-1] - Q(L - 1)) == 0}"]
        if T % 2: res.append(f"F2: Q_L == z^2 - b x' - (b+1) beta'_(L-2): {sp.expand(z * z - b * xp - (b + 1) * betas(ns, xp, z)[-1] - Q(L)) == 0}")
        else: res.append(f"F2: Q_(L+1) == z^2 - b x' - (b+1) C'_1: {sp.expand(z * z - b * xp - (b + 1) * stop_costs(ns, xp, z)[1] - Q(L + 1)) == 0}")
        print(f"T = {T}: " + "; ".join(res), flush=True)
elif mode == "brute":
    tail, T, k = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    sys.argv = ["x", tail, str(T), "0"]; import ksp_p1g as P
    random.seed(4); ok = 0
    for _ in range(k):
        ns = [random.randint(1, nmax) for _ in range(T)]; r = roots(ns)
        thr = bisect(lambda m: P.worst(ns, m, "all") + 1e-10, 3 * max(r)); pv = pred(tail, ns); good = abs(thr - pv) < 1e-6 * pv; ok += good
        print(f"{tail} T = {T}, n = {ns}: brute {thr:.5f}, predicted {pv:.5f}, W* = {max(r):.5f}{'' if good else '  DIFF'}", flush=True)
    print(f"{tail} T = {T}: {ok}/{k} agree")
elif mode == "bell":
    N = int(sys.argv[2]); random.seed(6); bad = [0] * 8; tot = 0; worst = 0.0; nodd = 0
    for _ in range(N):
        T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20, 50, 400]) for _ in range(T)]; r = roots(ns); b, c = ns[L - 1], ns[L]; tot += 1
        for f in (0.3, 1.0, 7.0):
            Wv = f * max(r); x, z = c * (Wv + 2), Wv + 1; n0 = ns[0]; p, q = (n0 + 1) * x + n0 * z, n0 * x + (n0 + 1) * z; Gp, Gm = p, n0 * (x + z)
            for t in range(1, L - 1):
                n = ns[t]
                Gp, Gm = (max(n * p + (n + 1) * x, n * q + n * z + x, (n - 1) * Gp + n * x, Gm + n * (x + z), (n + 1) * Gm + n * z),
                          max(n * (p + x), n * (q + z), (n - 1) * Gm + n * z, Gp + n * (x + z), (n + 1) * Gp + n * x))
                p, q = max(n * p + (n + 1) * x, (n + 1) * q + n * z), max(n * q + (n + 1) * z, (n + 1) * p + n * x)
            want = betas(ns, x, z)[-1] if T % 2 else max(stop_costs(ns, x, z).values())
            if abs(Gp - want) > 1e-12 * want: bad[0] += 1
        if T % 2: continue
        # even T: domination, exact integers at an integer W
        nodd += 1; pr = lambda a, b_: int(np.prod([ns[u] + 1 for u in range(a, b_ + 1)], dtype=object)) if a <= b_ else 1
        F = all_forms([sp.Integer(v) for v in ns]); thr = pred("VI", ns); worst = max(worst, thr / max(r))
        if thr > max(r) * (1 + 1e-9): bad[1] += 1
        for Wi in (int(max(r)) + 1, 3 * int(max(r)) + 5, 7):
            z = Wi + 1; xp = c * (Wi + 2); x = xp + z; Cp = stop_costs(ns, xp, z); Cf = {}
            be = betas(ns, x, z)
            for tau in range(L - 1):      # F1 chain: X on tau, then the same flips
                v = ns[tau] * (x + z) if tau == 0 else ns[tau] * (be[tau - 1] + (x if tau % 2 else z))
                for t in range(tau + 1, L - 1): v = (ns[t] + 1) * v + ns[t] * (z if t % 2 else x)
                Cf[tau] = v
            Q = lambda i: (Wi + 1) ** 2 - F[i][0] * (Wi + 2) + F[i][1]
            for tau in range(L - 1):
                Pt = z * z - b * xp - (b + 1) * Cp[tau]; Qt = z * z - b * x - (b + 1) * Cf[tau]
                if Qt != Q(tau): bad[2] += 1
                if tau % 2 == 0 and Pt < Qt + b * z: bad[3] += 1
                if tau % 2 and tau >= 3:
                    K = pr(tau + 1, L - 2); Pi = pr(0, tau - 1); n = ns[tau]
                    X = ns[0] + 1
                    for t in range(1, tau): X = (ns[t] + 1) * X + (ns[t] if t % 2 else 0)
                    O = sum(ns[j] * pr(j + 1, tau - 1) for j in range(1, tau, 2))
                    if X < Pi: bad[4] += 1
                    if Pt < Qt - (b + 1) * K * (xp - n * (X + 1) * z) + b * z: bad[4] += 1
                    if F[L][0] - F[tau][0] - (b + 1) * K * c < (b + 1) * K * (c * (Pi + O - 2) - 2 * n * Pi - 1): bad[5] += 1
                    if F[L][1] > (2 * c + 1) * pr(0, L - 2): bad[6] += 1
                    if Wi > max(r) and Pt < 0: bad[7] += 1
    print(f"bell: {tot} sizes ({nodd} with even T). Violations: Bellman value {bad[0]}, threshold above W* {bad[1]}, Q_tau identity {bad[2]}, "
          f"even tau {bad[3]}, odd tau comparison {bad[4]}, beta_L - beta_tau {bad[5]}, delta_L {bad[6]}, P_tau < 0 above W* {bad[7]}; max threshold / W* = {worst:.6f}")
elif mode == "rows":
    N = int(sys.argv[2]); sys.argv = ["x", "IV", "5", "0"]; import ksp_p1g as P, pickle
    A = P.A; b_, c_, W_ = sp.symbols("b c W"); RT = {tl: [sp.lambdify((b_, c_, W_), e, "math") for e in pickle.load(open(f"ksp_tail_{tl}.pkl", "rb"))] for tl in ("IV", "VI")}
    random.seed(8); bad = [0] * 6; tot = 0; ent = 0
    for _ in range(N):
        T = random.randint(4, 9); L = T - 1; tl = "IV" if T % 2 else "VI"; ns = [random.choice([1, 1, 2, 3, 6, 15]) for _ in range(T)]; r = roots(ns); b, c = ns[L - 1], ns[L]
        W0 = r[L] if T % 2 else max(r[:L - 1] + r[L:]); Wv = random.choice([1.0, 1.0, 1.3, 5.0, 100.0]) * W0
        v = np.array([f(b, c, Wv) for f in RT[tl]]); z = Wv + 1; Lam = Wv + b + 1; t0 = random.randint(0, L - 2)
        for t in range(L - 2, t0, -1):
            e = random.choice(A.MID["C0"]); Mx = A.mat(e, ns[t], Wv); Lam *= (Wv - Mx[1, 1]); v = Mx @ v
        tot += 1; tol = 1e-9; live, dead, lp, dp = ((v[7:9], v[4:6], v[6], v[3]) if tl == "IV" else (v[4:6][::-1], v[7:9][::-1], v[3], v[6]))
        if np.abs(dead).max() > tol * Lam * z or abs(dp) > tol * Lam * z: bad[0] += 1
        if abs(live[0] + 2 * c * Lam) > tol * Lam * z or abs(live[1] - Lam * z) > tol * Lam * z: bad[0] += 1
        if abs(lp) > Lam * z * (1 + tol): bad[1] += 1
        u = v[1:3] if tl == "IV" else v[1:3][::-1]; sig = abs(u[0]) / (c * (Wv + 2))
        if sig > Lam * (b + 1) / (Wv + b + 1) * (1 + tol) or abs(abs(u[1]) - sig * z) > tol * sig * z: bad[2] += 1
        if v[0] < -tol * Lam * z: bad[3] += 1
        if t0 == 0:
            for kind in A.FIRST:
                for e in A.FIRST[kind]:
                    f = A.mat(e, ns[0], Wv, 1, 9)[0]
                    if f @ v < -1e-9 * (np.abs(f) @ np.abs(v)): bad[4] += 1
        else:
            for e in A.MID["FC" if tl == "IV" else "C1"]:
                Am = (v @ A.mat(e, ns[t0], Wv)[:3].T)[None, :]; hm, hp = A.h_pair(t0 - 1, ns, -Am[:, 1:3]); ent += 1
                if Am[0, 0] - hm[0] < (Wv * Wv - 1) * Lam - Lam * (Wv + 2) * (Wv + 7) / 2 - tol * Lam * z * Wv or Am[0, 0] - hm[0] < 0: bad[5] += 1
    print(f"rows: {tot} random carrier words (F2 tails; W at or above the hypothesis). Violations: row formulas {bad[0]}, |s_p| {bad[1]}, sigma {bad[2]}, "
          f"s_f >= 0 {bad[3]}, first letters {bad[4]}, entering letters ({ent} tested) {bad[5]}")
