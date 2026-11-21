"""Proposition 109: the dead words of the extreme coupled tails, for every T >= 4 and W >= W*.
Bellman reduction (hand): for a U row w = (u_1, u_2) with u_1, u_2 >= 0, M = max, m = min, the worst dead word is
an X letter (or a first X) at a tier tau with the carriers of ratio -(n+1) above, and its cost is at most the chain
   A'_tau M - B''_tau m,
where C'_tau(x, z) = A'_tau x + B'_tau z is the chain of Theorem 86(a) cut at L-3 (C_tau = (a+1) C'_tau + a z) and
0 <= B''_tau <= B'_tau (the stop's Z-part is dropped: h_{tau-1}(+-w) <= X M on the larger side, (X-1) M on the smaller).
Hence the dead condition follows from  s_f - (A' M - B'' m) >= 0  given  Q_tau = z^2 - b x - (b+1) C_tau >= 0.
 sym : identity  k (s_f - lam (A' M - B'' m)) = Q_tau + R  with R a sum of terms that are >= 0 on the domain, for the
       U parts 13284, 14163, 12760 (mirrors: 19944, 19098, 20495), symbolic in a, b, c, W, A', B', B''.
 num N : numerical checks of the Bellman reduction (all 7 carriers and 7 X letters, exact h) against the alternating
       chain, of the crude bound, and of the correspondence of A' with C'_tau, at N random sizes.
Usage: ksp_dead_prop.py sym | num N"""
import sys, pickle
_a = sys.argv[:]; sys.argv = ["x"]
import sympy as sp
a, b, c, W, A1, B1, B2 = sp.symbols("a b c W A1 B1 B2", nonnegative=True)
z = W + 1; x = (c + 1) * (W + 2) - 1; zpp = z - b * (c + 1); mu = (b + 1) * (c + 1) * W + b * c + b + 1
Q = z ** 2 - b * x - (b + 1) * ((a + 1) * (A1 * x + B1 * z) + a * z)
CASES = {  # name: (s_f, M, m, lam) with the U row = lam * (m, M) up to order
    "13284": (z * zpp, (a + 1) * (b + 1) * (c + 1) * W + b * c + b + 1, zpp, 1),
    "14163": ((W + a + 1) * zpp, mu, zpp, a + 1),
    "12760": (z * zpp - a ** 2 * (b + 1) * (c + 1) - a * c, mu - a * (b + 1) * (c + 1), zpp - a * (b + 1) * (c + 1), a + 1)}
def sym():
    import ksp_fl as F
    D = F.domain(2 * F.b * (F.c + 2) * (F.a + 1))
    def pos(e):
        e = sp.expand(e)
        if e == 0: return True
        p = sp.Poly(e, a, b, c, W)
        q = F.CTX.from_dict({tuple(int(v) for v in mm): int(k) for mm, k in p.terms()})
        return F.pos(q, D)
    d = pickle.load(open("ksp_uhull2.pkl", "rb"))
    for name, (sf, M, m, lam) in CASES.items():
        u = [sp.sympify(str(F.CTX.from_dict(xx)).replace("^", "**"), locals={"a": a, "b": b, "c": c, "W": W}) for xx in d["U"][int(name)]]
        ok_u = sp.expand(u[0] - sf) == 0 and {sp.expand(u[1]), sp.expand(u[2])} == {sp.expand(lam * m), sp.expand(lam * M)}
        # R = lam*(...) form:  sf - lam(A1 M - B2 m) - Q  =  lam*A1*((b+1)x - M)*?  -- we use the decomposition
        R1 = lam * A1 * ((b + 1) * x - M) if lam == a + 1 else A1 * ((a + 1) * (b + 1) * x - M)
        R2 = sf - z ** 2 + b * x + (b + 1) * a * z
        R3 = (b + 1) * (a + 1) * B1 * z + lam * B2 * m
        ident = sp.expand(sf - lam * (A1 * M - B2 * m) - Q - R1 - R2 - R3) == 0
        signs = [pos(((b + 1) * x - M) if lam == a + 1 else ((a + 1) * (b + 1) * x - M)), pos(R2), pos(m), pos(M - m)]
        print(f"{name}: U part matches {ok_u}; identity {ident}; terms >= 0 on the domain (coef of A1, R2, m, M - m): {signs}")
def CHAIN(ns, x, z):
    """copy of ksp_tailIIp.chain (that module runs code on import): C_tau of Theorem 86(a)"""
    L = len(ns) - 1; be = [(ns[0] + 1) * x + ns[0] * z]
    for t in range(1, L - 1): be.append((ns[t] + 1) * be[-1] + ns[t] * (x if t % 2 else z))
    out = {}
    for tau in range(L - 1):
        v = ns[tau] * (x + z) if tau == 0 else ns[tau] * (be[tau - 1] + (x if tau % 2 else z))
        for t in range(tau + 1, L - 1): v = (ns[t] + 1) * v + ns[t] * (x if (L - t) % 2 else z)
        out[tau] = v
    return out
def num(N):
    import random, numpy as np
    sys.argv = ["x", "4", "1"]
    import ksp_l1class as A, ksp_fl as F
    from ksp_rise2_num import ev, roots
    from ksp_hdead import hD
    chain = CHAIN
    d = pickle.load(open("ksp_uhull2.pkl", "rb")); U = {k: [F.CTX.from_dict(xx) for xx in d["U"][k]] for k in (13284, 14163, 12760, 19944, 19098, 20495)}
    random.seed(6); bad = {"bellman": 0, "crude": 0, "corrA": 0, "corrB": 0, "dead": 0}; cnt = 0; worst = 0.0
    def alt(ns, L, M_, m_, crude, w):
        X_ = ns[0] + 1; Xs = [X_]
        for t in range(1, L - 2): X_ = (ns[t] + 1) * X_ + (ns[t] if t % 2 else 0); Xs.append(X_)
        vals = []
        for tau in range(0, L - 2):
            if tau == 0: Dv = ns[0] * (M_ - m_)
            elif crude: Dv = ns[tau] * (Xs[tau - 1] + (1 if tau % 2 else 0)) * M_
            else:
                hp, hm = A.h_pair(tau - 1, ns, np.array([w])); Dv = ns[tau] * max(hp[0] + M_, hm[0] - m_)
            for t in range(tau + 1, L - 2): Dv = (ns[t] + 1) * Dv + ns[t] * (M_ if (L - 3 - t) % 2 == 0 else -m_)
            vals.append(Dv)
        return vals
    for _ in range(N):
        T = random.randint(5, 10); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]; Ws = max(roots(ns))
        a_ = ns[L - 2]
        C1 = chain(ns, 1.0, 0.0); C0 = chain(ns, 0.0, 1.0)
        cr1 = alt(ns, L, 1.0, 0.0, True, None); cr0 = alt(ns, L, 0.0, 1.0, True, None)
        for tau in range(L - 2):
            if abs(cr1[tau] - C1[tau] / (a_ + 1)) > 1e-9 * C1[tau]: bad["corrA"] += 1
            B2 = -cr0[tau]; Bp = (C0[tau] - a_) / (a_ + 1)
            if not (-1e-9 <= B2 <= Bp + 1e-9): bad["corrB"] += 1
        for k, u in U.items():
            for Wv in (Ws, 1.7 * Ws):
                r = [ev(p, (ns[L - 2], ns[L - 1], ns[L], Wv)) for p in u]; w = np.array([r[1], r[2]]); M_, m_ = w.max(), w.min()
                _, dm = hD(L - 3, ns, np.array([w])); exact = dm[0]   # (C1) uses h(-w): s_f >= h_{L-3}(-w)
                ea = max(alt(ns, L, M_, m_, False, w)); ca = max(alt(ns, L, M_, m_, True, w)); cnt += 1
                if abs(ea - exact) > 1e-9 * abs(exact): bad["bellman"] += 1
                if ca < exact * (1 - 1e-12): bad["crude"] += 1
                if r[0] < ca * (1 - 1e-12): bad["dead"] += 1
                worst = max(worst, ca / r[0])
    print(f"{cnt} (size, W, U part) cases at T = 5..10: exact dead support hD_{{L-3}}(-w) vs alternating chain with exact stops: "
          f"{bad['bellman']} mismatches; crude chain below hD: {bad['crude']}; s_f below the crude chain: {bad['dead']} "
          f"(max crude/s_f = {worst:.4f}); A' correspondence failures {bad['corrA']}, 0 <= B'' <= B' failures {bad['corrB']}")
if __name__ == "__main__":
    sym() if _a[1] == "sym" else num(int(_a[2]))
