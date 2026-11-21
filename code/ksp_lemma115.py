"""Lemma 115: for every two-variable middle letter (all, not only generators) and every level-1 row vector with
  f, d1, q2 >= 0,  |e1|, |e2| <= X f,  |c| <= GAM d1, |d2| <= TH d1,  |p| <= GAM q2, |q1| <= TH q2,
the level-2 coordinates KU.kt, PU.pt and KP.kp of the image are >= 0, provided the scalar conditions printed below hold.
sym: derive the distinct conditions (lead coefficient minus the absolute other coefficients times the bounds).
num N: check the conditions at W = W* with X = X_{j-1}, GAM, TH of Lemma 93 for random sizes and every 1 <= j <= L-2,
       and that |y_i| <= X_{j-1} on the prefix hull (exact support in the axis directions)."""
import sys
_a = sys.argv[:]; sys.argv = ["x", "5", "1"]
import sympy as sp, random
import ksp_l1class as A, ksp_l12class as B
n, W = A.n, A.W; X, GAM, TH = sp.symbols("X GAM TH", positive=True)
L1, L2 = A.L1, B.L2
GROUP = {0: ("U", 0), 1: ("U", 1), 2: ("U", 1), 3: ("K", 2), 4: ("K", 0), 5: ("K", 3), 6: ("P", 2), 7: ("P", 3), 8: ("P", 0)}  # 0 lead, 1 X, 2 GAM, 3 TH
def conditions():
    conds = set()
    for Lt, (vb, ch) in A.LET["mid"]:
        if len(vb) != 2: continue
        for tgt in (L2[0], L2[4], L2[8]):
            lead = {"U": 0, "K": 0, "P": 0}; rest = {"U": 0, "K": 0, "P": 0}; pos = sp.Symbol("Wbig", positive=True)
            for (si, so), e in Lt.items():
                if so != tgt or si not in L1: continue
                g, kind = GROUP[L1.index(si)]; e = sp.sympify(e)
                if kind == 0: lead[g] += e
                else:
                    # |coefficient| with n >= 1, W > n - 1: decide the sign by substitution W = n + 1 + Wbig
                    sgn = sp.sign(sp.simplify(e.subs({n: 3, W: 50}))); rest[g] += sgn * e * (X if kind == 1 else GAM if kind == 2 else TH)
            for g in ("U", "K", "P"):
                if lead[g] != 0 or rest[g] != 0: conds.add(sp.factor(sp.expand(lead[g] - rest[g])))
    return conds
if __name__ == "__main__":
    C = sorted(conditions(), key=str)
    if _a[1] == "sym":
        print(len(C), "distinct conditions (each must be >= 0):")
        for c in C: print("   ", c)
    else:
        from ksp_rise2_num import roots
        fs = [sp.lambdify((n, W, X, GAM, TH), c, "math") for c in C]; random.seed(3); bad = 0; cnt = 0; worst = 1e9; axis = 0
        import numpy as np
        for _ in range(int(_a[2])):
            T = random.randint(4, 9); ns = [random.choice([1, 1, 2, 3, 5, 9, 20]) for _ in range(T)]; Ws = max(roots(ns)); L = T - 1
            Xv = ns[0] + 1; Xs = [Xv]
            for t in range(1, L - 1): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0); Xs.append(Xv)
            for j in range(1, L - 1):
                Pi = 1
                for v in ns[:j]: Pi *= v + 1
                G_ = 1 / (Ws - 2 * Pi + 2); T_ = (1 + (2 * Pi - 2) / (Ws - 2 * Pi + 2)) * np.exp(6 * Pi / Ws ** 2) - 1
                vals = [f(ns[j], Ws, Xs[j - 1], G_, T_) for f in fs]; cnt += 1; bad += min(vals) < 0; worst = min(worst, min(v / Ws ** (2 if abs(v) > Ws ** 1.5 else 1) for v in vals))
                hp, hm = A.h_pair(j - 1, ns, np.array([[1.0, 0.0], [0.0, 1.0]])); axis += max(hp.max(), hm.max()) > Xs[j - 1] * (1 + 1e-12)
        print(f"{cnt} (size, j) cases at W = W*: conditions violated {bad} (smallest normalized value {worst:.3f}); axis support above X_(j-1): {axis}")
