"""Checks for Proposition 96: (C1) for the hull vertices V1, V5, V8, V9, V10 from Q_L(W) >= 0 (the last form for odd T,
the main last-tier form for even T).  Exact integers, random sizes T = 4..11.
 X, Z: coefficients of x and z in beta_{L-2};  Pi = prod_{u<=L-2}(n_u+1).
 (id)  odd T:  Q_L = z^2 - (b + (b+1) X)(c z + c) - (b+1) Z z;
       even T: beta_L = c(b+1) X + Z + c,  beta_L - delta_L = Z c (b-1) + 2 b c (X - Pi) + b c.
 (h)   bounds: for M >= m >= 0, h(+-(M, m)) <= X M, and the smaller sign (+ for odd L-2, - for even L-2) <= (X-1) M;
       V8: h(x8, -z8) <= X x8 + Z z8, and <= that - (x8 - z8) when L-2 is odd.
 (v)   the five inequalities s_f >= bound at integer W >= W_L, and directly s_f >= exact h.
Usage: ksp_uvert2.py N"""
import sys, random, math, sympy as sp
from ksp_rule import all_forms
from ksp_uvert import h, verts
random.seed(31); N = int(sys.argv[1]); bad = {"id": 0, "h": 0, "v": 0, "exact": 0}; tot = 0
for _ in range(N):
    T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20, 50, 400]) for _ in range(T)]; b, c = ns[L - 1], ns[L]; tot += 1
    X, Z = ns[0] + 1, ns[0]
    for t in range(1, L - 1): X, Z = (ns[t] + 1) * X + (ns[t] if t % 2 else 0), (ns[t] + 1) * Z + (0 if t % 2 else ns[t])
    Pi = math.prod(n + 1 for n in ns[:L - 1]); F = all_forms([sp.Integer(v) for v in ns]); bL, dL = int(F[L][0]), int(F[L][1])
    disc = (2 - bL) ** 2 - 4 * (1 - 2 * bL + dL); W0 = int((-(2 - bL) + math.isqrt(disc)) // 2) + 2
    for Wi in (W0, 3 * W0 + 1):
        z = Wi + 1; Q = z * z - bL * (Wi + 2) + dL
        if Q < 0: bad["id"] += 1
        if T % 2:
            if Q != z * z - (b + (b + 1) * X) * (c * z + c) - (b + 1) * Z * z: bad["id"] += 1
        elif bL != c * (b + 1) * X + Z + c or bL - dL != Z * c * (b - 1) + 2 * b * c * (X - Pi) + b * c: bad["id"] += 1
        small_plus = (L - 2) % 2 == 1
        V = verts(b, c, Wi)
        for i in (0, 4, 7, 8, 9):
            sf, su = V[i]; u = (-su[0], -su[1])
            if abs(u[0]) < abs(u[1]): u = (u[1], u[0])
            hx = h(ns, L - 2, u)
            if u[0] * u[1] >= 0:
                M = abs(u[0]); plus = u[0] > 0; bound = (X - 1) * M if plus == small_plus else X * M
            else:
                x8, z8 = abs(u[0]), abs(u[1]); plus = u[0] > 0; bound = X * x8 + Z * z8 - ((x8 - z8) if plus == small_plus else 0)
            if hx > bound: bad["h"] += 1
            if sf < bound: bad["v"] += 1
            if sf < hx: bad["exact"] += 1
print(f"{tot} sizes, two W each: identity/hypothesis violations {bad['id']}, bound violations {bad['h']}, s_f < bound {bad['v']}, s_f < exact h {bad['exact']}")
