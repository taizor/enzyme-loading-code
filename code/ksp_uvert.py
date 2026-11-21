"""(C1) for the hull vertices of the U parts (ksp_uhull.py): s_f - h_{L-2}(-s_U) at W = W*, exact h by the recursion of
Lemma 77, random sizes with T = 4..11.  Vertices V1..V10 (up to mirror), z = W+1, x = (c+1)(W+2)-1, x' = c(W+2):
 V1 s_f = (z-c)(W+b+1), s_U = (b+1)(Wc+c+1, z-c)      V2 s_f = z(z-b), s_U = b(x,-z)          V3 s_f = z^2-bx, s_U = -b(x,-z)
 V4 s_f = z(z-b(c+1)), s_U = (-bz(c+1), 0)            V5 s_f = z(z-c), s_U = (Wbc+Wc+c+1, z-c)  V6 s_f = z^2-bx', s_U = (b+1)(z,-x')
 V7 s_f = z^2, s_U = (bz(c+1), 0)                     V8 s_f = z(z-bc), s_U = (-c((b+1)z+1), z-bc)
 V9 s_f = z(z-bc-2c), s_U = (-bcz, -b(z-c))           V10 s_f = z(z-bc-2c), s_U = (-bc, -bcz)
Usage: ksp_uvert.py N"""
import sys, random, sympy as sp
from ksp_rule import all_forms
def h(ns, t, u):
    n = ns[0]
    if t == 0:
        pts = [(0, 0), (-n, n), (n, -n), (1, 0), (n + 1, -n), (-(n - 1), n), (0, 1), (-n, n + 1), (n, -(n - 1))]
        return max(u[0] * p + u[1] * q for p, q in pts)
    return hp(ns, t, u)[0]
def hp(ns, t, u):
    """(h_t(u), h_t(-u))"""
    um = (-u[0], -u[1])
    if t == 0: return h(ns, 0, u), h(ns, 0, um)
    a, d = hp(ns, t - 1, u); n = ns[t]
    f = lambda w: max((n + (1 if wj > 0 else 0)) * wj for wj in w)
    return max(n * a + f(u), (n + 1) * d - n * min(u)), max(n * d + f(um), (n + 1) * a - n * min(um))
def verts(b, c, W):
    z = W + 1; x = (c + 1) * (W + 2) - 1; xp = c * (W + 2)
    return [((z - c) * (W + b + 1), ((b + 1) * (W * c + c + 1), (b + 1) * (z - c))), (z * (z - b), (b * x, -b * z)), (z * z - b * x, (-b * x, b * z)),
            (z * (z - b * (c + 1)), (-b * z * (c + 1), 0)), (z * (z - c), (W * b * c + W * c + c + 1, z - c)), (z * z - b * xp, ((b + 1) * z, -(b + 1) * xp)),
            (z * z, (b * z * (c + 1), 0)), (z * (z - b * c), (-c * ((b + 1) * z + 1), z - b * c)), (z * (z - b * c - 2 * c), (-b * c * z, -b * (z - c))),
            (z * (z - b * c - 2 * c), (-b * c, -b * c * z))]
if __name__ == "__main__":
    random.seed(12); N = int(sys.argv[1]); mn = [9.0] * 10; arg = [None] * 10
    for _ in range(N):
        T = random.randint(4, 11); L = T - 1; ns = [random.choice([1, 1, 2, 3, 6, 20, 50, 400]) for _ in range(T)]; r = []
        for bb, d in all_forms([sp.Integer(v) for v in ns]):
            bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; r.append((-p + (p * p - 4 * q) ** 0.5) / 2)
        Wv = max(r)
        for i, (sf, su) in enumerate(verts(ns[L - 1], ns[L], Wv)):
            for sw in (su, (su[1], su[0])):
                m = (sf - h(ns, L - 2, (-sw[0], -sw[1]))) / sf
                if m < mn[i]: mn[i] = m; arg[i] = ns
    for i in range(10): print(f"V{i + 1}: min (s_f - h(-s_U))/s_f at W* = {mn[i]:+.5f}   at n = {arg[i]}")
