"""Support function of the U ratios of DEAD words (last non-carrier letter X, carriers above), h^D_t, compared with the full
h_t of Lemma 77, in the same-sign directions -(M, m), M >= m >= 0 (and +(M, m)).
Recursion: D_0 = first X letters; D_t = X_t(H_{t-1}) u C0_t(D_{t-1}).   Usage: ksp_hdead.py nsizes"""
import sys, random, numpy as np
_a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A
def gv(kind, n, first=False):
    out = []
    if first:
        for e in A.FIRST[kind]:
            v = A.mat(e, n, 1000.0, 1, 9)[0]; out.append(v[1:3].copy())
        return out
    for e in A.MID[kind]:
        M = A.mat(e, n, 1000.0); out.append((M[1, 1], M[0, 1:3].copy()))
    return out
def hD(t, ns, U):
    """(h^D_t(U), h^D_t(-U)) for directions U (k x 2)"""
    if t == 0:
        P = np.array(gv("X", ns[0], True)); return (U @ P.T).max(1), (-U @ P.T).max(1)
    hp, hm = A.h_pair(t - 1, ns, U); dp, dm = hD(t - 1, ns, U); n = ns[t]
    def best(hpos, hneg, dpos, dneg, V):
        out = np.full(len(V), -np.inf)
        for g, v in gv("X", n):
            out = np.maximum(out, (g * hpos if g >= 0 else -g * hneg) + V @ v)
        for g, v in gv("C0", n):
            out = np.maximum(out, (g * dpos if g >= 0 else -g * dneg) + V @ v)
        return out
    return best(hp, hm, dp, dm, U), best(hm, hp, dm, dp, -U)
if __name__ == "__main__":
    random.seed(5); worst = {}
    for _ in range(int(_a[1])):
        T = random.randint(4, 10); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
        X, Z = ns[0] + 1, ns[0]
        for t in range(0, T - 3):
            if t > 0: X, Z = (ns[t] + 1) * X + (ns[t] if t % 2 else 0), (ns[t] + 1) * Z + (0 if t % 2 else ns[t])
            U = np.array([[1.0, r] for r in np.linspace(0, 1, 11)])
            hp, hm = A.h_pair(t, ns, U); dp, dm = hD(t, ns, U)
            for name, val in (("h(+)/M", hp), ("h(-)/M", hm), ("hD(+)/M", dp), ("hD(-)/M", dm)):
                key = (name, t % 2); r = (val - X * 1.0).max(); worst[key] = max(worst.get(key, -np.inf), r)
    for k in sorted(worst): print(k, "max over directions (M=1) of value - X_t*M:", round(worst[k], 6))
