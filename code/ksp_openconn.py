"""Open-start connected words (Proposition 73, second type): the path is entered at the level-0 state, so its tier 0 is
a MIDDLE tier; connected words have levels 1-2 at every internal cut, hence a two- or three-variable letter on tier 0.
Full backward enumeration with generator letters (Lemma 70) and deduplication; no cone pruning.
Sign test at W*(1 +- eps), W* = threshold of the CLOSED path with the same sizes (Theorem 38 for length 2,
Conjecture 64 forms for length >= 3).  Usage: ksp_openconn.py m nsizes [nmax] [seed]"""
import sys, os, time, random, numpy as np
m = int(sys.argv[1]); NSZ = int(sys.argv[2]); NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
sys.argv = ["x", str(max(m, 3)), "1"]
import ksp_l1class as A, ksp_l12class as B, ksp_tletters as TL
LET = A.LET; GM = B.GM; L = m - 1
Z = [(0, 0, 0, 0, 0, 0)]
MID11 = [A.lam(Lt, A.L1, A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 1 and k in GM]
EMPTY = [A.lam(Lt, B.L2, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 0]
OPEN1 = [A.lam(Lt, Z, A.L1) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 2 and k in GM]
OPEN2 = [A.lam(Lt, Z, B.L2) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 3 and k in GM]
def wclosed(ns):
    if len(ns) == 2:
        n0, n1 = ns; a = n1 * (n0 + 2) - 1; b = n0 * (n1 + 2) - 2; c = 2 * n0 * (n1 + 1) - 1
        return max(a, (b + (b * b + 4 * c) ** 0.5) / 2)
    return A.wstar(ns)
def ap(ents, nv, Wv, R): return np.vstack([(A.mat(e, nv, Wv) @ R.T).T for e in ents]) if len(R) else np.zeros((0, 9))
def min_value(ns, Wv):
    c1 = np.zeros((len(A.GENF), 9)); c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(A.GENF):
        for j, f in ents: c1[k, j] = f(ns[L], Wv)
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    R1, R2 = c1, c2
    for t in range(L - 1, 0, -1):
        R1, R2 = (B.dedup(np.vstack([ap(MID11, ns[t], Wv, R1), ap(B.MID12, ns[t], Wv, R2)])),
                  B.dedup(np.vstack([ap(B.MID22, ns[t], Wv, R2), ap(EMPTY, ns[t], Wv, R1)])))
    V1 = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in OPEN1]); V2 = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in OPEN2])
    return min((V1 @ R1.T).min(), (V2 @ R2.T).min()), (len(R1), len(R2))
if __name__ == "__main__":
    random.seed(SEED); EPS = float(os.environ.get("EPS", "1e-5"))
    for _ in range(NSZ):
        ns = ([int(x) for x in os.environ['SIZES'].split(',')] if os.environ.get('SIZES') else [random.randint(1, NMAX) for _ in range(m)]); Ws = wclosed(ns); TOL = 1e-12 * Ws ** 3; t0 = time.time()
        if os.environ.get('WABS'):
            Wl = [float(x) for x in os.environ['WABS'].split(',')]
            okw = all(min_value(ns, Wq)[0] >= -1e-12 * Wq ** 3 for Wq in Wl)
            print(f"WABS check, n = {ns}: all words >= 0 at W in {Wl}: {okw}", flush=True); continue
        hi, sz = min_value(ns, Ws * (1 + EPS)); lo, _ = min_value(ns, Ws * (1 - EPS))
        print(f"open start, length {m}, n = {ns}, closed W* = {Ws:.6f}: all connected >= 0 at W*(1+eps): {hi >= -TOL}; "
              f"some < 0 at W*(1-eps): {lo < -TOL}; |R1|, |R2| at cut 0: {sz} ({time.time()-t0:.0f}s)", flush=True)
