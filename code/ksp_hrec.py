"""Two-ended recursion for the support function of the U-ratio hull H_t (single-variable letters).
h_t(u) = max over the 28 middle maps (g, v): (g >= 0 ? g h_{t-1}(u) : |g| h_{t-1}(-u)) + v.u   [exact: maps are similarities]
CLAIM: h_t(u) = max( n h_{t-1}(u) + max_j (n + [u_j > 0]) u_j ,  (n+1) h_{t-1}(-u) - n min(u_1, u_2) )  for all t >= 1.
Also records min over tests of h_t(u)/max|u_j|.  H_0 = all single-variable first letters.  Usage: ksp_hrec.py ntests [seed]"""
import sys, random, pickle, sympy as sp
import ksp_tletters as TL
NT = int(sys.argv[1]); SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
W, n = sp.symbols("W n"); LET = pickle.load(open("ksp_vletters.pkl", "rb"))
U = [(0,0,1,0,0,1), (0,0,1,1,0,0), (0,0,1,0,1,0)]
MAPS = set(); START = set()
for Lt, (vb, ch) in LET["mid"]:
    if len(vb) == 1:
        MAPS.add((sp.expand(Lt.get((U[1], U[1]), 0)), sp.expand(Lt.get((U[0], U[1]), 0)), sp.expand(Lt.get((U[0], U[2]), 0))))
for Lt, (vb, ch) in LET["first"]:
    if len(vb) == 1 and (TL.INIT, U[0]) in Lt:
        START.add((sp.expand(Lt.get((TL.INIT, U[1]), 0)), sp.expand(Lt.get((TL.INIT, U[2]), 0))))
MAPS = [sp.lambdify(n, m, "math") for m in sorted(MAPS, key=str)]; START = [sp.lambdify(n, s, "math") for s in sorted(START, key=str)]
print(len(MAPS), "maps,", len(START), "start points")
random.seed(SEED); bad = 0; minratio = {}; tot = 0
for _ in range(NT):
    T = random.randint(2, 9); ns = [random.choice([1, 1, 2, 3, 5, 12, 60]) for _ in range(T)]
    u = random.choice([(1, 1), (-1, -1), (1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1),
                       (random.randint(-9, 9), random.randint(-9, 9))])
    if u == (0, 0): continue
    M = max(abs(u[0]), abs(u[1])); mu = (-u[0], -u[1])
    hp = max(s(ns[0])[0] * u[0] + s(ns[0])[1] * u[1] for s in START); hm = max(-s(ns[0])[0] * u[0] - s(ns[0])[1] * u[1] for s in START)
    for t in range(1, T):
        m = ns[t]; full = []
        for w, (a, b) in ((u, (hp, hm)), (mu, (hm, hp))):
            best = None
            for f in MAPS:
                g, v1, v2 = f(m); val = (g * a if g >= 0 else -g * b) + v1 * w[0] + v2 * w[1]
                best = val if best is None else max(best, val)
            red = max(m * a + max((m + (1 if x > 0 else 0)) * x for x in w), (m + 1) * b - m * min(w))
            tot += 1
            if best != red: bad += 1; print("MISMATCH", ns[:t+1], w, best, red) if bad < 6 else None
            full.append(best)
        hp, hm = full
        for h in (hp, hm): minratio[t] = min(minratio.get(t, 1e9), h / M)
print(tot, "steps tested; mismatches", bad); print("min h_t(u)/max|u_j| by t:", {k: round(v, 3) for k, v in sorted(minratio.items())})
