# validity of the conjectured sided box (Lemma 117 sharpened) for the level-2 left vectors l = p R_j, random sizes, W = fac W*
import sys, random
_SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 3; sys.argv = ["x", "1,1", "1"]
import numpy as np, os, ksp_risej_dec2 as D
A, B = D.A, D.B
def check(ns, j, fac):
    Wv = fac * A.wstar(ns)
    V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in D.FIRST])
    for t in range(1, j):
        V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in D.MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
    Lft = np.vstack([V @ A.mat(e, ns[j], Wv) for e in B.MID12])
    Xv = ns[0] + 1
    for t in range(1, j + 1): Xv = (ns[t] + 1) * Xv + (ns[t] if t % 2 else 0)
    Pi = int(np.prod([v + 1 for v in ns[:j]])); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
    Pj = int(np.prod([v + 1 for v in ns[:j + 1]])); dl = float(os.environ.get("DSCALE", "1")) * Pj / (Wv + 1); big, sml = Xv * (1 + dl), (Xv - (1 if j % 2 == 1 else 0)) * (1 + dl)
    R = {2: (-big, sml), 1: (-sml / (Wv + 1), big / (Wv + 1)), 3: (-sml / (Wv + 1), big / (Wv + 1)), 5: (-sml, big),
         6: (-dl / (Wv + 1), (1 + dl) / (Wv + 1)), 7: (-(1 + dl) / (Wv + 1), dl / (Wv + 1))}
    LEAD = {1: 0, 2: 0, 3: 4, 5: 4, 6: 8, 7: 8}; worst = {}
    for i, (lo, hi) in R.items():
        rows = Lft[np.abs(Lft[:, (i // 3) * 3:(i // 3) * 3 + 3]).max(1) > 0]; ld = rows[:, LEAD[i]]
        if (ld <= 0).any(): return {"leadneg": i}
        q = rows[:, i] / ld
        worst[i] = (float((q.max() - hi) / (hi - lo)), float((lo - q.min()) / (hi - lo)))
    return worst
random.seed(_SEED)
bad = 0; tot = 0; mx = -9
for it in range(70):
    T = random.choice([5, 6, 7]); L = T - 1; j = random.randint(1, L - 2); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
    for fac in (1.0, 1.3, 4.0):
        w = check(ns, j, fac); tot += 1
        if "leadneg" in w: bad += 1; print("lead <= 0", ns, j, fac, w); continue
        m = max(max(a, b) for a, b in w.values()); mx = max(mx, m)
        if m > 1e-12: bad += 1; print("box violated", ns, j, fac, {k: (round(a, 4), round(b, 4)) for k, (a, b) in w.items() if max(a, b) > 0})
print(f"{tot} cases; violations {bad}; max relative excess {mx:.4g} (<= 0 means inside)")
