# numeric: smallest W at which the transport+defect final check (kinds b, c) holds, versus W* and candidate domains
import sys, os, random
sys.argv = ["x", "1,1", "1"]
import sympy as sp, ksp_risej_dec2 as Dm, ksp_rule as R
B_ = Dm.B
def check(ns, j, Wd, kind, sig=1.0):
    L = len(ns) - 1; c = ns[L]; W1 = Wd + 1
    X = ns[0] + 1
    Xs = [X]
    for t in range(1, L): X = (ns[t] + 1) * X + (ns[t] if t % 2 else 0); Xs.append(X)
    XP = Xs[j - 1]; a = ns[j]; Xj = Xs[j]; XL = Xs[L - 1]
    P = 1
    for u in range(j + 1, L): P *= ns[u] + 1
    m = min(P // (ns[u] + 1) for u in range(j + 1, L))
    D = 1 + 2 * (a + 1) * XP / W1; rho = Xj * D / W1; kap = 2 * P * rho
    if (L - 1) % 2 == 0: A_, B2 = D * (XL - 1) + kap, D * XL + kap
    else: A_, B2 = D * XL + kap, D * (XL - 1) + kap
    S = (D * (Xj - 1) - sig) * m
    if kind == "c" and os.environ.get("C0S"):
        mc = min(min(2, ns[u]) * P // (ns[u] + 1) for u in range(j + 1, L)); S = D * (Xj - 1) * mc
        if os.environ.get("C0S") == "2": S = D * (Xj - 1) * m
    worst = 9e99
    for ci, ents in enumerate(B_.GEN2F):
        col = [0.0] * 9
        for jj, f in ents: col[jj] = float(f(c, Wd))
        isc = any(abs(x) > 0 for x in col[6:])
        if isc != (kind == "c"): continue
        for U in (True, False):
            xb = col[0:3] if U else col[3:6]
            if all(x == 0 for x in xb): continue
            lead, oth, x2 = (xb[0], xb[1], xb[2]) if U else (xb[1], xb[0], xb[2])
            for so in (1, -1):
                for k_, end in enumerate((-A_ if U else -B2, B2 if U else A_)):
                    v = lead + so * rho * oth + x2 * (end + (S if k_ == 0 else -S))
                    worst = min(worst, v / (abs(lead) + 1e-300))
    return worst
def wstar(ns): return Dm.A.wstar(ns)
def wneed(ns, j, kind):
    Ws = wstar(ns); lo, hi = 0.5 * Ws, 3 * Ws
    if check(ns, j, hi, kind) < 0: return float('inf')
    for _ in range(40):
        mid = (lo + hi) / 2
        if check(ns, j, mid, kind) >= 0: hi = mid
        else: lo = mid
    return hi
if __name__ == "__main__":
    random.seed(int(os.environ.get("SEED", "1"))); kind = os.environ.get("KIND", "c"); worst = 0; rows = []
    for it in range(int(os.environ.get("NS", "150"))):
        T = random.randint(5, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
        j = random.randint(1, L - 3)
        Ws = wstar(ns); wn = wneed(ns, j, kind)
        fs = [float(b) - 1 for b, d in R.rule_forms([sp.Integer(x) for x in ns])]
        rows.append((wn / Ws, ns, j, [round(x / Ws, 3) for x in fs]))
    rows.sort(key=lambda r: -r[0])
    for r in rows[:12]: print(round(r[0], 4), r[1], "j =", r[2], "rule forms/W*:", r[3])
