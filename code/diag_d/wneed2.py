# is max(beta_0, beta_j, beta_{j+1}, beta_f(largest suffix tier), beta_last) - 1 >= W_need(kind) ?   (rule forms exact, tails included)
import sys, os, random
sys.path.insert(0, 'diag_d')
import wneed as WN, sympy as sp, ksp_rule as R
random.seed(int(os.environ.get("SEED", "2"))); kind = os.environ.get("KIND", "c"); res = []
for it in range(int(os.environ.get("NS", "200"))):
    T = random.randint(5, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    j = random.randint(1, L - 3)
    nsy = [sp.Integer(x) for x in ns]
    fs = [float(b) - 1 for b, d in R.rule_forms(nsy)]; last = [float(b) - 1 for b, d in ([R.last_odd(nsy)] if T % 2 else R.last_even(nsy))]
    f = max(range(j + 1, L), key=lambda u: ns[u])
    cands = {"0": fs[0], "j": fs[j], "j1": fs[j + 1], "f": fs[f], "last": max(last)}
    wn = WN.wneed(ns, j, kind); best = max(cands.values())
    res.append((best / wn, ns, j, max(cands, key=cands.get), round(WN.wstar(ns) / wn, 4)))
res.sort()
print("min max(cands)/W_need:", [(round(r[0], 4), r[1], r[2], r[3], "W*/Wneed", r[4]) for r in res[:6]])
