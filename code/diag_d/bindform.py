# which rule form is binding for W*, versus the largest suffix tier f, the last-tier form and c X_{L-1}
import sys, random
sys.argv = ["x", "1,1", "1"]
import sympy as sp, ksp_rule as R
random.seed(5); cnt = {}; worst = 9
for it in range(400):
    T = random.randint(5, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    j = random.randint(1, L - 2)
    fs = R.rule_forms([sp.Integer(x) for x in ns]); last = [R.last_odd([sp.Integer(x) for x in ns])] if T % 2 else R.last_even([sp.Integer(x) for x in ns])
    bs = [float(b) for b, d in fs]; bl = max(float(b) for b, d in last)
    bmax = max(bs + [bl]); arg = bs.index(max(bs)) if max(bs) >= bl else "last"
    f = max(range(j + 1, L), key=lambda u: ns[u])
    X = ns[0] + 1
    for t in range(1, L): X = (ns[t] + 1) * X + (ns[t] if t % 2 else 0)
    cand = max(bs[f], bl, ns[L] * X)
    k = ("suffix-max" if arg == f else ("last" if arg == "last" else ("suffix" if arg > j else "prefix")))
    cnt[k] = cnt.get(k, 0) + 1; worst = min(worst, cand / bmax)
print(cnt, "min max(beta_f, beta_last, cX)/beta* =", round(worst, 4))
