# check the exact domain identities of ksp_transG.py against ksp_rule at random sizes
import os, sys, random, subprocess, importlib
import sympy as sp
random.seed(7); bad = 0; tot = 0
sys.path.insert(0, '.')
import ksp_rule as R
def X_of(ns):
    X = [ns[0] + 1]
    for t in range(1, len(ns) - 1): X.append((ns[t] + 1) * X[-1] + (ns[t] if t % 2 else 0))
    return X
for it in range(60):
    T = random.randint(6, 10); L = T - 1
    ns = [random.randint(1, 6) for _ in range(T)]
    j = random.randint(1, L - 3); f = random.randint(j + 2, L - 1)
    ns[f] = max(ns[j + 1:L]) + random.randint(0, 3)
    X = X_of(ns); pr = lambda a, b: 1 if a > b else __import__('math').prod(ns[u] + 1 for u in range(a, b + 1))
    PI0 = pr(1, j - 1); S0v = X[j - 1] - (ns[0] + 1) * PI0; S1v = PI0 - 1 - S0v
    Q1 = pr(j + 2, f - 1); e1 = X[f - 1] - Q1 * X[j + 1]; Q2 = pr(f + 1, L - 1); e2 = X[L - 1] - Q2 * X[f]
    env = dict(os.environ, PARAM="II", JPAR="odd" if j % 2 else "even", FPAR="odd" if f % 2 else "even", TPAR="odd" if T % 2 else "even")
    if j == 1: env["J1"] = "1"
    vals = dict(A=ns[j] - 1, N0=ns[0] - 1, S0=S0v, S1=S1v, N1=ns[j + 1] - 1, E1=e1, G1=Q1 - 1 - e1, B=ns[f] - ns[j + 1], E2=e2, G2=Q2 - 1 - e2, C=ns[L] - 1, w=0)
    code = ("import os,sys; sys.argv=['x','1,1','1'];os.environ['DOMS']='B0';from prefix_loader import prefix_src;exec(prefix_src('ksp_transG.py','def pos(q)'));"
            "import json;pt=json.loads(sys.stdin.read());print(json.dumps({k:int(v(*[pt.get(n,0) for n in names])) for k,v in DOMS.items()}))")
    out = subprocess.run([sys.executable, "-c", code], input=__import__('json').dumps(vals), capture_output=True, text=True, env=env, cwd='.')
    got = __import__('json').loads(out.stdout.strip().splitlines()[-1])
    nsy = [sp.Integer(x) for x in ns]; rf = [int(b) for b, d in R.rule_forms(nsy)]
    last = [int(b) for b, d in ([R.last_odd(nsy)] if T % 2 else R.last_even(nsy))]
    exp = {"B0": rf[0], "Bj": rf[j], "Bj1": rf[j + 1], "Bf": rf[f]}
    for k in exp:
        tot += 1
        if got[k] != exp[k]: bad += 1; print("MISMATCH", k, ns, j, f, got[k], exp[k])
    tot += 1
    if not (got["Blast"] <= max(last) and (T % 2 == 0 or got["Blast"] == last[0])): bad += 1; print("LAST", ns, got["Blast"], last)
print("checked", tot, "mismatches", bad)
