import os, sys, json, subprocess, math, random
sys.path.insert(0, '.')
import sympy as sp, ksp_rule as R
random.seed(3); bad = 0
for it in range(25):
    T = random.randint(7, 10); L = T - 1; ns = [random.randint(1, 5) for _ in range(T)]
    j = random.randint(3, L - 3); h = random.randint(1, j - 1); f = random.randint(j + 2, L - 1)
    X = [ns[0] + 1]
    for t in range(1, L): X.append((ns[t] + 1) * X[-1] + (ns[t] if t % 2 else 0))
    pr = lambda a, b: 1 if a > b else math.prod(ns[u] + 1 for u in range(a, b + 1))
    QR1 = pr(1, h - 1); eR1 = X[h - 1] - QR1 * X[0]; QR2 = pr(h + 1, j - 1); eR2 = X[j - 1] - QR2 * X[h]
    Q1 = pr(j + 2, f - 1); e1 = X[f - 1] - Q1 * X[j + 1]; Q2 = pr(f + 1, L - 1); e2 = X[L - 1] - Q2 * X[f]
    vals = dict(A=ns[j]-1, N0=ns[0]-1, R1E=eR1, R1G=QR1-1-eR1, H=ns[h]-1, R2E=eR2, R2G=QR2-1-eR2, N1=ns[j+1]-1, E1=e1, G1=Q1-1-e1,
                B=ns[f]-ns[j+1], E2=e2, G2=Q2-1-e2, C=ns[L]-1, w=0)
    env = dict(os.environ, PREH="1", HPAR="odd" if h % 2 else "even", PARAM="II", JPAR="odd" if j % 2 else "even", FPAR="odd" if f % 2 else "even", TPAR="odd" if T % 2 else "even", PYTHONPATH=".")
    code = ("import os,sys,json; sys.argv=['x','1,1','1'];from prefix_loader import prefix_src;exec(prefix_src('ksp_transG.py','def pos(q)'));"
            "pt=json.loads(sys.stdin.read());print(json.dumps({k:int(v(*[pt.get(n,0) for n in names])) for k,v in DOMS.items()}))")
    out = subprocess.run([sys.executable, "-c", code], input=json.dumps(vals), capture_output=True, text=True, env=env)
    got = json.loads(out.stdout.strip().splitlines()[-1]); rf = [int(b) for b, d in R.rule_forms([sp.Integer(x) for x in ns])]
    for k, i in (("Bh", h), ("Bj", j), ("B0", 0), ("Bf", f), ("Bj1", j + 1)):
        if got[k] != rf[i]: bad += 1; print("MISMATCH", k, ns, j, h, f, got[k], rf[i])
print("mismatches", bad)
