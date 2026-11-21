# independent numeric audit of Corollary 150: exact interval recursion (diag_d/transint.py) at W = W*, many random sizes, j <= L-3
import sys, random, subprocess, re, os
random.seed(int(os.environ.get("SEED", "11"))); worst = {}
for it in range(int(os.environ.get("NS", "120"))):
    T = random.randint(5, 8); L = T - 1; j = random.randint(1, L - 3)
    ns = [random.choice([1, 1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    out = subprocess.run([sys.executable, "diag_d/transint.py", ",".join(map(str, ns)), str(j)], capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=".", BNA="1")).stdout
    for m in re.finditer(r"\('(\w)', '(\w)'\): (?:np\.float64\()?(-?[\d.e+-]+)", out):
        k = m.group(1); v = float(m.group(3))
        if k not in worst or v < worst[k][0]: worst[k] = (v, ns, j)
print({k: (round(v[0], 5), v[1], v[2]) for k, v in worst.items()})
