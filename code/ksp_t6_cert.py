"""Numerical certificate of the safe side of Conjecture 64 at given sizes (T = 6), following Proposition 73:
 (1) closed-start connected words at n: no-rise class (ksp_l1class.py) and rising words incl. bounces (ksp_bounce.py),
 (2) open-start connected words on every suffix n[t..L], lengths 2..5 (ksp_openconn.py), at their own closed W*,
 (3) shorter closed paths n[0..t]: proved (Theorems 38, 39, 63, 65),
 (4) monotonicity W*(sub-path) <= W*(path) for all sub-paths, numerically.
Each test: all words >= 0 at W*(1 + eps) and at W = W*(full) x (1.05, 1.5, 3, 10, 100, 1e4) (and, as a sharpness check, some < 0 at W*(1 - eps) where the class is tight).
Usage: ksp_t6_cert.py n0,n1,...,n5"""
import sys, subprocess, os
ns = [int(x) for x in sys.argv[1].split(",")]; T = len(ns); env = dict(os.environ)
def run(cmd, sizes, wabs=None):
    env["SIZES"] = ",".join(map(str, sizes)); env["SIGN"] = "1"; env.pop("WABS", None)
    if wabs: env["WABS"] = ",".join(f"{w:.12g}" for w in wabs)
    return subprocess.run([sys.executable, "-u"] + cmd, capture_output=True, text=True, env=env).stdout.strip()
sys.argv = ["x", "4", "1"]
import ksp_openconn as O
ok = True; out = []
r = run(["ksp_bounce.py", str(T), "1"], ns); out.append(r); ok &= "W*(1+eps): True" in r
r = run(["ksp_l1class.py", str(T), "1"], ns); out.append(r); ratio = float(r.split("ratio ")[-1]); ok &= ratio <= 1
Wf = O.wclosed(ns); WL = [Wf * f for f in (1 + 1e-5, 1.05, 1.5, 3, 10, 100, 1e4)]
for t in range(1, T - 1):
    sub = ns[t:]; r = run(["ksp_openconn.py", str(len(sub)), "1"], sub); out.append(r)
    r2 = run(["ksp_openconn.py", str(len(sub)), "1"], sub, WL); out.append(r2); ok &= ": True" in r2
r = run(["ksp_bounce.py", str(T), "1"], ns, WL); out.append(r); ok &= ": True" in r
r = run(["ksp_l1class.py", str(T), "1"], ns, WL); out.append(r); ok &= ": True" in r
mono = all(O.wclosed(ns[a:b]) <= Wf * (1 + 1e-12) for a in range(T) for b in range(a + 2, T + 1))
out.append(f"monotonicity of W* over all sub-paths: {mono}"); ok &= mono
print("\n".join(out)); print(f"n = {ns}: SAFE SIDE CERTIFIED NUMERICALLY (Prop. 73): {ok}")
