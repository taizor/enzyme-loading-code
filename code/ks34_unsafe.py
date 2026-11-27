"""Unsafe side of Conjecture 34 (kinase on the two ends of a T-tier path) for given T, every target tier i:
 1. target = kshare_probe.target(T, {0,T-1}, i, fam) with fam = odd (T odd) or even (T even);
 2. its universal formula (symbolic, kshare_univ) at the probe vertex equals q(W) (W - K_i) exactly, with
    K_i = n_i (prod_{j != i}(n_j + 1) + [T even]) - 1 and q = 1 (odd) or W + 1 (even);
 3. kshare_compete.py finds competitor-free weights (subprocess).
Usage: ks34_unsafe.py T [i ...]"""
import sys, subprocess, time, sympy as sp, symengine as se
import kshare_univ as U
from kshare_probe import target
T = int(sys.argv[1]); S = {0, T - 1}; Sx = U.setup(T, S)
tiers = [int(x) for x in sys.argv[2:]] if len(sys.argv) > 2 else list(range(T))
fam = "even" if T % 2 == 0 else "odd"; ns = sp.symbols(f"n0:{T}"); W = sp.Symbol("W")
for i in tiers:
    t0 = time.time()
    mono, vert = target(T, S, Sx, i, fam)
    e = U.symbolic(Sx, mono, U.Rows(Sx)); sub = {}
    for s in e.free_symbols:
        st = str(s)
        if st == "W": continue
        head, j = st.rsplit("_", 1)
        sub[s] = se.sympify(str(vert[head][int(j)])) if head in vert else 0
    val = sp.expand(sp.sympify(str(se.expand(e.subs(sub)))))
    K = ns[i] * (sp.prod([ns[j] + 1 for j in range(T) if j != i]) + (1 if T % 2 == 0 else 0)) - 1
    q = W + 1 if T % 2 == 0 else 1
    exact = sp.expand(val - q * (W - K)) == 0
    out = subprocess.run([sys.executable, "kshare_compete.py", str(T), f"0,{T-1}", str(i), fam], capture_output=True, text=True).stdout
    line = [l for l in out.splitlines() if "competitor-free" in l or "infeasible" in l]
    rows = [l for l in out.splitlines() if "matchable" in l]
    print(f"T = {T}, tier {i} ({fam}): vertex value == q(W)(W - K_i): {exact}; {rows[0].strip() if rows else ''}; "
          f"{line[0].strip() if line else out[-300:]} ({time.time()-t0:.0f}s)", flush=True)
