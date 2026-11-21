"""Numerical certificate of the safe side of Conjecture 64 at given sizes, any T, following Proposition 73 in full:
for EVERY interval [a, b] of the path with at least two tiers -- closed-start type if a = 0, open-start type if a >= 1 --
all connected words are >= 0 at the interval's own W* x (1 + 1e-5, 1.05, 1.5, 3, 10, 100, 1e4), and some word is < 0 at
W*(1 - 1e-5) (sharpness); plus monotonicity of W* over all sub-intervals; plus (symbolic, once) the one-tier open
problems: every last letter's entry level-0 -> final is >= 0 for n >= 1, W >= 2n - 1.
Engine: ksp_mitm.py (meet in the middle, no cone pruning).  Usage: ksp_cert.py n0,n1,...,nL"""
import sys, os, time, sympy as sp
ns = [int(x) for x in sys.argv[1].split(",")]; T = len(ns)
import ksp_mitm as M
W, n = sp.symbols("W n"); a_, s_ = sp.symbols("a s"); t0 = time.time()
bad1 = 0; cnt1 = 0
for Lt, _ in M.LET["last"]:
    e = Lt.get((M.Z[0], M.TL.FINAL))
    if e is None: continue
    cnt1 += 1; p = sp.Poly(sp.expand(e.subs(W, 2 * n - 1 + s_).subs(n, 1 + a_)), a_, s_)
    if not all(c > 0 for c in p.coeffs()): bad1 += 1
print(f"one-tier open problems: {cnt1} last letters with a level-0 -> final entry, not positive: {bad1}", flush=True)
ok = bad1 == 0; MULT = [float(x) for x in os.environ['GRID'].split(',')] if os.environ.get('GRID') else [1 + 1e-5, 1.05, 1.5, 3, 10, 100, 1e4]; nint = 0
for a in range(T):
    for b in range(a + 1, T):
        sub = ns[a:b + 1]; typ = "closed" if a == 0 else "open"; Ws = M.wclosed(sub); t1 = time.time()
        up = [M.min_value(typ, sub, Ws * f) for f in MULT]; lo = M.min_value(typ, sub, Ws * (1 - 1e-5))
        good = all(v >= -M.TOLR for v in up); sharp = lo < -M.TOLR; ok &= good and sharp; nint += 1
        print(f"  [{a},{b}] {typ} n = {sub}, W* = {Ws:.4f}: nonnegative on the grid {good}, sharp {sharp} (lo ratio {lo:.2e}) ({time.time()-t1:.0f}s)", flush=True)
Wf = M.wclosed(ns); mono = all(M.wclosed(ns[a:b]) <= Wf * (1 + 1e-12) for a in range(T) for b in range(a + 2, T + 1)); ok &= mono
print(f"n = {ns}: {nint} intervals; monotonicity {mono}; SAFE SIDE CERTIFIED NUMERICALLY: {ok} ({time.time()-t0:.0f}s)")
