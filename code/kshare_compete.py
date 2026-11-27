"""Competitor test for one target monomial WITHOUT the full set of universal formulas (kinase sharing, T tiers, S).
Weights: every target species (slot) gets an integer weight in [a, b], every other species -1.  A monomial of D variables
competes if its weight is >= the target's.  Write it as counts c_s on the slots plus o variables identified with no slot.
 * o >= 1: with M missing slots and E extra copies (|M| = E + o) the weight deficit is >= (E + o) a - E b + o
   >= E (a - b) + o (a + 1) >= 1 whenever a >= (D - 1)(b - a): such monomials never compete (checked on the final weights).
 * o = 0: the monomial lives on the slots.  A nonzero Cauchy-Binet term needs a perfect matching of its D variables to
   the D conservation laws (law support of a variable contains that of its species column), so the count vectors are
   generated law by law: every law picks a slot whose support contains it (deduplicated).  Each count vector is
   expanded into its labelled patterns (as kshare_univ.patterns: u and X at most once; complexes with labels 1..k,
   or a squared label) and screened numerically (random rows, two W values); nonzero ones are the competitor rows.
Then an LP finds weights with (target - row) . w >= 1 for every row; integer rounding is rechecked.
Usage: kshare_compete.py T "S" i fam      (target from kshare_probe.target; fam = odd | even)
       kshare_compete.py T "S" mech.py k  (k-th mechanism of a mechanism file)"""
import sys, itertools, time, numpy as np
from scipy.optimize import linprog
import kshare_univ as U
from kshare_probe import target
T = int(sys.argv[1]); S = {int(x) for x in sys.argv[2].split(",")}
Sx = U.setup(T, S); D = Sx["D"]
if sys.argv[3].endswith(".py"):
    mono = tuple(sorted(eval(open(sys.argv[3]).read())["mechs"][int(sys.argv[4])]["target"], key=str))
else:
    mono, _ = target(T, S, Sx, int(sys.argv[3]), sys.argv[4])
slots = sorted(set(mono), key=str); assert len(slots) == len(mono) == D, (len(slots), D)
supp = [[j for j, x in enumerate(U.law(Sx, s)) if x] for s in slots]
cap = [1 if s[0] in ("u", "X") else len(supp[k]) for k, s in enumerate(slots)]
t0 = time.time()
states = {tuple([0] * D)}
for law in range(D):
    nxt = set()
    for st in states:
        for k in range(D):
            if law in supp[k] and st[k] < cap[k]:
                l = list(st); l[k] += 1; nxt.add(tuple(l))
    states = nxt
ones = tuple([1] * D); cands = [c for c in states if c != ones]
U._init(T, S)
def patterns_of(c):
    per = []
    for k, n in enumerate(c):
        if n == 0: continue
        s = slots[k]
        if s[0] in ("u", "X"): per.append([[s]]); continue
        base = s[:-1]; opts = []
        for part in ([(1,) * n] + ([(2,) + (1,) * (n - 2)] if n >= 2 else []) + ([(2, 2) + (1,) * (n - 4)] if n >= 4 else [])):
            mm = []
            for lab, mult in enumerate(part, 1): mm += [base + (lab,)] * mult
            opts.append(mm)
        per.append(opts)
    for ch in itertools.product(*per): yield tuple(v for part in ch for v in part)
rows = []; npat = 0
for c in cands:
    for p in patterns_of(c):
        npat += 1
        if U._screen(p) is not None: rows.append(np.array(c, dtype=float)); break
ROWS = sorted(tuple(int(x) for x in r) for r in rows)
print(f"T = {T}, S = {sorted(S)}, D = {D}: target {mono}\n   matchable slot count vectors {len(states)}, labelled patterns {npat}, "
      f"nonzero competitor rows {len(rows)} ({time.time()-t0:.0f}s)", flush=True)
tv = np.ones(D)
import os
if os.environ.get("PATHW"):
    # explicit weights: distance from X_i in the bipartite law-slot graph (u_F slots and laws excluded from the walk)
    xi = [k for k, s in enumerate(slots) if s[0] == "X"][0]; dist = {("s", xi): 0}; frontier = [("s", xi)]
    while frontier:
        nxt = []
        for node in frontier:
            if node[0] == "s":
                for l in supp[node[1]]:
                    if ("l", l) not in dist: dist[("l", l)] = dist[node] + 1; nxt.append(("l", l))
            else:
                for k in range(D):
                    if node[1] in supp[k] and ("s", k) not in dist and slots[k][0] != "u": dist[("s", k)] = dist[node] + 1; nxt.append(("s", k))
        frontier = nxt
    bW = D * D + D
    w = np.array([bW - dist[("s", k)] // 2 if ("s", k) in dist else bW - D for k in range(D)], dtype=float)
    R = np.array(rows) if rows else np.zeros((0, D))
    ok = bool(np.all((tv - R) @ w >= 1)) if len(R) else True
    lo, hi = w.min(), w.max(); dom = lo >= (D - 1) * (hi - lo)
    print(f"   PATH weights b - dist/2 in [{lo:.0f}, {hi:.0f}]: slot rows beaten {ok}; others dominated {dom} => competitor-free: {ok and dom}")
    print("   weights", {str(s): int(x) for s, x in zip(slots, w)})
    sys.exit(0)
b = 100000.0; a = float(-(-(D - 1) * int(b) // D) + 2)   # then a >= (D - 1)(b - a); rechecked on the rounded weights
if rows:
    R = np.array(rows); A = -(tv[None, :] - R)
    res = linprog(np.zeros(D), A_ub=A, b_ub=-np.ones(len(R)), bounds=[(a, b)] * D, method="highs")
    if res.status != 0: print("   LP infeasible: a competitor cannot be beaten with slot weights in [a, b]"); sys.exit(1)
    w = np.round(res.x)
    ok = bool(np.all((tv - R) @ w >= 1))
else:
    w = np.full(D, b); ok = True
lo, hi = w.min(), w.max(); dom = lo >= (D - 1) * (hi - lo)
print(f"   integer weights in [{lo:.0f}, {hi:.0f}]: slot rows beaten {ok}; rows with other species dominated "
      f"(a >= (D-1)(b-a)) {dom}  => competitor-free: {ok and dom}")
print("   weights", {str(s): int(x) for s, x in zip(slots, w)})
if "ROWS" in __import__("os").environ: print("   rows", ROWS)
