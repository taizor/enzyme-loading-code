"""Factor types at a predicted cut (interface lemma) and the sign of the clamped factor at hull vertices.
At cut t with left count t+1 the LEFT factor is clamped (law rows e0, F_0..F_{t-1}; columns y_0..y_t) and the right
factor is the coefficient of the standard cascade on tiers t+1..T-1 (input kinase K_{t+1}); with left count t+3 the RIGHT
factor is clamped (rows F_{t+1}..F_{T-1}; columns y_{t+2}..y_T) and the left factor is a standard coefficient on tiers 0..t.
For every factorising formula (first predicted cut): split the flint factors by side (W-only factors and the integer
content go to the clamped side), evaluate the clamped side at all hull corners for sizes n_t in 1..NMAX and W in a grid,
and record its sign pattern.  Usage: cut2_factors.py T formulas.pkl [NMAX]"""
import sys, re, pickle, itertools, flint
from collections import Counter, defaultdict
T = int(sys.argv[1]); F = pickle.load(open(sys.argv[2], "rb"))["formulas"]; NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3
def N(m, t):
    return (sum(1 for v in m if v[0] != "u" and v[1] <= t) + sum(1 for v in m if v == ("u", "E1"))
            + sum(1 for v in m if v[0] == "u" and v[1][0] == "K" and int(v[1][1:]) <= t))
def I(m, t): return int(("u", "P") in m) + int(("u", f"K{t + 1}") in m)
def cuts(m):
    out = []
    for t in range(T - 1):
        ks = {N(m, t) + i for i in range(I(m, t) + 1)}
        if t + 1 in ks: out.append((t, "left-clamped"))
        if t + 3 in ks: out.append((t, "right-clamped"))
    return out
names = sorted({s for _, c in F for s in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*", c)})
ctx = flint.fmpz_mpoly_ctx.get(tuple(names), "lex"); G = dict(zip(names, ctx.gens()))
def tier(s): return None if s == "W" else (int(s[1:]) if s[0] == "k" else int(s[1:].split("_")[0]))
def box(s, n):
    t = tier(s); return (-1, n[t] - 1) if s[0] == "q" else (0, n[t])
SIZES = list(itertools.product(range(1, NMAX + 1), repeat=T))
stats = Counter(); ex = defaultdict(list)
for m, c in F:
    cs = cuts(m)
    if not cs: continue
    t, typ = cs[0]
    p = eval(c, {}, dict(G))
    if not isinstance(p, flint.fmpz_mpoly): continue
    content, fac = p.factor()
    clamp = ctx.from_dict({(0,) * len(names): int(content)}) if False else None
    cl = [int(content)]; st = []
    for f, e in fac:
        dg = f.degrees(); ts = {tier(names[i]) for i in range(len(names)) if dg[i] > 0} - {None}
        side = None if not ts else ("L" if max(ts) <= t else "R")
        if side is None or (side == "L") == (typ == "left-clamped"): cl.append((f, e))
        else: st.append((f, e))
    # clamped part as a python function over its symbols
    syms = sorted({names[i] for f, e in cl[1:] for i in range(len(names)) if f.degrees()[i] > 0} - {"W"})
    signs = set()
    for n in SIZES:
        for corner in itertools.product(*[box(s, n) for s in syms]):
            env = dict(zip(syms, corner))
            for Wv in [max(n) - 1 + k for k in (0, 1, 3, 10, 50)]:
                env["W"] = Wv; v = cl[0]
                for f, e in cl[1:]:
                    vals = [env.get(nm, 0) for nm in names]
                    v *= int(f(*vals)) ** e
                signs.add((v > 1e-12) - (v < -1e-12))
    key = (typ, tuple(sorted(signs)))
    stats[key] += 1
    if len(ex[key]) < 2: ex[key].append((m, t, [str(f) + (f"^{e}" if e > 1 else "") for f, e in cl[1:]], cl[0]))
print(f"T = {T}: factorising formulas by (clamped side, sign set of the clamped factor at hull corners, W >= max n - 1):")
for k, v in sorted(stats.items(), key=lambda kv: -kv[1]): print("  ", k, v)
for k, v in ex.items():
    for e in v: print("  e.g.", k, e)
